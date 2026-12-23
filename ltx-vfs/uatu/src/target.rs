//! Uatu [`Target`] implementation for `ltx-vfs`: drives concurrent Wasm guest
//! isolates (`sqlite3.c` + `ltx-vfs`) against `uatu_cf::SimR2` with ETag CAS,
//! brownouts, unknown-outcome commits, bit-flip corruption, worker mid-op crashes,
//! clock jumps, and per-isolate clock skew, verifying linearizability, SQLite
//! structural integrity, zero-copy `xFetch` borrow invariants, and GC safety.

use crate::protocol::GuestOp;
use crate::protocol::GuestResult;
use crate::protocol::HostReq;
use crate::protocol::HostResp;
use crate::protocol::IsolateConfig;
use crate::protocol::ObjMetaWire;
use crate::protocol::PutCondWire;
use crate::protocol::RowOp;
use crate::soak::soak_isolate_config;
use crate::soak::Soak;
use ltx_vfs::engine::EngineError;
use ltx_vfs::engine::LtxDatabase;
use ltx_vfs::engine::QueryResult;
use ltx_vfs::engine::SqlValue;
use ltx_vfs::ltx::crc64;
use ltx_vfs::ltx::decode_ltx_segment;
use ltx_vfs::pagemap::decode_metadata;
use ltx_vfs::pagemap::BranchRef;
use ltx_vfs::pagemap::Manifest;
use ltx_vfs::pagemap::DEFAULT_PREFETCH_MAX_BYTES;
use ltx_vfs::sequencer::NodeConfig;
use ltx_vfs::store::CasWriteOutcome;
use ltx_vfs::store::ObjectMeta;
use ltx_vfs::store::PutCondition;
use ltx_vfs::store::StoreError;
use ltx_vfs::store::StoredObjectOpt;
use ltx_vfs::store::SyncObjectStore;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::sync::Arc;
use uatu::choices::Choices;
use uatu::properties::PropertyLedger;
use uatu::sim::DEFAULT_OP_DEADLINE_MS;
use uatu::target::OpCtx;
use uatu::target::ReqHandled;
use uatu::target::Target;
use uatu_cf::PutCasOutcome;
use uatu_cf::PutPrecondition;
use uatu_cf::R2FaultConfig;
use uatu_cf::R2ObjectMeta;
use uatu_cf::SimR2;

/// The `eventually` liveness property that a write commits once faults stop.
pub const WRITE_COMMITS_AFTER_QUIET: &str = "write_commits_after_quiet";

const QUIET_RECOVERY_MS: i64 = 2 * DEFAULT_OP_DEADLINE_MS;

/// Ids that the default workload's write batches draw from.
const ROW_IDS: usize = 90;

/// The first `orders` id of the rows that keyed requests upsert. No other op writes them.
const KEYED_ROW_BASE: i64 = 10_000;

/// How many recent idempotency keys the workload sends again.
const KEYS_TO_RESEND: usize = 6;

type RowSnapshot = Vec<(i64, i64)>;

/// Per-operation metadata tracked by the harness alongside each Wasm guest execution.
#[derive(Debug, Clone)]
pub struct OpMeta {
    pub op: GuestOp,
    pub pre_main_rows: Option<Vec<(i64, i64)>>,
    /// How many of a soak write batch's row ops its commits to `main` have
    /// applied. Group commit flushes a batch in more than one commit when
    /// its dirty pages pass the batch size.
    pub soak_applied: usize,
    /// The order in which deploys and reverts were generated, or 0 for other ops.
    pub deploy_ordinal: u64,
    /// R2 faults injected before this op started.
    pub faults_at_spawn: u64,
    /// The head of the deploy's target before the deploy's first commit.
    pub deploy_base_head: Option<String>,
    /// The head that the deploy's latest commit to its target made.
    pub deploy_last_head: Option<String>,
    /// How many reverts of `main` had committed when this op started.
    pub reverts_at_spawn: u64,
}

/// Fault-free read-only view over [`SimR2`] used by the host oracle to run
/// `PRAGMA integrity_check`, `PRAGMA foreign_key_check`, and row extraction.
pub(crate) struct R2OracleView {
    objects: BTreeMap<String, Vec<u8>>,
    etags: BTreeMap<String, String>,
    modified: BTreeMap<String, i64>,
}

impl R2OracleView {
    fn from_r2(r2: &SimR2) -> Self {
        Self {
            objects: r2.objects.clone(),
            etags: r2.etags.clone(),
            modified: r2.modified_at_ms.clone(),
        }
    }

    /// A view of only the objects that opening `bref`'s branch at its head
    /// reads: the ref, the head manifest, and the manifest's segments.
    pub(crate) fn for_head(r2: &SimR2, bref: &BranchRef, manifest: &Manifest) -> Self {
        let mut keys = vec![
            format!("dst/refs/{}.json", bref.branch),
            format!("dst/{}", bref.head_manifest),
        ];
        keys.extend(manifest.segments.iter().map(|s| format!("dst/{}", s.key)));
        let mut view = Self {
            objects: BTreeMap::new(),
            etags: BTreeMap::new(),
            modified: BTreeMap::new(),
        };
        for key in keys {
            if let Some(bytes) = r2.objects.get(&key) {
                view.objects.insert(key.clone(), bytes.clone());
            }
            if let Some(etag) = r2.etags.get(&key) {
                view.etags.insert(key.clone(), etag.clone());
            }
            if let Some(ms) = r2.modified_at_ms.get(&key) {
                view.modified.insert(key, *ms);
            }
        }
        view
    }

    fn meta(&self, key: &str, bytes: &[u8]) -> ObjectMeta {
        ObjectMeta {
            key: key.to_string(),
            etag: self
                .etags
                .get(key)
                .cloned()
                .unwrap_or_else(|| "etag-0".to_string()),
            size: bytes.len() as u64,
            last_modified_ms: self.modified.get(key).copied().unwrap_or(0),
        }
    }
}

impl SyncObjectStore for R2OracleView {
    fn get_with_meta(&self, key: &str) -> Result<StoredObjectOpt, StoreError> {
        Ok(self
            .objects
            .get(key)
            .map(|b| (b.clone(), self.meta(key, b))))
    }

    fn get_range(&self, key: &str, offset: u64, len: u64) -> Result<Option<Vec<u8>>, StoreError> {
        let Some(bytes) = self.objects.get(key) else {
            return Ok(None);
        };
        let start = (offset as usize).min(bytes.len());
        let end = start.saturating_add(len as usize).min(bytes.len());
        Ok(Some(bytes[start..end].to_vec()))
    }

    fn head(&self, key: &str) -> Result<Option<ObjectMeta>, StoreError> {
        Ok(self.objects.get(key).map(|b| self.meta(key, b)))
    }

    fn put_conditional(
        &self,
        _key: &str,
        _data: Vec<u8>,
        _condition: PutCondition,
        _now_ms: i64,
    ) -> Result<CasWriteOutcome, StoreError> {
        Err(StoreError::Permanent("R2OracleView is read-only".into()))
    }

    fn delete(&self, _key: &str) -> Result<(), StoreError> {
        Err(StoreError::Permanent("R2OracleView is read-only".into()))
    }

    fn list_prefix(&self, prefix: &str) -> Result<Vec<ObjectMeta>, StoreError> {
        Ok(self
            .objects
            .iter()
            .filter(|(k, _)| k.starts_with(prefix))
            .map(|(k, b)| self.meta(k, b))
            .collect())
    }
}

/// Default R2 fault profile for `ltx-vfs` DST (transient errors, unknown-outcome
/// CAS commits, brownouts, silent bit-flips, and stale list visibility).
pub fn default_r2_faults() -> R2FaultConfig {
    R2FaultConfig {
        transient_permille: 45,
        permanent_permille: 8,
        unknown_outcome_permille: 20,
        brownout_start_permille: 10,
        brownout_len_range: (3, 7),
        corrupt_bitflip_permille: 18,
        stale_list_permille: 20,
        abandoned_permille: 0,
        abandoned_retry_permille: 0,
    }
}

/// Pluggable Uatu [`Target`] testing `ltx-vfs` across concurrent serverless Wasm isolates.
#[derive(Debug, Clone)]
pub struct LtxVfsTarget {
    pub faults: R2FaultConfig,
    pub r2: SimR2,
    pub next_isolate_id: u64,
    pub op_seq: u64,
    pub last_now_ms: i64,
    pub main_bootstrapped: bool,
    pub known_branches: BTreeSet<String>,
    pub prepared_branches: BTreeSet<String>,
    pub main_has_pre_deploy: bool,
    /// Highest fenced `epoch` ever committed on each branch.
    pub max_epoch_by_branch: BTreeMap<String, u64>,
    /// Highest `tip_txid` currently committed on each branch.
    pub tip_by_branch: BTreeMap<String, u64>,
    /// Ground-truth committed `(id, amount)` rows keyed by `(branch, manifest_rel)` AND `(branch, tip_txid)`.
    pub rows_by_manifest: BTreeMap<String, Vec<(i64, i64)>>,
    pub valid_snapshots_by_branch_txid: BTreeMap<(String, u64), Vec<RowSnapshot>>,
    pub latest_rows_by_branch: BTreeMap<String, Vec<(i64, i64)>>,
    pub pre_deploy_rows_on_main: Option<Vec<(i64, i64)>>,
    pub in_quiet: bool,
    pub quiet_write_discharged: bool,
    /// The soak state, when the target runs at soak scale.
    pub soak: Option<Soak>,
    /// How many deploys and reverts the target has generated.
    pub deploys_spawned: u64,
    /// The deploys and reverts in flight, by ordinal.
    pub open_deploys: BTreeSet<u64>,
    /// The deploys and reverts that ran while another one did. Two deploys of one table share
    /// shadow object names and fail each other, so what they leave behind has no single cause.
    pub overlapped_deploys: BTreeSet<u64>,
    /// Every schema object of each committed head, as `(type, name, table)`.
    pub schema_by_manifest: BTreeMap<String, Vec<SchemaEntry>>,
    /// Whether most generated ops walk a feature branch through branch, DDL, and deploy, so a
    /// short run reaches deploys that the general mix rarely does.
    pub deploy_focus: bool,
    /// Whether most generated ops are keyed requests, many of them sent again.
    pub keyed_focus: bool,
    /// The `orders` id of each idempotency key that a keyed request has used.
    pub keyed_ids: BTreeMap<String, i64>,
    /// The latest keys, which later keyed requests send again, as a client whose response
    /// was lost does, sometimes while the first request is still in flight.
    pub keys_to_resend: Vec<String>,
    /// The first transaction ID that a request with each key returned, and how many reverts
    /// of `main` had committed when that request started.
    pub keyed_first_txid: BTreeMap<String, (u64, u64)>,
    /// How many reverts of `main` have committed. A revert takes idempotency records with it.
    pub main_reverts: u64,
}

/// One row of `sqlite_schema`: `(type, name, tbl_name)`.
pub type SchemaEntry = (String, String, String);

/// Whether `entry` belongs to a deploy in progress: a shadow table, a sync trigger, or an
/// index that SQLite made for one.
fn is_deploy_artifact(entry: &SchemaEntry) -> bool {
    !is_idempotency_record(entry) && (entry.1.starts_with("_ltx_") || entry.2.starts_with("_ltx_"))
}

/// Whether `entry` is the table of idempotency keys, or its index, which the first keyed
/// write on a branch creates.
fn is_idempotency_record(entry: &SchemaEntry) -> bool {
    entry.2 == "_ltx_idempotency"
}

/// The schema objects of `entry`s that a deploy leaves in place: everything but
/// `sqlite_`-internal indexes of tables that stay.
fn user_objects(entries: &[SchemaEntry]) -> Vec<&SchemaEntry> {
    entries
        .iter()
        .filter(|e| {
            !is_deploy_artifact(e) && !is_idempotency_record(e) && !e.1.starts_with("sqlite_")
        })
        .collect()
}

fn is_deploy_like(op: &GuestOp) -> bool {
    matches!(
        op,
        GuestOp::DeployBranch { .. } | GuestOp::RevertDeploy { .. }
    )
}

/// Whether a deploy's error comes from its own SQL or plan rather than from the object store,
/// a fence, or a lease: a rerun would fail the same way.
fn is_deterministic_deploy_failure(reason: &str) -> bool {
    reason.contains("constraint failed")
        || reason.contains("deploy schema conflict")
        || reason.contains("duplicate column name")
}

impl Default for LtxVfsTarget {
    fn default() -> Self {
        Self::new(default_r2_faults())
    }
}

impl LtxVfsTarget {
    pub fn new(faults: R2FaultConfig) -> Self {
        let mut known_branches = BTreeSet::new();
        known_branches.insert("main".to_string());
        Self {
            faults,
            r2: SimR2::default(),
            next_isolate_id: 0,
            op_seq: 0,
            last_now_ms: 1_700_000_000_000,
            main_bootstrapped: false,
            known_branches,
            prepared_branches: BTreeSet::new(),
            main_has_pre_deploy: false,
            max_epoch_by_branch: BTreeMap::new(),
            tip_by_branch: BTreeMap::new(),
            rows_by_manifest: BTreeMap::new(),
            valid_snapshots_by_branch_txid: BTreeMap::new(),
            latest_rows_by_branch: BTreeMap::new(),
            pre_deploy_rows_on_main: None,
            in_quiet: false,
            quiet_write_discharged: false,
            soak: None,
            deploys_spawned: 0,
            open_deploys: BTreeSet::new(),
            overlapped_deploys: BTreeSet::new(),
            schema_by_manifest: BTreeMap::new(),
            deploy_focus: false,
            keyed_focus: false,
            keyed_ids: BTreeMap::new(),
            keys_to_resend: Vec::new(),
            keyed_first_txid: BTreeMap::new(),
            main_reverts: 0,
        }
    }

    /// A target that spends most ops on feature branches, their DDL, and deploys onto `main`.
    pub fn deploy_focused(faults: R2FaultConfig) -> Self {
        Self {
            deploy_focus: true,
            ..Self::new(faults)
        }
    }

    /// A target that spends most ops on keyed requests, half of which send a recent key again.
    pub fn keyed_focused(faults: R2FaultConfig) -> Self {
        Self {
            keyed_focus: true,
            ..Self::new(faults)
        }
    }

    fn deploy_focus_op(&self, choices: &mut Choices) -> Option<GuestOp> {
        if !self.deploy_focus || !choices.chance(800, 1000) {
            return None;
        }
        let feats: Vec<&String> = self
            .known_branches
            .iter()
            .filter(|b| b.as_str() != "main")
            .collect();
        if feats.is_empty() {
            return Some(GuestOp::CreateBranch {
                name: "feat-1".to_string(),
                parent: "main".to_string(),
                schema_only: false,
                ttl_ms: None,
            });
        }
        let unprepared: Vec<&&String> = feats
            .iter()
            .filter(|b| !self.prepared_branches.contains(b.as_str()))
            .collect();
        if !unprepared.is_empty() && choices.chance(450, 1000) {
            let branch = (*unprepared[choices.gen_range(unprepared.len())]).clone();
            let unique = choices.chance(400, 1000);
            return Some(GuestOp::PrepareBranchDdl {
                branch,
                category_b_shadow: !unique && choices.chance(600, 1000),
                unique,
            });
        }
        if self.main_has_pre_deploy && choices.chance(150, 1000) {
            return Some(GuestOp::RevertDeploy {
                target: "main".to_string(),
            });
        }
        if !self.open_deploys.is_empty() && !choices.chance(100, 1000) {
            return None;
        }
        let source = self.pick_prepared_branch(choices)?;
        Some(GuestOp::DeployBranch {
            source,
            target: "main".to_string(),
            chunk_rows: 15,
        })
    }

    /// Draws `count` row operations on distinct ids in `1..=id_range`, or
    /// just past it when ids collide.
    pub(crate) fn generate_row_ops(
        &mut self,
        choices: &mut Choices,
        count: usize,
        id_range: usize,
    ) -> Vec<RowOp> {
        let mut used_ids = BTreeSet::new();
        let mut ops = Vec::with_capacity(count);
        for _ in 0..count {
            let mut id = (choices.gen_range(id_range) as i64) + 1;
            while used_ids.contains(&id) {
                id += 1;
            }
            used_ids.insert(id);
            if choices.chance(180, 1000) {
                ops.push(RowOp::Delete { id });
            } else {
                // Keep amounts non-negative so Category B `CHECK (amount >= 0)` deploys succeed!
                let amount = (choices.gen_range(10_000) as i64) + 10;
                self.op_seq += 1;
                ops.push(RowOp::Upsert {
                    id,
                    amount,
                    note: format!("n{}", self.op_seq),
                });
            }
        }
        ops
    }

    /// Draws a keyed request: a new key, or a recent one sent again.
    fn keyed_request_op(&mut self, choices: &mut Choices) -> GuestOp {
        if !self.keys_to_resend.is_empty() && choices.chance(500, 1000) {
            let key = self.keys_to_resend[choices.gen_range(self.keys_to_resend.len())].clone();
            let id = self.keyed_ids[&key];
            return GuestOp::KeyedRequest { key, id };
        }
        let id = KEYED_ROW_BASE + self.keyed_ids.len() as i64;
        let key = format!("k{id}");
        self.keyed_ids.insert(key.clone(), id);
        self.keys_to_resend.push(key.clone());
        if self.keys_to_resend.len() > KEYS_TO_RESEND {
            self.keys_to_resend.remove(0);
        }
        GuestOp::KeyedRequest { key, id }
    }

    /// Draws one client request: a few statements, mixing row changes with transaction
    /// control, errors, and changes to the connection's session. What a request leaves on
    /// the connection is the property under test, so those come up as often as plain SQL.
    fn request_op(&mut self, choices: &mut Choices) -> GuestOp {
        let branch = if choices.chance(750, 1000) {
            "main".to_string()
        } else {
            self.pick_existing_branch(choices)
        };
        if choices.chance(500, 1000) {
            return GuestOp::Request {
                branch,
                sql: self.transaction_request(choices),
            };
        }
        let count = choices.gen_range(6) + 1;
        let mut statements = Vec::with_capacity(count);
        for _ in 0..count {
            let id = (choices.gen_range(ROW_IDS) as i64) + 1;
            let amount = (choices.gen_range(10_000) as i64) + 10;
            let flag = u8::from(choices.chance(500, 1000));
            let statement = match choices.gen_range(26) {
                0 => "BEGIN;".to_string(),
                1 => "BEGIN IMMEDIATE;".to_string(),
                2 => "BEGIN EXCLUSIVE;".to_string(),
                3 => "COMMIT;".to_string(),
                4 => "END TRANSACTION;".to_string(),
                5 => "ROLLBACK;".to_string(),
                6 => "SAVEPOINT sp;".to_string(),
                7 => "RELEASE sp;".to_string(),
                8 => "ROLLBACK TO sp;".to_string(),
                9 | 10 => {
                    format!("INSERT OR REPLACE INTO orders(id, amount) VALUES ({id}, {amount});")
                }
                11 => format!("INSERT INTO orders(id, amount) VALUES ({id}, {amount});"),
                12 => format!("DELETE FROM orders WHERE id = {id};"),
                13 => format!("UPDATE orders SET amount = amount + 1 WHERE id = {id};"),
                14 => format!("SELECT id, amount FROM orders WHERE id = {id};"),
                15 => "SELEC 1;".to_string(),
                16 => "INSERT INTO missing_table VALUES (1);".to_string(),
                17 => "ATTACH DATABASE ':memory:' AS scratch;".to_string(),
                18 => "DETACH DATABASE scratch;".to_string(),
                19 => "CREATE TEMP TABLE scratch_t (x);".to_string(),
                20 => format!("PRAGMA foreign_keys = {flag};"),
                21 => format!("PRAGMA query_only = {flag};"),
                22 => format!("PRAGMA recursive_triggers = {flag};"),
                23 => format!("PRAGMA ignore_check_constraints = {flag};"),
                24 => format!("PRAGMA defer_foreign_keys = {flag};"),
                _ => format!(
                    "PRAGMA ltx_branch = '{}';",
                    self.pick_existing_branch(choices)
                ),
            };
            statements.push(statement);
        }
        GuestOp::Request {
            branch,
            sql: statements.join(" "),
        }
    }

    /// Draws a request that is mostly valid: an optional `BEGIN`, some row changes, and an end
    /// that commits, rolls back, or is missing. Plain SQL errors abort a request before it
    /// writes, so soup alone rarely reaches a commit.
    fn transaction_request(&mut self, choices: &mut Choices) -> String {
        let mut statements = Vec::new();
        let explicit = choices.chance(700, 1000);
        if explicit {
            statements.push(
                ["BEGIN;", "BEGIN IMMEDIATE;", "BEGIN EXCLUSIVE;"][choices.gen_range(3)]
                    .to_string(),
            );
        }
        for _ in 0..choices.gen_range(3) + 1 {
            let id = (choices.gen_range(ROW_IDS) as i64) + 1;
            let amount = (choices.gen_range(10_000) as i64) + 10;
            statements.push(match choices.gen_range(4) {
                0 => format!("INSERT OR REPLACE INTO orders(id, amount) VALUES ({id}, {amount});"),
                1 => format!("UPDATE orders SET amount = amount + 1 WHERE id = {id};"),
                2 => format!("DELETE FROM orders WHERE id = {id};"),
                _ => format!("SELECT id, amount FROM orders WHERE id = {id};"),
            });
            if choices.chance(150, 1000) {
                statements.push(
                    [
                        "ATTACH DATABASE ':memory:' AS scratch;",
                        "CREATE TEMP TABLE scratch_t (x);",
                        "PRAGMA query_only = 1;",
                        "PRAGMA foreign_keys = 0;",
                        "PRAGMA ignore_check_constraints = 1;",
                    ][choices.gen_range(5)]
                    .to_string(),
                );
            }
        }
        if explicit {
            match choices.gen_range(10) {
                0..=4 => statements.push("COMMIT;".to_string()),
                5 | 6 => statements.push("END;".to_string()),
                7 => statements.push("ROLLBACK;".to_string()),
                _ => {}
            }
        }
        statements.join(" ")
    }

    /// Whether `meta`'s deploy was the only one that ran during its life and no R2 fault hit.
    /// Only then do its leftovers have one cause: the deploy's own cleanup.
    fn deploy_ran_alone(&self, meta: &OpMeta) -> bool {
        !self.overlapped_deploys.contains(&meta.deploy_ordinal)
            && self.fault_count() == meta.faults_at_spawn
    }

    /// A deploy that its own SQL or plan refused rolls back to the schema it started from.
    fn check_failed_deploy(
        &mut self,
        meta: &OpMeta,
        reason: &str,
        step: u64,
        ledger: &mut PropertyLedger,
    ) {
        if !is_deterministic_deploy_failure(reason) || !self.deploy_ran_alone(meta) {
            return;
        }
        let (Some(base), Some(last)) = (
            meta.deploy_base_head.as_ref(),
            meta.deploy_last_head.as_ref(),
        ) else {
            return;
        };
        let (Some(before), Some(after)) = (
            self.schema_by_manifest.get(base),
            self.schema_by_manifest.get(last),
        ) else {
            return;
        };
        // A writer on another isolate can take the target's lease while the deploy runs. The
        // deploy then can't commit its cleanup, and the caller's cleanup can fail the same way.
        let GuestOp::DeployBranch { target, .. } = &meta.op else {
            return;
        };
        let head_now = self
            .r2
            .objects
            .get(&format!("dst/refs/{target}.json"))
            .and_then(|b| decode_metadata::<BranchRef>(b).ok())
            .map(|r| r.head_manifest);
        if head_now.as_ref() != Some(last) {
            ledger.sometimes("failed_deploy_cleanup_lost_lease_to_writer", true);
            return;
        }
        ledger.sometimes("failed_deploy_cleanup_checked", true);
        let left: Vec<&str> = after
            .iter()
            .filter(|e| is_deploy_artifact(e))
            .map(|e| e.1.as_str())
            .collect();
        ledger.always("failed_deploy_leaves_no_shadow_objects", left.is_empty(), step, || {
            format!("deploy refused with `{reason}` but its last commit {last} still holds {left:?}")
        });
        let (before, after) = (user_objects(before), user_objects(after));
        ledger.always(
            "failed_deploy_restores_schema",
            before == after,
            step,
            || {
                format!(
                "deploy refused with `{reason}` but the schema went from {before:?} to {after:?}"
            )
            },
        );
    }

    fn pick_prepared_branch(&self, choices: &mut Choices) -> Option<String> {
        let list: Vec<&String> = self.prepared_branches.iter().collect();
        if list.is_empty() {
            None
        } else {
            Some(list[choices.gen_range(list.len())].clone())
        }
    }

    fn fault_count(&self) -> u64 {
        let s = &self.r2.stats;
        s.transient_injected + s.permanent_injected + s.brownout_faults + s.bitflips_injected
    }

    fn pick_existing_branch(&self, choices: &mut Choices) -> String {
        let list: Vec<&String> = self.known_branches.iter().collect();
        if list.is_empty() {
            "main".to_string()
        } else {
            list[choices.gen_range(list.len())].clone()
        }
    }

    /// Inspects a newly committed `dst/refs/<branch>.json` write in `SimR2`, verifying
    /// epoch fencing, LTX CRC64 segment integrity, and SQLite `PRAGMA integrity_check`,
    /// and recording the exact committed `(id, amount)` snapshot for linearizability checks.
    fn record_and_verify_ref_commit(
        &mut self,
        ref_key: &str,
        prev_ref: Option<&[u8]>,
        meta: &mut OpMeta,
        step: u64,
        ledger: &mut PropertyLedger,
    ) {
        let Some(ref_bytes) = self.r2.objects.get(ref_key) else {
            return;
        };
        let bref: BranchRef = match decode_metadata(ref_bytes) {
            Ok(r) => r,
            Err(e) => {
                ledger.always("valid_branch_ref_json", false, step, || {
                    format!("corrupt BranchRef JSON at {ref_key}: {e}")
                });
                return;
            }
        };
        ledger.always("valid_branch_ref_json", true, step, String::new);
        // A fork in progress isn't a branch yet, and an abandoned one never is.
        // The write that makes the ref a branch is checked like any commit.
        if !bref.is_live() {
            return;
        }

        let manifest_full = format!("dst/{}", bref.head_manifest);
        let Some(m_bytes) = self.r2.objects.get(&manifest_full) else {
            ledger.always("ref_manifest_exists_before_cas", false, step, || {
                format!("BranchRef {ref_key} points to missing manifest {manifest_full}")
            });
            return;
        };
        ledger.always("ref_manifest_exists_before_cas", true, step, String::new);

        let manifest: Manifest = match decode_metadata(m_bytes) {
            Ok(m) => m,
            Err(e) => {
                ledger.always("valid_manifest_json", false, step, || {
                    format!("corrupt Manifest JSON at {manifest_full}: {e}")
                });
                return;
            }
        };
        ledger.always("valid_manifest_json", true, step, String::new);

        // Epoch fencing invariant: once a branch has an epoch > 0, no older-epoch zombie leader
        // can ever overwrite `refs/<branch>.json`! (Initial CoW fork starts with branch epoch 0.)
        if manifest.epoch > 0 {
            let prev_max_epoch = self
                .max_epoch_by_branch
                .get(&bref.branch)
                .copied()
                .unwrap_or(0);
            let epoch_ok = manifest.epoch >= prev_max_epoch;
            ledger.always(
                "epoch_monotonic_no_zombie_split_brain",
                epoch_ok,
                step,
                || {
                    format!(
                        "branch '{}' epoch regressed from {} to {} (zombie split-brain!)",
                        bref.branch, prev_max_epoch, manifest.epoch
                    )
                },
            );
            if epoch_ok {
                self.max_epoch_by_branch
                    .insert(bref.branch.clone(), manifest.epoch);
            }
        }

        // Verify every segment referenced by the committed manifest already exists and passes CRC64!
        for seg in &manifest.segments {
            let seg_full = format!("dst/{}", seg.key);
            let seg_ok = match self.r2.objects.get(&seg_full) {
                Some(raw) => decode_ltx_segment(raw).is_ok(),
                None => false,
            };
            ledger.always(
                "all_manifest_segments_exist_and_crc64_valid",
                seg_ok,
                step,
                || {
                    format!(
                        "manifest {} references missing or corrupt LTX segment {}",
                        bref.head_manifest, seg_full
                    )
                },
            );
            if !seg_ok {
                return;
            }
        }

        if self.soak.is_some() && bref.branch == "main" {
            self.soak_verify_main_commit(prev_ref, &bref, &manifest, meta, step, ledger);
            return;
        }

        // Open a fault-free native `LtxDatabase` over `SimR2` and run `PRAGMA integrity_check`
        // + `PRAGMA foreign_key_check` + exact row snapshot extraction!
        let view = Arc::new(R2OracleView::from_r2(&self.r2));
        let cfg = NodeConfig {
            node_id: "oracle-verifier".to_string(),
            db_id: "dst".to_string(),
            tier1_frames: 64,
            tier2_bytes: 0,
            ..NodeConfig::default()
        };
        // A writer whose clock is behind the oracle's can commit to a branch after the
        // oracle's clock passes the branch's expiry. The commit is durable all the same,
        // so read it at a time when the branch is still live.
        let verify_now_ms = match bref.expires_at_ms {
            Some(expires_at_ms) if !bref.protected => self.last_now_ms.min(expires_at_ms - 1),
            _ => self.last_now_ms,
        };
        let mut verifier = match LtxDatabase::open_sync(
            format!("oracle-{step}.db"),
            cfg,
            view,
            &bref.branch,
            verify_now_ms,
        ) {
            Ok(db) => db,
            Err(e) => {
                ledger.always("sqlite_integrity_check_ok", false, step, || {
                    format!("oracle failed to open branch '{}': {e}", bref.branch)
                });
                return;
            }
        };

        if manifest.db_size_pages > 0 {
            let ic = verifier.execute_sync("PRAGMA integrity_check;", verify_now_ms);
            let ic_ok = ic
                .as_ref()
                .ok()
                .and_then(|qr| qr.rows.first().and_then(|r| r.first()))
                == Some(&SqlValue::Text("ok".to_string()));
            let fk_ok = verifier
                .execute_sync("PRAGMA foreign_key_check;", verify_now_ms)
                .is_ok_and(|qr| qr.rows.is_empty());
            ledger.always(
                "sqlite_integrity_check_ok",
                ic_ok && fk_ok,
                step,
                || {
                    format!(
                        "SQLite integrity/FK check failed on branch '{}' at manifest {} (ic={ic_ok}, fk={fk_ok}): {}",
                        bref.branch,
                        bref.head_manifest,
                        integrity_detail(&ic)
                    )
                },
            );
        }

        let mut rows = Vec::new();
        if manifest.db_size_pages > 0 {
            let has_orders = verifier
                .execute_sync(
                    "SELECT 1 FROM sqlite_schema WHERE type = 'table' AND name = 'orders';",
                    verify_now_ms,
                )
                .is_ok_and(|qr| !qr.rows.is_empty());
            if has_orders {
                if let Ok(qr) = verifier.execute_sync(
                    "SELECT id, amount FROM orders ORDER BY id ASC;",
                    verify_now_ms,
                ) {
                    for r in qr.rows {
                        if let (Some(SqlValue::Integer(id)), Some(SqlValue::Integer(amt))) =
                            (r.first(), r.get(1))
                        {
                            rows.push((*id, *amt));
                        }
                    }
                }
            }
        }

        // A keyed request inserts its row with amount 0 and adds 1 each time it applies again.
        let reapplied: Vec<&(i64, i64)> = rows
            .iter()
            .filter(|(id, amount)| *id >= KEYED_ROW_BASE && *amount != 0)
            .collect();
        ledger.always(
            "keyed_request_applies_at_most_once",
            reapplied.is_empty(),
            step,
            || {
                format!(
                    "branch '{}' at {} has keyed rows that applied more than once: {reapplied:?}",
                    bref.branch, bref.head_manifest
                )
            },
        );
        if matches!(meta.op, GuestOp::RevertDeploy { .. }) && bref.branch == "main" {
            self.main_reverts += 1;
        }

        let mut objects: Vec<SchemaEntry> = Vec::new();
        if manifest.db_size_pages > 0 {
            if let Ok(qr) = verifier.execute_sync(
                "SELECT type, name, tbl_name FROM sqlite_schema ORDER BY type, name;",
                verify_now_ms,
            ) {
                for r in qr.rows {
                    if let [SqlValue::Text(kind), SqlValue::Text(name), SqlValue::Text(table)] =
                        r.as_slice()
                    {
                        objects.push((kind.clone(), name.clone(), table.clone()));
                    }
                }
            }
        }

        // A deploy commits only after the previous head, so each commit it makes must leave the
        // rows that head had: the shadow copy, the sync triggers, and the cutover move rows
        // and never change them.
        if let GuestOp::DeployBranch { target, .. } = &meta.op {
            if &bref.branch == target {
                let prev_head = prev_ref
                    .and_then(|b| decode_metadata::<BranchRef>(b).ok())
                    .map(|r| r.head_manifest);
                if meta.deploy_base_head.is_none() {
                    meta.deploy_base_head = prev_head.clone();
                }
                if let Some(prev_rows) = prev_head
                    .as_ref()
                    .and_then(|h| self.rows_by_manifest.get(h))
                {
                    ledger.always(
                        "deploy_commit_preserves_rows",
                        *prev_rows == rows,
                        step,
                        || {
                            format!(
                            "a deploy commit to '{target}' at {} changed its rows from {} to {}",
                            bref.head_manifest,
                            row_summary(prev_rows),
                            row_summary(&rows)
                        )
                        },
                    );
                }
                meta.deploy_last_head = Some(bref.head_manifest.clone());
            }
        }
        self.schema_by_manifest
            .insert(bref.head_manifest.clone(), objects);

        if bref.branch == "main" && manifest.tip_txid > 0 {
            self.main_bootstrapped = true;
            self.main_has_pre_deploy = manifest.pre_deploy_manifest.is_some();
            if let Some(pre_rel) = &manifest.pre_deploy_manifest {
                if let Some(pre_rows) = self.rows_by_manifest.get(pre_rel) {
                    self.pre_deploy_rows_on_main = Some(pre_rows.clone());
                }
            }
        }
        self.known_branches.insert(bref.branch.clone());
        self.tip_by_branch
            .insert(bref.branch.clone(), manifest.tip_txid);
        self.rows_by_manifest
            .insert(bref.head_manifest.clone(), rows.clone());
        self.latest_rows_by_branch
            .insert(bref.branch.clone(), rows.clone());
        let entry = self
            .valid_snapshots_by_branch_txid
            .entry((bref.branch, manifest.tip_txid))
            .or_default();
        if !entry.contains(&rows) {
            entry.push(rows);
        }
    }
}

/// Shows the size and the first rows of `rows` for a violation message.
fn row_summary(rows: &[(i64, i64)]) -> String {
    format!("{} rows {:?}", rows.len(), &rows[..rows.len().min(6)])
}

/// How many rows of a failed `PRAGMA integrity_check` a violation reports.
const INTEGRITY_DETAIL_ROWS: usize = 4;

/// Describes a `PRAGMA integrity_check` result for a violation message: the first
/// rows that it returned, or the error that stopped it.
fn integrity_detail(ic: &Result<QueryResult, EngineError>) -> String {
    match ic {
        Ok(qr) => qr
            .rows
            .iter()
            .take(INTEGRITY_DETAIL_ROWS)
            .filter_map(|row| row.first())
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("; "),
        Err(e) => e.to_string(),
    }
}

fn meta_to_wire(m: R2ObjectMeta) -> ObjMetaWire {
    ObjMetaWire {
        key: m.key,
        etag: m.etag,
        size: m.size,
        last_modified_ms: m.last_modified_ms,
    }
}

impl Target for LtxVfsTarget {
    type OpMeta = OpMeta;

    fn next_op(&mut self, choices: &mut Choices, now_ms: i64) -> (Vec<u8>, Self::OpMeta, String) {
        self.last_now_ms = self.last_now_ms.max(now_ms);

        // During quiet recovery or initial bootstrap, prioritize committing on `main`.
        let op = if self.soak.is_some() {
            self.soak_next_op(choices)
        } else if !self.main_bootstrapped || (self.in_quiet && !self.quiet_write_discharged) {
            let count = choices.gen_range(5) + 2;
            let ops = self.generate_row_ops(choices, count, ROW_IDS);
            GuestOp::GroupWrite {
                branch: "main".to_string(),
                ops,
            }
        } else if let Some(op) = self.deploy_focus_op(choices) {
            op
        } else if self.keyed_focus && choices.chance(600, 1000) {
            self.keyed_request_op(choices)
        } else if choices.chance(200, 1000) {
            self.request_op(choices)
        } else {
            let roll = choices.gen_range(100);
            if roll < 34 && choices.chance(300, 1000) {
                self.keyed_request_op(choices)
            } else if roll < 34 {
                // Group-committed OLTP write batch on `main` or an existing feature branch.
                let branch = if choices.chance(750, 1000) {
                    "main".to_string()
                } else {
                    self.pick_existing_branch(choices)
                };
                let count = choices.gen_range(8) + 2;
                let ops = self.generate_row_ops(choices, count, ROW_IDS);
                GuestOp::GroupWrite { branch, ops }
            } else if roll < 62 {
                // Read + integrity verify, often cycling `PRAGMA ltx_branch` across multiple schemas!
                let branch = self.pick_existing_branch(choices);
                let min_txid = if choices.chance(400, 1000) {
                    self.tip_by_branch.get(&branch).copied().filter(|&t| t > 0)
                } else {
                    None
                };
                let mut switch_branches = Vec::new();
                if self.known_branches.len() > 1 && choices.chance(600, 1000) {
                    for b in self.known_branches.iter().take(3) {
                        switch_branches.push(b.clone());
                    }
                }
                let corrupt_tier2 = !self.in_quiet && choices.chance(150, 1000);
                GuestOp::ReadVerify {
                    branch,
                    min_txid,
                    switch_branches,
                    corrupt_tier2,
                }
            } else if roll < 74 {
                // Create a CoW or `schema_only` branch (some with short TTLs for GC expiry testing!).
                let slot = choices.gen_range(4) + 1;
                let name = format!("feat-{slot}");
                let schema_only = choices.chance(250, 1000);
                let ttl_ms = if choices.chance(500, 1000) {
                    Some(25_000)
                } else {
                    None
                };
                GuestOp::CreateBranch {
                    name,
                    parent: "main".to_string(),
                    schema_only,
                    ttl_ms,
                }
            } else if roll < 84 {
                // Prepare DDL (Category A `ADD COLUMN` or Category B `DROP COLUMN` + `CHECK`) on a feature branch.
                let feat_candidates: Vec<String> = self
                    .known_branches
                    .iter()
                    .filter(|b| b.as_str() != "main")
                    .cloned()
                    .collect();
                if let Some(b) = feat_candidates
                    .get(choices.gen_range(feat_candidates.len().max(1)))
                    .cloned()
                {
                    let unique = choices.chance(350, 1000);
                    let category_b_shadow = !unique && choices.chance(600, 1000);
                    GuestOp::PrepareBranchDdl {
                        branch: b,
                        category_b_shadow,
                        unique,
                    }
                } else {
                    GuestOp::CreateBranch {
                        name: "feat-1".to_string(),
                        parent: "main".to_string(),
                        schema_only: false,
                        ttl_ms: None,
                    }
                }
            } else if roll < 92 {
                // Online shadow-table Deploy Request onto `main`, or instant revert!
                if self.main_has_pre_deploy && choices.chance(300, 1000) {
                    GuestOp::RevertDeploy {
                        target: "main".to_string(),
                    }
                } else if let Some(src) = self.pick_prepared_branch(choices) {
                    GuestOp::DeployBranch {
                        source: src,
                        target: "main".to_string(),
                        // Small chunks interleave writes and crashes with the backfill.
                        chunk_rows: 15,
                    }
                } else {
                    let ops = self.generate_row_ops(choices, 4, ROW_IDS);
                    GuestOp::GroupWrite {
                        branch: "main".to_string(),
                        ops,
                    }
                }
            } else {
                // Leveled L0 -> L1 -> L2 compaction and reference-pinned mark-and-sweep GC!
                GuestOp::CompactAndGc {
                    branch: "main".to_string(),
                    run_gc: choices.chance(650, 1000),
                }
            }
        };

        let label = op_label(&op);
        let pre_main_rows = self.latest_rows_by_branch.get("main").cloned();
        let faults_at_spawn = self.fault_count();
        let deploy_ordinal = if is_deploy_like(&op) {
            self.deploys_spawned += 1;
            let ordinal = self.deploys_spawned;
            if !self.open_deploys.is_empty() {
                self.overlapped_deploys
                    .extend(self.open_deploys.iter().copied());
                self.overlapped_deploys.insert(ordinal);
            }
            self.open_deploys.insert(ordinal);
            ordinal
        } else {
            0
        };
        let bytes = serde_json::to_vec(&op).expect("serialize GuestOp");
        (
            bytes,
            OpMeta {
                op,
                pre_main_rows,
                soak_applied: 0,
                deploy_ordinal,
                faults_at_spawn,
                deploy_base_head: None,
                deploy_last_head: None,
                reverts_at_spawn: self.main_reverts,
            },
            label,
        )
    }

    fn on_spawn_active(&mut self, active_metas: &[&Self::OpMeta], ledger: &mut PropertyLedger) {
        let has_main_write = active_metas
            .iter()
            .any(|m| matches!(&m.op, GuestOp::GroupWrite { branch, .. } if branch == "main"));
        let has_deploy = active_metas
            .iter()
            .any(|m| matches!(&m.op, GuestOp::DeployBranch { .. }));
        if has_main_write && has_deploy {
            ledger.sometimes("concurrent_write_and_online_deploy", true);
        }
        if active_metas.len() >= 2 {
            ledger.sometimes("concurrent_multi_isolate_ops", true);
        }
        let mut keys_in_flight = BTreeSet::new();
        let duplicate_in_flight = active_metas.iter().any(
            |m| matches!(&m.op, GuestOp::KeyedRequest { key, .. } if !keys_in_flight.insert(key)),
        );
        if duplicate_in_flight {
            ledger.sometimes("concurrent_duplicate_keyed_requests", true);
        }
        self.open_deploys = active_metas
            .iter()
            .filter(|m| is_deploy_like(&m.op))
            .map(|m| m.deploy_ordinal)
            .collect();
        self.soak_on_spawn(active_metas, ledger);
    }

    fn handle_req(
        &mut self,
        meta: &mut Self::OpMeta,
        req_bytes: &[u8],
        ctx: &OpCtx<'_>,
        choices: &mut Choices,
        ledger: &mut PropertyLedger,
    ) -> ReqHandled {
        self.last_now_ms = self.last_now_ms.max(ctx.now_ms);
        let req: HostReq = serde_json::from_slice(req_bytes).expect("valid HostReq JSON");
        let mut mutated = false;

        let (resp, summary) = match req {
            HostReq::RegisterIsolate => {
                self.next_isolate_id += 1;
                let id = self.next_isolate_id;
                let config = if self.soak.is_some() {
                    soak_isolate_config(id)
                } else {
                    // A 12-page Tier 1 arena exercises S3-FIFO eviction and xFetch pin safety.
                    IsolateConfig {
                        id,
                        node_id: format!("iso-{id}"),
                        tier1_frames: 12,
                        tier2_bytes: 64 * 1024,
                        prefetch_max_bytes: DEFAULT_PREFETCH_MAX_BYTES,
                        lease_ttl_ms: 4_000,
                        retries: 0,
                        max_read_bytes: 0,
                    }
                };
                (
                    HostResp::Isolate(config),
                    format!("register_isolate(iso-{id})"),
                )
            }
            HostReq::R2GetWithMeta { key } => {
                match self.r2.get_with_meta(&key, &self.faults, choices) {
                    Ok(opt) => (
                        HostResp::ObjOpt(opt.map(|(b, m)| (b, meta_to_wire(m)))),
                        format!("r2_get({key})"),
                    ),
                    Err(e) => (HostResp::StorageErr(e), format!("r2_get_err({key})")),
                }
            }
            HostReq::R2GetRange { key, offset, len } => {
                match self.r2.get_range(&key, offset, len, &self.faults, choices) {
                    Ok(opt) => (
                        HostResp::BytesOpt(opt),
                        format!(
                            "r2_range({key}, {offset}+
{len})"
                        )
                        .replace('\n', ""),
                    ),
                    Err(e) => (HostResp::StorageErr(e), format!("r2_range_err({key})")),
                }
            }
            HostReq::R2Head { key } => match self.r2.head(&key, &self.faults, choices) {
                Ok(opt) => (
                    HostResp::MetaOpt(opt.map(meta_to_wire)),
                    format!("r2_head({key})"),
                ),
                Err(e) => (HostResp::StorageErr(e), format!("r2_head_err({key})")),
            },
            HostReq::R2PutConditional {
                key,
                data,
                condition,
                now_ms,
            } => {
                let cond = match condition {
                    PutCondWire::Unconditional => PutPrecondition::Unconditional,
                    PutCondWire::IfNoneMatchStar => PutPrecondition::IfNoneMatchStar,
                    PutCondWire::IfMatch(e) => PutPrecondition::IfMatch(e),
                };
                let prev_etag = self.r2.etags.get(&key).cloned();
                let is_ref = key.starts_with("dst/refs/") && key.ends_with(".json");
                let prev_ref = if is_ref && (self.soak.is_some() || is_deploy_like(&meta.op)) {
                    self.r2.objects.get(&key).cloned()
                } else {
                    None
                };
                let effective_now = now_ms.max(self.last_now_ms);
                let out = self.r2.put_conditional(
                    &key,
                    data,
                    &cond,
                    effective_now,
                    &self.faults,
                    choices,
                );
                let new_etag = self.r2.etags.get(&key).cloned();

                // Even on `unknown_outcome` transient error, if `new_etag != prev_etag`, the
                // conditional write durably committed to R2 and must be verified immediately!
                if new_etag != prev_etag {
                    mutated = true;
                    if is_ref {
                        self.record_and_verify_ref_commit(
                            &key,
                            prev_ref.as_deref(),
                            meta,
                            ctx.step,
                            ledger,
                        );
                    }
                }

                match out {
                    Ok(PutCasOutcome::Committed(m)) => (
                        HostResp::CasCommitted(meta_to_wire(m)),
                        format!("r2_put_ok({key})"),
                    ),
                    Ok(PutCasOutcome::PreconditionFailed { current_etag }) => {
                        ledger.sometimes("leader_fenced_or_cas_conflict", true);
                        (
                            HostResp::CasConflict(current_etag),
                            format!("r2_put_412({key})"),
                        )
                    }
                    Err(e) => (HostResp::StorageErr(e), format!("r2_put_err({key})")),
                }
            }
            HostReq::R2Delete { key } => match self.r2.delete(&key, &self.faults, choices) {
                Ok(()) => {
                    mutated = true;
                    if let Some(rest) = key.strip_prefix("dst/refs/") {
                        if let Some(bname) = rest.strip_suffix(".json") {
                            self.known_branches.remove(bname);
                            self.prepared_branches.remove(bname);
                            // A branch created with this name later has its own
                            // lease, whose epochs start again.
                            self.max_epoch_by_branch.remove(bname);
                        }
                    }
                    (HostResp::OkUnit, format!("r2_del({key})"))
                }
                Err(e) => (HostResp::StorageErr(e), format!("r2_del_err({key})")),
            },
            HostReq::R2ListPrefix { prefix } => {
                match self.r2.list_prefix(&prefix, &self.faults, choices) {
                    Ok(items) => (
                        HostResp::List(items.into_iter().map(meta_to_wire).collect()),
                        format!("r2_list({prefix})"),
                    ),
                    Err(e) => (HostResp::StorageErr(e), format!("r2_list_err({prefix})")),
                }
            }
        };

        ReqHandled {
            resp_bytes: serde_json::to_vec(&resp).expect("serialize HostResp"),
            trace_summary: summary,
            check_invariants: mutated,
        }
    }

    fn on_complete(
        &mut self,
        meta: &Self::OpMeta,
        result_bytes: &[u8],
        ctx: &OpCtx<'_>,
        ledger: &mut PropertyLedger,
    ) -> String {
        let res: GuestResult =
            serde_json::from_slice(result_bytes).expect("valid GuestResult JSON");
        self.soak_on_complete(&meta.op, matches!(res, GuestResult::Rejected { .. }));
        self.open_deploys.remove(&meta.deploy_ordinal);
        match res {
            GuestResult::WriteCommitted {
                branch,
                tip_txid,
                coalesced_pages,
                fenced_demotions,
                active_borrows,
            } => {
                ledger.always(
                    "zero_xfetch_borrow_leaks",
                    active_borrows == 0,
                    ctx.step,
                    || format!("leaked {active_borrows} xFetch borrows after WriteCommitted"),
                );
                let durable_tip = self.tip_by_branch.get(&branch).copied().unwrap_or(0);
                ledger.always(
                    "acked_write_durable_in_r2",
                    durable_tip >= tip_txid && tip_txid > 0,
                    ctx.step,
                    || {
                        format!(
                            "guest acked WriteCommitted({branch}, txid={tip_txid}) but R2 durable tip is {durable_tip}"
                        )
                    },
                );
                ledger.sometimes("write_committed", true);
                self.soak_check_ack(meta, ctx.step, ledger);
                if coalesced_pages > 0 {
                    ledger.sometimes("group_commit_coalesced", true);
                }
                if fenced_demotions > 0 {
                    ledger.sometimes("leader_fenced_or_cas_conflict", true);
                }
                if self.in_quiet && branch == "main" && !self.quiet_write_discharged {
                    self.quiet_write_discharged = true;
                    ledger.discharge(WRITE_COMMITS_AFTER_QUIET, "main");
                }
                format!("write_ok({branch}, txid={tip_txid}, coalesced={coalesced_pages})")
            }
            GuestResult::KeyedRequestDone {
                key,
                txid,
                error,
                active_borrows,
            } => {
                ledger.always(
                    "zero_xfetch_borrow_leaks",
                    active_borrows == 0,
                    ctx.step,
                    || format!("leaked {active_borrows} xFetch borrows after KeyedRequestDone"),
                );
                let Some(txid) = txid else {
                    return format!("keyed_err({key}, {})", error.unwrap_or_default());
                };
                ledger.sometimes("keyed_request_committed", true);
                // A revert of `main` can drop the key's record, and then the key runs again.
                let reverts = self.main_reverts;
                let reverted = |since: u64| since != reverts;
                match self.keyed_first_txid.get(&key).copied() {
                    Some((first, since))
                        if !reverted(since) && !reverted(meta.reverts_at_spawn) =>
                    {
                        ledger.always(
                            "keyed_retry_returns_first_txid",
                            txid == first,
                            ctx.step,
                            || format!("key {key} first returned txid={first}, then txid={txid}"),
                        );
                        ledger.sometimes("keyed_retry_replayed", true);
                    }
                    _ => {
                        self.keyed_first_txid
                            .insert(key.clone(), (txid, meta.reverts_at_spawn));
                    }
                }
                format!("keyed_ok({key}, txid={txid})")
            }
            GuestResult::RequestDone {
                branch,
                error,
                changes,
                before,
                session,
                tip_txid,
                rows,
                active_borrows,
            } => {
                ledger.always(
                    "zero_xfetch_borrow_leaks",
                    active_borrows == 0,
                    ctx.step,
                    || format!("leaked {active_borrows} xFetch borrows after RequestDone"),
                );
                // Requests don't share a session, so whatever one leaves on the connection
                // reaches the next request, which may come from another client.
                ledger.always(
                    "request_ends_outside_transaction",
                    !session.in_transaction,
                    ctx.step,
                    || {
                        format!(
                            "a request on '{branch}' left its transaction open (error: {error:?})"
                        )
                    },
                );
                ledger.always(
                    "request_leaves_no_attached_databases",
                    session.attached.is_empty(),
                    ctx.step,
                    || {
                        format!(
                            "a request on '{branch}' left {:?} attached (error: {error:?})",
                            session.attached
                        )
                    },
                );
                ledger.always(
                    "request_leaves_no_temp_objects",
                    session.temp_objects == 0,
                    ctx.step,
                    || {
                        format!(
                            "a request on '{branch}' left {} temp objects (error: {error:?})",
                            session.temp_objects
                        )
                    },
                );
                ledger.always(
                    "request_leaves_pragmas_unchanged",
                    session.pragmas == before.pragmas,
                    ctx.step,
                    || {
                        format!(
                            "a request on '{branch}' changed connection pragmas from {:?} to {:?}",
                            before.pragmas, session.pragmas
                        )
                    },
                );
                // The read that followed ran on the connection as the request left it, so
                // rows that no commit made durable would not match a recorded snapshot.
                if let (true, Some(rows)) = (tip_txid > 0, &rows) {
                    let matches_known = self
                        .valid_snapshots_by_branch_txid
                        .get(&(branch.clone(), tip_txid))
                        .is_some_and(|snaps| snaps.contains(rows));
                    ledger.always(
                        "request_read_matches_linearizable_snapshot",
                        matches_known,
                        ctx.step,
                        || {
                            format!(
                                "the read after a request on '{branch}' at txid={tip_txid} returned {} rows that no commit made durable: {:?}",
                                rows.len(),
                                &rows[..rows.len().min(5)]
                            )
                        },
                    );
                }
                // The tip comes from the read after the request, which a fault can fail.
                if error.is_none() && changes > 0 && rows.is_some() {
                    let durable_tip = self.tip_by_branch.get(&branch).copied().unwrap_or(0);
                    ledger.always(
                        "acked_request_durable_in_r2",
                        durable_tip >= tip_txid && tip_txid > 0,
                        ctx.step,
                        || {
                            format!(
                                "a request on '{branch}' acked {changes} changes at txid={tip_txid} but R2's durable tip is {durable_tip}"
                            )
                        },
                    );
                    ledger.sometimes("request_committed_changes", true);
                }
                match &error {
                    Some(e) if e.contains("ended inside a transaction") => {
                        ledger.sometimes("request_rolled_back_open_transaction", true);
                    }
                    Some(_) => ledger.sometimes("request_failed", true),
                    None => {}
                }
                match error {
                    Some(e) => format!("request_err({branch}, {e})"),
                    None => format!("request_ok({branch}, changes={changes}, txid={tip_txid})"),
                }
            }
            GuestResult::ReadSnapshot {
                branch,
                tip_txid,
                rows,
                integrity_ok,
                fk_ok,
                xfetch_hits,
                active_borrows,
                ..
            } => {
                ledger.always(
                    "zero_xfetch_borrow_leaks",
                    active_borrows == 0,
                    ctx.step,
                    || format!("leaked {active_borrows} xFetch borrows after ReadSnapshot"),
                );
                ledger.always(
                    "guest_integrity_and_fk_ok",
                    integrity_ok && fk_ok,
                    ctx.step,
                    || {
                        format!(
                            "guest ReadSnapshot on '{branch}' failed integrity ({integrity_ok}) or FK ({fk_ok})"
                        )
                    },
                );

                // Linearizability check: if `tip_txid > 0`, `(branch, tip_txid)` MUST match a
                // genuinely committed snapshot recorded in `valid_snapshots_by_branch_txid`!
                if tip_txid > 0 {
                    let matches_known = self
                        .valid_snapshots_by_branch_txid
                        .get(&(branch.clone(), tip_txid))
                        .is_some_and(|snaps| snaps.contains(&rows));
                    ledger.always(
                        "read_matches_linearizable_snapshot",
                        matches_known,
                        ctx.step,
                        || {
                            format!(
                                "guest read non-linearizable rows on '{branch}' at txid={tip_txid}: got {} rows {:?}",
                                rows.len(),
                                &rows[..rows.len().min(5)]
                            )
                        },
                    );
                }
                if xfetch_hits > 0 {
                    ledger.sometimes("xfetch_zero_copy_hit", true);
                }
                if let GuestOp::ReadVerify {
                    switch_branches, ..
                } = &meta.op
                {
                    if !switch_branches.is_empty() {
                        ledger.sometimes("branch_switched_via_pragma", true);
                    }
                }
                format!(
                    "read_ok({branch}, txid={tip_txid}, rows={}, xfetch={xfetch_hits})",
                    rows.len()
                )
            }
            GuestResult::BranchCreated {
                name,
                fork_txid,
                schema_only,
            } => {
                self.known_branches.insert(name.clone());
                ledger.sometimes("branch_created", true);
                format!("branch_created({name}, fork={fork_txid}, schema_only={schema_only})")
            }
            GuestResult::BranchDdlPrepared {
                branch,
                category_b_shadow,
                tip_txid,
            } => {
                self.prepared_branches.insert(branch.clone());
                ledger.sometimes("branch_ddl_prepared", true);
                format!("ddl_prepared({branch}, cat_b={category_b_shadow}, txid={tip_txid})")
            }
            GuestResult::Deployed {
                source,
                target,
                shadow_tables_copied,
                backfill_batches,
                tip_txid,
            } => {
                self.prepared_branches.remove(&source);
                ledger.sometimes("deploy_completed", true);
                if shadow_tables_copied > 0 {
                    ledger.sometimes("online_shadow_deploy_completed", true);
                }
                if self.deploy_ran_alone(meta) {
                    if let Some(last) = meta.deploy_last_head.as_ref() {
                        if let Some(objects) = self.schema_by_manifest.get(last) {
                            let left: Vec<&str> = objects
                                .iter()
                                .filter(|e| is_deploy_artifact(e))
                                .map(|e| e.1.as_str())
                                .collect();
                            ledger.sometimes("deploy_shadow_objects_checked", true);
                            ledger.always(
                                "deploy_leaves_no_shadow_objects",
                                left.is_empty(),
                                ctx.step,
                                || {
                                    format!(
                                        "deploy {source}->{target} succeeded but its last commit {last} still holds {left:?}"
                                    )
                                },
                            );
                        }
                    }
                }
                format!(
                    "deployed({source}->{target}, shadow={shadow_tables_copied}, chunks={backfill_batches}, txid={tip_txid})"
                )
            }
            GuestResult::Reverted { target, tip_txid } => {
                ledger.sometimes("revert_completed", true);
                if target == "main" {
                    if let (Some(expected_pre), Some(actual_post)) = (
                        &self.pre_deploy_rows_on_main,
                        self.latest_rows_by_branch.get("main"),
                    ) {
                        // When no new write landed after revert before `on_complete`, rows match
                        // the exact pre-deploy snapshot bit-for-bit!
                        if self.tip_by_branch.get("main") == Some(&tip_txid) {
                            ledger.always(
                                "revert_restores_exact_pre_deploy_rows",
                                expected_pre == actual_post,
                                ctx.step,
                                || {
                                    format!(
                                        "revert on main expected {} rows, got {} rows",
                                        expected_pre.len(),
                                        actual_post.len()
                                    )
                                },
                            );
                        }
                    }
                }
                format!("reverted({target}, txid={tip_txid})")
            }
            GuestResult::MaintenanceDone {
                compacted,
                expired_branches,
                deleted_segments,
            } => {
                if compacted || deleted_segments > 0 || !expired_branches.is_empty() {
                    ledger.sometimes("compaction_or_gc_ran", true);
                }
                format!(
                    "maint(compacted={compacted}, expired={}, gc_del={deleted_segments})",
                    expired_branches.len()
                )
            }
            GuestResult::Rejected {
                reason,
                fenced,
                checksum_failures,
                active_borrows,
                leftovers_removed,
            } => {
                if leftovers_removed > 0 {
                    ledger.sometimes("deploy_leftovers_removed_by_caller", true);
                }
                ledger.always(
                    "zero_xfetch_borrow_leaks",
                    active_borrows == 0,
                    ctx.step,
                    || format!("leaked {active_borrows} xFetch borrows on error path: {reason}"),
                );
                if matches!(meta.op, GuestOp::DeployBranch { .. }) {
                    if reason.contains("UNIQUE") {
                        ledger.sometimes("deploy_refused_by_unique_constraint", true);
                    }
                    self.check_failed_deploy(meta, &reason, ctx.step, ledger);
                }
                if fenced {
                    ledger.sometimes("leader_fenced_or_cas_conflict", true);
                }
                if checksum_failures > 0 {
                    ledger.sometimes("bitflip_checksum_caught", true);
                }
                format!("rejected({reason})")
            }
        }
    }

    fn on_quiet(&mut self, step: u64, ledger: &mut PropertyLedger) {
        self.faults = R2FaultConfig::none();
        self.in_quiet = true;
        self.quiet_write_discharged = false;
        ledger.eventually(
            WRITE_COMMITS_AFTER_QUIET,
            "main",
            QUIET_RECOVERY_MS,
            step,
            || "a write batch on main commits after faults cease".to_string(),
        );
    }

    fn check_invariants(&self, step: u64, ledger: &mut PropertyLedger) {
        // Cross-branch GC & compaction safety invariant: every segment referenced by the
        // `head_manifest` or `pre_deploy_manifest` of every non-expired branch MUST exist in R2!
        for (key, bytes) in &self.r2.objects {
            if !key.starts_with("dst/refs/") || !key.ends_with(".json") {
                continue;
            }
            let Ok(bref) = decode_metadata::<BranchRef>(bytes) else {
                continue;
            };
            if !bref.is_live() || bref.is_expired(self.last_now_ms) {
                continue;
            }
            let mut manifests_to_check = vec![bref.head_manifest.clone()];
            let head_full = format!("dst/{}", bref.head_manifest);
            if let Some(m_raw) = self.r2.objects.get(&head_full) {
                if let Ok(head_m) = decode_metadata::<Manifest>(m_raw) {
                    if let Some(pre) = head_m.pre_deploy_manifest {
                        manifests_to_check.push(pre);
                    }
                }
            }
            for m_rel in manifests_to_check {
                let m_full = format!("dst/{m_rel}");
                let Some(m_raw) = self.r2.objects.get(&m_full) else {
                    ledger.always("live_branch_segments_never_404", false, step, || {
                        format!(
                            "live branch '{}' references missing manifest {}",
                            bref.branch, m_full
                        )
                    });
                    return;
                };
                if let Ok(m) = decode_metadata::<Manifest>(m_raw) {
                    for seg in &m.segments {
                        let seg_full = format!("dst/{}", seg.key);
                        let exists = self.r2.objects.contains_key(&seg_full);
                        ledger.always("live_branch_segments_never_404", exists, step, || {
                            format!(
                                "live branch '{}' manifest {} references deleted LTX segment {} (404!)",
                                bref.branch, m_rel, seg_full
                            )
                        });
                        if !exists {
                            return;
                        }
                    }
                }
            }
        }
        ledger.always("live_branch_segments_never_404", true, step, String::new);
    }

    fn state_fingerprint(&self) -> String {
        let mut buf = Vec::new();
        for (k, v) in &self.r2.objects {
            buf.extend_from_slice(k.as_bytes());
            buf.push(0);
            buf.extend_from_slice(&(v.len() as u64).to_le_bytes());
            buf.extend_from_slice(&crc64(v).to_le_bytes());
        }
        format!(
            "objs={}:puts={}:cas412={}:flips={}:digest={:016x}",
            self.r2.objects.len(),
            self.r2.stats.puts,
            self.r2.stats.cas_conflicts,
            self.r2.stats.bitflips_injected,
            crc64(&buf)
        )
    }
}

fn op_label(op: &GuestOp) -> String {
    match op {
        GuestOp::GroupWrite { branch, ops } => format!("write({branch}, n={})", ops.len()),
        GuestOp::ReadVerify {
            branch,
            switch_branches,
            ..
        } => format!("read({branch}, sw={})", switch_branches.len()),
        GuestOp::CreateBranch {
            name, schema_only, ..
        } => format!("mkbranch({name}, schema_only={schema_only})"),
        GuestOp::PrepareBranchDdl {
            branch,
            category_b_shadow,
            unique,
        } => format!("prep_ddl({branch}, cat_b={category_b_shadow}, unique={unique})"),
        GuestOp::DeployBranch { source, target, .. } => format!("deploy({source}->{target})"),
        GuestOp::RevertDeploy { target } => format!("revert({target})"),
        GuestOp::Request { branch, sql } => format!("request({branch}, {} bytes)", sql.len()),
        GuestOp::KeyedRequest { key, .. } => format!("keyed_request({key})"),
        GuestOp::CompactAndGc { branch, run_gc } => format!("maint({branch}, gc={run_gc})"),
    }
}
