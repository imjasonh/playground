//! Soak scale for the `ltx-vfs` harness. `main` starts with a 50,000-row
//! `orders` table, one operation at a time walks a deploy pipeline (fork a
//! `schema_only` branch, prepare a Category B rewrite on it, deploy it onto
//! `main` through a shadow table, revert it), and the other 20 slots commit
//! write batches to `main`.
//!
//! The harness keeps the rows of `main`'s head in a model. Every commit to
//! `main` must turn the previous head's rows into its own the way the
//! committing operation says: a write batch applies its row operations, a
//! deploy step or a compaction keeps the rows, and a revert restores the rows
//! of the pre-deploy manifest. The cutover and the revert also pass
//! `PRAGMA integrity_check`.

use crate::protocol::GuestOp;
use crate::protocol::IsolateConfig;
use crate::protocol::RowOp;
use crate::target::LtxVfsTarget;
use crate::target::OpMeta;
use crate::target::R2OracleView;
use ltx_vfs::engine::LtxDatabase;
use ltx_vfs::engine::SqlValue;
use ltx_vfs::pagemap::decode_metadata;
use ltx_vfs::pagemap::BranchRef;
use ltx_vfs::pagemap::Manifest;
use ltx_vfs::sequencer::NodeConfig;
use ltx_vfs::store::MemObjectStore;
use ltx_vfs::store::SyncObjectStore;
use std::collections::BTreeMap;
use std::sync::Arc;
use uatu::choices::Choices;
use uatu::properties::PropertyLedger;
use uatu::sim::ScheduleConfig;
use uatu::sim::SimConfig;
use uatu::target::VmFaultConfig;
use uatu_cf::R2FaultConfig;

/// Environment variable that switches the harness to soak scale when set to
/// `1`, for `explore`, `replay`, `shrink`, and `check-determinism`.
pub const SOAK_ENV: &str = "LTX_UATU_SOAK";

/// Rows in `main`'s `orders` table when a soak run starts.
pub const SOAK_ROWS: i64 = 50_000;

/// Write operations in flight beside the deploy pipeline.
pub const SOAK_WRITERS: usize = 20;

/// Rows that each backfill step of the soak deploy copies.
pub const SOAK_CHUNK_ROWS: usize = 10_000;

/// Ids past the seeded rows that write batches may insert.
const SOAK_NEW_IDS: i64 = 500;

/// The clock of the seeding database. It is far enough before the universe's
/// first tick that the seed's writer lease has expired.
const SEED_NOW_MS: i64 = 1_699_990_000_000;

const SEED_SCHEMA: &str =
    "CREATE TABLE orders (id INTEGER PRIMARY KEY, amount INTEGER NOT NULL, note TEXT); \
     CREATE INDEX idx_orders_amount ON orders(amount);";

type Rows = BTreeMap<i64, i64>;

/// The size of a soak run.
#[derive(Debug, Clone)]
pub struct SoakConfig {
    pub rows: i64,
    pub chunk_rows: usize,
}

impl Default for SoakConfig {
    fn default() -> Self {
        Self {
            rows: SOAK_ROWS,
            chunk_rows: SOAK_CHUNK_ROWS,
        }
    }
}

/// The next step of the deploy pipeline.
#[derive(Debug, Clone)]
enum Stage {
    CreateBranch,
    Prepare(String),
    Deploy(String),
    Revert,
}

/// Rejections in a row after which the pipeline starts over on a new branch.
const STAGE_ATTEMPTS: u32 = 3;

/// The largest body one soak read returns. uatu delivers a response with
/// 50 million fuel, which runs out decoding a body of about 100 KB; this
/// leaves room to spare.
const SOAK_MAX_READ_BYTES: u64 = 32 * 1024;

/// The soak state of an [`LtxVfsTarget`].
#[derive(Debug, Clone)]
pub struct Soak {
    cfg: SoakConfig,
    /// The rows of `main`'s head manifest and of the pre-deploy manifest it
    /// pins, keyed by manifest.
    models: BTreeMap<String, Arc<Rows>>,
    stage: Stage,
    stage_failures: u32,
    pipeline_running: bool,
    branch_seq: u64,
}

impl Soak {
    /// Reports whether a deploy or a revert of `main` is in flight.
    pub fn deploy_in_flight(&self) -> bool {
        self.pipeline_running && matches!(self.stage, Stage::Deploy(_) | Stage::Revert)
    }
}

/// The R2 faults of a soak run. They are rarer than the default ones because
/// a deploy that copies 50,000 rows makes hundreds of requests, and any write
/// that fails stops it.
pub fn soak_r2_faults() -> R2FaultConfig {
    R2FaultConfig {
        transient_permille: 3,
        permanent_permille: 1,
        unknown_outcome_permille: 2,
        brownout_start_permille: 1,
        brownout_len_range: (2, 3),
        corrupt_bitflip_permille: 1,
        stale_list_permille: 5,
        abandoned_permille: 0,
        abandoned_retry_permille: 0,
    }
}

/// The simulator configuration of a soak run: the deploy pipeline and 20
/// writers in flight, short ticks so a 15-second lease outlives the gap
/// between a deploy's requests, crashes and clock jumps rare enough that a
/// deploy can finish, and enough fuel for a cutover that compares 50,000
/// rowids in one poll. Worker crashes stand in for fuel kills, which would
/// double the rate at which a deploy dies.
pub fn soak_sim_config() -> SimConfig {
    SimConfig {
        max_concurrent: SOAK_WRITERS + 1,
        warm_pool: SOAK_WRITERS + 1,
        faults: VmFaultConfig {
            worker_crash_permille: 1,
            clock_jump_permille: 1,
            clock_jump_range_ms: (5_500, 60_000),
            clock_skew_ms: 1_000,
            fuel_kill_permille: 0,
        },
        schedule: ScheduleConfig {
            tick_ms: (5, 60),
            op_deadline_ms: 30 * 60_000,
            poll_fuel: 4_000_000_000,
            ..ScheduleConfig::default()
        },
    }
}

/// The cache sizes and lease of a soak isolate: big enough to hold `orders`
/// and its shadow copy, with request retries.
pub fn soak_isolate_config(id: u64) -> IsolateConfig {
    IsolateConfig {
        id,
        node_id: "iso-leader".to_string(),
        tier1_frames: 1024,
        tier2_bytes: 8 * 1024 * 1024,
        prefetch_max_bytes: 512 * 1024,
        lease_ttl_ms: 15_000,
        retries: 3,
        max_read_bytes: SOAK_MAX_READ_BYTES,
    }
}

fn seed_amount(id: i64) -> i64 {
    10 + (id * 7_919) % 10_000
}

fn apply_ops(rows: &Rows, ops: &[RowOp]) -> Rows {
    let mut out = rows.clone();
    for op in ops {
        match op {
            RowOp::Upsert { id, amount, .. } => {
                out.insert(*id, *amount);
            }
            RowOp::Delete { id } => {
                out.remove(id);
            }
        }
    }
    out
}

/// Describes the first rows on which `got` and `want` differ.
fn rows_diff(got: &Rows, want: &Rows) -> String {
    let mut diffs = Vec::new();
    for (id, amount) in want {
        match got.get(id) {
            Some(g) if g == amount => {}
            Some(g) => diffs.push(format!("id {id}: amount {g}, want {amount}")),
            None => diffs.push(format!("id {id}: missing, want {amount}")),
        }
        if diffs.len() >= 5 {
            break;
        }
    }
    for (id, amount) in got {
        if diffs.len() >= 5 {
            break;
        }
        if !want.contains_key(id) {
            diffs.push(format!("id {id}: amount {amount}, want no row"));
        }
    }
    format!(
        "{} rows, want {}: {}",
        got.len(),
        want.len(),
        diffs.join("; ")
    )
}

fn is_pipeline_op(op: &GuestOp) -> bool {
    !matches!(
        op,
        GuestOp::GroupWrite { .. } | GuestOp::CompactAndGc { .. }
    )
}

impl LtxVfsTarget {
    /// Returns a target whose `main` holds `cfg.rows` rows of `orders`, built
    /// by a native `LtxDatabase` and copied into the simulated bucket.
    pub fn soak(faults: R2FaultConfig, cfg: SoakConfig) -> Self {
        let mut target = Self::new(faults);
        let store = Arc::new(MemObjectStore::new());
        let seed_cfg = NodeConfig {
            node_id: "soak-seed".to_string(),
            db_id: "dst".to_string(),
            ..NodeConfig::default()
        };
        let mut seed = LtxDatabase::open_sync(
            "soak-seed.db",
            seed_cfg,
            Arc::clone(&store) as Arc<dyn SyncObjectStore>,
            "main",
            SEED_NOW_MS,
        )
        .expect("open the soak seed database");
        seed.execute_sync(SEED_SCHEMA, SEED_NOW_MS)
            .expect("create the soak schema");
        let fill = format!(
            "WITH RECURSIVE n(i) AS (SELECT 1 UNION ALL SELECT i + 1 FROM n WHERE i < {rows}) \
             INSERT INTO orders (id, amount, note) SELECT i, 10 + (i * 7919) % 10000, 's' || i FROM n;",
            rows = cfg.rows
        );
        seed.execute_sync(&fill, SEED_NOW_MS)
            .expect("fill the soak table");
        drop(seed);

        for key in store.keys() {
            let (bytes, meta) = store
                .get_with_meta(&key)
                .expect("read a seed object")
                .expect("seed object exists");
            target.r2.next_etag_seq += 1;
            let etag = format!("etag-{}", target.r2.next_etag_seq);
            target.r2.etags.insert(key.clone(), etag);
            target
                .r2
                .modified_at_ms
                .insert(key.clone(), meta.last_modified_ms);
            target.r2.objects.insert(key, bytes);
        }

        let bref: BranchRef =
            decode_metadata(&target.r2.objects["dst/refs/main.json"]).expect("seed BranchRef");
        let manifest: Manifest =
            decode_metadata(&target.r2.objects[&format!("dst/{}", bref.head_manifest)])
                .expect("seed Manifest");
        target.main_bootstrapped = true;
        target
            .tip_by_branch
            .insert("main".to_string(), manifest.tip_txid);
        target
            .max_epoch_by_branch
            .insert("main".to_string(), manifest.epoch);

        let rows: Rows = (1..=cfg.rows).map(|id| (id, seed_amount(id))).collect();
        let mut models = BTreeMap::new();
        models.insert(bref.head_manifest, Arc::new(rows));
        target.soak = Some(Soak {
            cfg,
            models,
            stage: Stage::CreateBranch,
            stage_failures: 0,
            pipeline_running: false,
            branch_seq: 1,
        });
        target
    }

    /// Picks the next soak operation: the pipeline's next step when no
    /// pipeline operation is in flight, and otherwise a write batch or, now
    /// and then, a compaction of `main`.
    pub(crate) fn soak_next_op(&mut self, choices: &mut Choices) -> GuestOp {
        let soak = self.soak.as_mut().expect("soak target");
        if !soak.pipeline_running {
            soak.pipeline_running = true;
            return match &soak.stage {
                Stage::CreateBranch => GuestOp::CreateBranch {
                    name: format!("soak-{}", soak.branch_seq),
                    parent: "main".to_string(),
                    schema_only: true,
                    ttl_ms: None,
                },
                Stage::Prepare(branch) => GuestOp::PrepareBranchDdl {
                    branch: branch.clone(),
                    category_b_shadow: true,
                    unique: false,
                },
                Stage::Deploy(branch) => GuestOp::DeployBranch {
                    source: branch.clone(),
                    target: "main".to_string(),
                    chunk_rows: soak.cfg.chunk_rows,
                },
                Stage::Revert => GuestOp::RevertDeploy {
                    target: "main".to_string(),
                },
            };
        }
        if choices.chance(80, 1000) {
            return GuestOp::CompactAndGc {
                branch: "main".to_string(),
                run_gc: choices.chance(500, 1000),
            };
        }
        let id_range = (soak.cfg.rows + SOAK_NEW_IDS) as usize;
        let count = choices.gen_range(8) + 2;
        GuestOp::GroupWrite {
            branch: "main".to_string(),
            ops: self.generate_row_ops(choices, count, id_range),
        }
    }

    /// Notes which operations run now, so a pipeline operation that crashed
    /// is started again.
    pub(crate) fn soak_on_spawn(&mut self, active: &[&OpMeta], ledger: &mut PropertyLedger) {
        let Some(soak) = self.soak.as_mut() else {
            return;
        };
        soak.pipeline_running = active.iter().any(|m| is_pipeline_op(&m.op));
        let deploying = active
            .iter()
            .any(|m| matches!(m.op, GuestOp::DeployBranch { .. }));
        let writers = active
            .iter()
            .filter(|m| matches!(m.op, GuestOp::GroupWrite { .. }))
            .count();
        if deploying && writers >= SOAK_WRITERS {
            ledger.sometimes("soak_deploy_beside_20_writers", true);
        }
    }

    /// Moves the pipeline on after one of its operations ends.
    pub(crate) fn soak_on_complete(&mut self, op: &GuestOp, rejected: bool) {
        let main_has_pre_deploy = self.main_has_pre_deploy;
        let Some(soak) = self.soak.as_mut() else {
            return;
        };
        if !is_pipeline_op(op) {
            return;
        }
        soak.pipeline_running = false;
        if rejected {
            soak.stage_failures += 1;
            let start_over = match &soak.stage {
                Stage::CreateBranch => true,
                Stage::Revert => !main_has_pre_deploy,
                Stage::Prepare(_) | Stage::Deploy(_) => soak.stage_failures >= STAGE_ATTEMPTS,
            };
            if start_over {
                soak.branch_seq += 1;
                soak.stage = Stage::CreateBranch;
                soak.stage_failures = 0;
            }
            return;
        }
        soak.stage_failures = 0;
        soak.stage = match op {
            GuestOp::CreateBranch { name, .. } => Stage::Prepare(name.clone()),
            GuestOp::PrepareBranchDdl { branch, .. } => Stage::Deploy(branch.clone()),
            GuestOp::DeployBranch { .. } => Stage::Revert,
            _ => {
                soak.branch_seq += 1;
                Stage::CreateBranch
            }
        };
    }

    /// Checks that the write batch `op` acknowledged was in the commit that
    /// the harness saw it make.
    pub(crate) fn soak_check_ack(&self, meta: &OpMeta, step: u64, ledger: &mut PropertyLedger) {
        if self.soak.is_none() {
            return;
        }
        let GuestOp::GroupWrite { branch, ops } = &meta.op else {
            return;
        };
        // Deletes of rows that don't exist change no page and commit nothing.
        let rest_may_commit_nothing = ops[meta.soak_applied..]
            .iter()
            .all(|op| matches!(op, RowOp::Delete { .. }));
        ledger.always(
            "soak_acked_write_applied",
            branch != "main" || rest_may_commit_nothing,
            step,
            || format!("write batch {ops:?} was acknowledged, but no commit to main applied it"),
        );
    }

    /// Checks a commit to `main` against the model and records its rows.
    pub(crate) fn soak_verify_main_commit(
        &mut self,
        prev_ref: Option<&[u8]>,
        bref: &BranchRef,
        manifest: &Manifest,
        meta: &mut OpMeta,
        step: u64,
        ledger: &mut PropertyLedger,
    ) {
        let prev_head = prev_ref
            .and_then(|b| decode_metadata::<BranchRef>(b).ok())
            .map(|r| r.head_manifest);
        let models = &self.soak.as_ref().expect("soak target").models;
        let prev_rows = prev_head.as_ref().and_then(|h| models.get(h)).cloned();
        let pre_deploy_rows = match &meta.op {
            GuestOp::RevertDeploy { .. } => prev_head
                .as_ref()
                .and_then(|h| self.r2.objects.get(&format!("dst/{h}")))
                .and_then(|b| decode_metadata::<Manifest>(b).ok())
                .and_then(|m| m.pre_deploy_manifest)
                .and_then(|pre| models.get(&pre).cloned()),
            _ => None,
        };

        let deep = matches!(
            meta.op,
            GuestOp::DeployBranch { .. } | GuestOp::RevertDeploy { .. }
        );
        let Some(actual) = self.soak_read_main(bref, manifest, deep, &meta.op, step, ledger) else {
            return;
        };

        let tracked = match &meta.op {
            GuestOp::RevertDeploy { .. } => pre_deploy_rows.is_some(),
            _ => prev_rows.is_some(),
        };
        ledger.always("soak_model_tracks_main", tracked, step, || {
            format!(
                "no model rows for the manifest that the {:?} commit to main builds on (previous head {prev_head:?})",
                meta.op
            )
        });
        if let Some(prev) = &prev_rows {
            match &meta.op {
                GuestOp::GroupWrite { ops, .. } => {
                    // Each commit applies the next ops of the batch, or none
                    // when it only compacts. Take the longest run that
                    // matches, so trailing no-op deletes count as applied.
                    let done = meta.soak_applied.min(ops.len());
                    let applied = (done..=ops.len())
                        .rev()
                        .find(|&k| apply_ops(prev, &ops[done..k]) == actual);
                    if let Some(k) = applied {
                        meta.soak_applied = k;
                    }
                    ledger.always(
                        "soak_write_commit_applies_its_batch",
                        applied.is_some(),
                        step,
                        || {
                            let want = apply_ops(prev, &ops[done..]);
                            format!(
                                "commit of batch {ops:?} after {done} applied ops: {}",
                                rows_diff(&actual, &want)
                            )
                        },
                    );
                }
                GuestOp::RevertDeploy { .. } => {}
                GuestOp::DeployBranch { .. } => {
                    ledger.always(
                        "soak_deploy_step_preserves_rows",
                        actual == **prev,
                        step,
                        || {
                            format!(
                                "deploy commit {}: {}",
                                bref.head_manifest,
                                rows_diff(&actual, prev)
                            )
                        },
                    );
                }
                _ => {
                    ledger.always(
                        "soak_maintenance_preserves_rows",
                        actual == **prev,
                        step,
                        || format!("{:?} commit: {}", meta.op, rows_diff(&actual, prev)),
                    );
                }
            }
        }
        if let Some(want) = &pre_deploy_rows {
            ledger.always(
                "soak_revert_restores_pre_deploy_rows",
                actual == **want,
                step,
                || {
                    format!(
                        "revert commit {}: {}",
                        bref.head_manifest,
                        rows_diff(&actual, want)
                    )
                },
            );
        }

        self.main_has_pre_deploy = manifest.pre_deploy_manifest.is_some();
        self.tip_by_branch
            .insert("main".to_string(), manifest.tip_txid);
        let soak = self.soak.as_mut().expect("soak target");
        soak.models
            .insert(bref.head_manifest.clone(), Arc::new(actual));
        soak.models.retain(|k, _| {
            *k == bref.head_manifest || manifest.pre_deploy_manifest.as_ref() == Some(k)
        });
    }

    /// Reads the `(id, amount)` rows of `main` at `bref`'s head with a
    /// fault-free native `LtxDatabase`. With `deep`, it also runs
    /// `PRAGMA integrity_check` once the commit leaves no deploy artifacts.
    fn soak_read_main(
        &self,
        bref: &BranchRef,
        manifest: &Manifest,
        deep: bool,
        op: &GuestOp,
        step: u64,
        ledger: &mut PropertyLedger,
    ) -> Option<Rows> {
        let view = Arc::new(R2OracleView::for_head(&self.r2, bref, manifest));
        let cfg = NodeConfig {
            node_id: "soak-oracle".to_string(),
            db_id: "dst".to_string(),
            tier1_frames: 4_096,
            tier2_bytes: 0,
            prefetch_max_bytes: 4 * 1024 * 1024,
            ..NodeConfig::default()
        };
        let now = self.last_now_ms;
        let mut oracle = match LtxDatabase::open_sync(
            format!("soak-oracle-{step}.db"),
            cfg,
            view,
            "main",
            now,
        ) {
            Ok(db) => db,
            Err(e) => {
                ledger.always("soak_oracle_reads_main", false, step, || {
                    format!("oracle failed to open main at {}: {e}", bref.head_manifest)
                });
                return None;
            }
        };
        let artifacts = oracle
            .execute_sync(
                "SELECT COUNT(*) FROM sqlite_schema WHERE name LIKE '\\_ltx\\_%' ESCAPE '\\';",
                now,
            )
            .ok()
            .and_then(|qr| qr.rows.first().and_then(|r| r.first()).cloned());
        if deep && artifacts == Some(SqlValue::Integer(0)) {
            let ic = oracle.execute_sync("PRAGMA integrity_check;", now);
            let ic_ok = ic
                .as_ref()
                .ok()
                .and_then(|qr| qr.rows.first().and_then(|r| r.first()))
                == Some(&SqlValue::Text("ok".to_string()));
            ledger.always("soak_cutover_integrity_ok", ic_ok, step, || {
                format!(
                    "{op:?} left main at {} failing integrity_check: {ic:?}",
                    bref.head_manifest
                )
            });
            if matches!(op, GuestOp::DeployBranch { .. }) {
                let columns = oracle
                    .execute_sync("SELECT name FROM pragma_table_info('orders');", now)
                    .map(|qr| qr.rows.len())
                    .unwrap_or(0);
                if columns == 2 {
                    ledger.sometimes("soak_cutover_committed", true);
                }
            }
        }
        let qr = match oracle.execute_sync("SELECT id, amount FROM orders;", now) {
            Ok(qr) => qr,
            Err(e) => {
                ledger.always("soak_oracle_reads_main", false, step, || {
                    format!(
                        "oracle failed to read orders at {}: {e}",
                        bref.head_manifest
                    )
                });
                return None;
            }
        };
        ledger.always("soak_oracle_reads_main", true, step, String::new);
        Some(
            qr.rows
                .iter()
                .filter_map(|r| match (r.first(), r.get(1)) {
                    (Some(SqlValue::Integer(id)), Some(SqlValue::Integer(amount))) => {
                        Some((*id, *amount))
                    }
                    _ => None,
                })
                .collect(),
        )
    }
}
