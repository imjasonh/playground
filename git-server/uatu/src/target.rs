//! `git-server` target adapter for `uatu`.
//!
//! Encapsulates all `git-server`-specific concerns—simulated Cloudflare R2 and
//! Durable Objects, Git pack/push/fetch/repack workload generation, and
//! Git/storage invariants—behind the generic [`crate::target::Target`] trait.

use crate::protocol::{GuestResult, HostReq, HostResp};
use crate::services::{FaultConfig, SimBackend};
use crate::workload::{GitClientModel, OpMeta, PushStatus, REPO_NAME};
use git_server::object::{parse_commit, parse_tree, ObjType, Oid};
use git_server::odb::{index_key, pack_key, Odb};
use git_server::storage::{MemStore, Store};
use std::collections::BTreeSet;
use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll, RawWaker, RawWakerVTable, Waker};
use uatu::choices::Choices;
use uatu::properties::PropertyLedger;
use uatu::target::{OpCtx, ReqHandled, Target};

/// The `eventually` property that a push succeeds once faults stop.
pub const PUSH_ACCEPTED_AFTER_QUIET: &str = "push_accepted_after_quiet";

/// How long after faults stop a push must be accepted: twice the default
/// `ScheduleConfig::op_deadline_ms`, so an operation already in flight can
/// finish and one retried push can run after it.
const PUSH_RECOVERY_MS: i64 = 120_000;

/// Per-worker metadata tracked alongside each `git-server` Worker VM.
#[derive(Debug, Clone)]
pub struct WorkerOpMeta {
    pub op: OpMeta,
    pub had_r2_transient: bool,
}

/// Pluggable [`Target`] implementation for testing `git-server` under
/// Cloudflare Workers/R2/Durable Object fault models.
#[derive(Debug, Clone)]
pub struct GitServerTarget {
    pub faults: FaultConfig,
    pub backend: SimBackend,
    pub client: GitClientModel,
    pub lease_owner: Option<u64>,
}

impl GitServerTarget {
    pub fn new(faults: FaultConfig) -> Self {
        Self {
            faults,
            backend: SimBackend::default(),
            client: GitClientModel::default(),
            lease_owner: None,
        }
    }
}

impl Default for GitServerTarget {
    fn default() -> Self {
        Self::new(FaultConfig::default())
    }
}

impl Target for GitServerTarget {
    type OpMeta = WorkerOpMeta;

    fn next_op(&mut self, choices: &mut Choices, now_ms: i64) -> (Vec<u8>, Self::OpMeta, String) {
        let (op, meta) = self.client.next_op(choices, now_ms);
        let label = meta_label(&meta);
        let bytes = serde_json::to_vec(&op).expect("serialize GuestOp");
        (
            bytes,
            WorkerOpMeta {
                op: meta,
                had_r2_transient: false,
            },
            label,
        )
    }

    fn on_spawn_active(&mut self, active_metas: &[&Self::OpMeta], ledger: &mut PropertyLedger) {
        let has_push = active_metas
            .iter()
            .any(|m| matches!(m.op, OpMeta::Push { .. } | OpMeta::MultiPush { .. }));
        let has_repack = active_metas
            .iter()
            .any(|m| matches!(m.op, OpMeta::Repack { .. }));
        if has_push && has_repack {
            ledger.sometimes("concurrent_push_and_repack", true);
        }
    }

    fn handle_req(
        &mut self,
        meta: &mut Self::OpMeta,
        req_bytes: &[u8],
        ctx: &OpCtx<'_>,
        choices: &mut Choices,
        ledger: &mut PropertyLedger,
    ) -> ReqHandled {
        let worker_id = ctx.op_id;
        let req: HostReq = serde_json::from_slice(req_bytes).expect("valid HostReq json");
        let req_tag = host_req_tag(&req);
        let is_do_write = matches!(
            req,
            HostReq::DoApplyPush { .. } | HostReq::DoApplyRepack { .. } | HostReq::R2Delete { .. }
        );

        let resp = self.backend.execute(&req, &self.faults, choices);
        match (&req, &resp) {
            (HostReq::DoRepackLease { .. }, HostResp::Bool(true)) => {
                self.lease_owner = Some(worker_id);
            }
            (HostReq::DoRepackUnlease { repo, .. }, HostResp::OkUnit) => {
                let prev_owner = self.lease_owner;
                let lease_cleared = self
                    .backend
                    .durable
                    .repos
                    .get(repo)
                    .is_none_or(|e| e.lease_until_ms == 0);
                let clobbered = lease_cleared
                    && matches!(
                        prev_owner,
                        Some(owner) if owner != worker_id && ctx.active_ops.contains(&owner)
                    );
                ledger.always(
                    "repack_unlease_only_by_holder",
                    !clobbered,
                    ctx.step,
                    || {
                        format!(
                            "worker w{worker_id} called repack_unlease and clobbered active lease held by w{prev_owner:?}"
                        )
                    },
                );
                if lease_cleared {
                    self.lease_owner = None;
                }
            }
            _ => {}
        }

        if let HostResp::StorageErr(ref msg) = resp {
            if msg.contains("10001") {
                meta.had_r2_transient = true;
            }
        }

        let trace_summary = format!("{req_tag} -> {}", host_resp_tag(&resp));
        let resp_bytes = serde_json::to_vec(&resp).expect("serialize HostResp");
        ReqHandled {
            resp_bytes,
            trace_summary,
            check_invariants: is_do_write,
        }
    }

    fn on_complete(
        &mut self,
        meta: &Self::OpMeta,
        result_bytes: &[u8],
        ctx: &OpCtx<'_>,
        ledger: &mut PropertyLedger,
    ) -> String {
        let step = ctx.step;
        let res: GuestResult =
            serde_json::from_slice(result_bytes).expect("valid GuestResult json");
        match (&meta.op, res) {
            (
                OpMeta::Push { .. }
                | OpMeta::MultiPush { .. }
                | OpMeta::TagPush { .. }
                | OpMeta::DeleteRef { .. },
                GuestResult::Http { status, body, .. },
            ) => {
                let pstatus = self
                    .client
                    .observe_push_response(step, &meta.op, status, &body);
                match pstatus {
                    PushStatus::Accepted | PushStatus::PartialAccept => {
                        ledger.sometimes("push_accepted", true);
                        ledger.discharge(PUSH_ACCEPTED_AFTER_QUIET, REPO_NAME);
                        if pstatus == PushStatus::PartialAccept {
                            ledger.sometimes("multi_push_partial_accept", true);
                        }
                        if matches!(meta.op, OpMeta::TagPush { .. }) {
                            ledger.sometimes("annotated_tag_push_accepted", true);
                        }
                        if matches!(
                            meta.op,
                            OpMeta::Push {
                                used_thin_delta: true,
                                ..
                            }
                        ) {
                            ledger.sometimes("thin_ref_delta_push_accepted", true);
                        }
                        if matches!(
                            meta.op,
                            OpMeta::Push {
                                used_ofs_delta: true,
                                ..
                            }
                        ) {
                            ledger.sometimes("ofs_delta_push_accepted", true);
                        }
                        if matches!(
                            meta.op,
                            OpMeta::Push {
                                deleted_file: true,
                                ..
                            }
                        ) {
                            ledger.sometimes("file_deleted_push_accepted", true);
                        }
                        if matches!(
                            meta.op,
                            OpMeta::Push {
                                used_gzip: true,
                                ..
                            }
                        ) {
                            ledger.sometimes("gzip_request_succeeded", true);
                        }
                        if meta.had_r2_transient {
                            ledger.sometimes("r2_transient_retry_survived", true);
                        }
                    }
                    PushStatus::Rejected(_) => {
                        ledger.sometimes("push_rejected_cas", true);
                    }
                    PushStatus::MalformedReport => {
                        ledger.always("valid_push_report", false, step, || {
                            format!(
                                "HTTP 200 push returned malformed report-status: {:?}",
                                String::from_utf8_lossy(&body)
                            )
                        });
                    }
                    PushStatus::UnpackFailed | PushStatus::HttpError(_) => {}
                }
                format!("done {} -> {pstatus:?}", meta_label(&meta.op))
            }
            (OpMeta::BadPush { kind }, GuestResult::Http { status, body, .. }) => {
                let pstatus = self
                    .client
                    .observe_push_response(step, &meta.op, status, &body);
                let rejected = !matches!(pstatus, PushStatus::Accepted | PushStatus::PartialAccept);
                ledger.always("bad_push_rejected", rejected, step, || {
                    format!(
                        "malformed push ({kind}) was accepted! status={status} body={:?}",
                        String::from_utf8_lossy(&body)
                    )
                });
                if rejected {
                    ledger.sometimes("bad_push_rejected_cleanly", true);
                }
                format!("done bad-push({kind}) -> HTTP {status} {pstatus:?}")
            }
            (OpMeta::Repack { .. }, GuestResult::Repack { ok, outcome }) => {
                if ok && outcome.starts_with("Repacked") {
                    ledger.sometimes("repack_consolidated", true);
                    if meta.had_r2_transient {
                        ledger.sometimes("r2_transient_retry_survived", true);
                    }
                } else if ok && outcome.starts_with("LostRace") {
                    ledger.sometimes("repack_lost_race", true);
                }
                format!("done repack -> ok={ok} {outcome}")
            }
            (OpMeta::HttpRepack, GuestResult::Http { status, .. }) => {
                if status == 200 {
                    ledger.sometimes("http_repack_succeeded", true);
                }
                format!("done http-repack -> HTTP {status}")
            }
            (
                OpMeta::Fetch {
                    want_oid,
                    has_have,
                    filtered,
                    shallow,
                    used_gzip,
                },
                GuestResult::Http { status, body, .. },
            ) => {
                if status == 200 {
                    let pack_check = verify_fetch_pack(
                        &body,
                        want_oid,
                        *has_have,
                        *filtered,
                        *shallow,
                        &self.client,
                    );
                    let ok = pack_check.is_ok();
                    ledger.always("fetch_200_valid_pack", ok, step, || {
                        format!(
                            "HTTP 200 fetch for {want_oid} (have={has_have}, filtered={filtered}, shallow={shallow}) invalid pack: {}",
                            pack_check.unwrap_err()
                        )
                    });
                    if ok {
                        ledger.sometimes("fetch_succeeded", true);
                        if *has_have {
                            ledger.sometimes("fetch_incremental_have_succeeded", true);
                        }
                        if *filtered {
                            ledger.sometimes("fetch_filtered_succeeded", true);
                        }
                        if *shallow {
                            ledger.sometimes("fetch_shallow_succeeded", true);
                        }
                        if *used_gzip {
                            ledger.sometimes("gzip_request_succeeded", true);
                        }
                    }
                }
                format!(
                    "done fetch({:.8}) -> HTTP {status} ({}B)",
                    want_oid,
                    body.len()
                )
            }
            (OpMeta::InfoRefs { service }, GuestResult::Http { status, body, .. }) => {
                if status == 200 {
                    let valid = git_server::pktline::parse_all(&body).is_ok();
                    ledger.always("info_refs_200_valid_pktline", valid, step, || {
                        format!("GET info/refs?service={service} returned invalid pkt-line")
                    });
                    if valid {
                        ledger.sometimes("info_refs_succeeded", true);
                    }
                }
                format!("done info-refs({service}) -> HTTP {status}")
            }
            (OpMeta::LsRefs { ref_updates }, GuestResult::Http { status, body, .. }) => {
                if status == 200 {
                    let valid = git_server::pktline::parse_all(&body).is_ok();
                    ledger.always("ls_refs_200_valid_pktline", valid, step, || {
                        "POST ls-refs returned invalid pkt-line".to_string()
                    });
                    if valid {
                        ledger.sometimes("ls_refs_succeeded", true);
                        self.client.observe_ls_refs(&body, *ref_updates);
                    }
                }
                format!("done ls-refs -> HTTP {status}")
            }
            (OpMeta::BlobRead { refname, path }, GuestResult::Http { status, body, .. }) => {
                if status == 200 {
                    let matches_known = self
                        .client
                        .commit_files
                        .values()
                        .any(|files| files.get(path).is_some_and(|b| b == &body));
                    ledger.always("blob_read_matches_known_state", matches_known, step, || {
                        format!(
                            "GET blob {refname}/{path} returned unknown content ({} bytes): {:?}",
                            body.len(),
                            String::from_utf8_lossy(&body)
                        )
                    });
                    if matches_known {
                        ledger.sometimes("blob_read_succeeded", true);
                    }
                }
                format!("done blob({refname}/{path}) -> HTTP {status}")
            }
            (OpMeta::BlameRead { refname, path }, GuestResult::Http { status, body, .. }) => {
                if status == 200 {
                    let check = verify_blame_json(&body, path, &self.client);
                    let ok = check.is_ok();
                    ledger.always("blame_200_matches_oracle", ok, step, || {
                        format!(
                            "GET blame {refname}/{path} failed semantic check: {}",
                            check.unwrap_err()
                        )
                    });
                    if ok {
                        ledger.sometimes("blame_read_succeeded", true);
                    }
                }
                format!("done blame({refname}/{path}) -> HTTP {status}")
            }
            (OpMeta::TreeRead { refname, subdir }, GuestResult::Http { status, body, .. }) => {
                if status == 200 {
                    let valid = serde_json::from_slice::<serde_json::Value>(&body).is_ok();
                    ledger.always("tree_200_valid_json", valid, step, || {
                        format!("GET tree {refname} ({subdir:?}) returned invalid JSON")
                    });
                    if valid {
                        ledger.sometimes("tree_read_succeeded", true);
                        if subdir.is_some() {
                            ledger.sometimes("tree_subdir_read_succeeded", true);
                        }
                    }
                }
                format!("done tree({refname}/{subdir:?}) -> HTTP {status}")
            }
            (OpMeta::RefsApi, GuestResult::Http { status, body, .. }) => {
                if status == 200 {
                    let valid = serde_json::from_slice::<serde_json::Value>(&body).is_ok();
                    ledger.always("refs_api_200_valid_json", valid, step, || {
                        "GET /api/refs returned invalid JSON".to_string()
                    });
                    if valid {
                        ledger.sometimes("refs_api_succeeded", true);
                    }
                }
                format!("done refs-api -> HTTP {status}")
            }
            (OpMeta::ErrorProbe { kind }, GuestResult::Http { status, body, .. }) => {
                let rejected = status >= 400
                    || (*kind == "bad_filter" && String::from_utf8_lossy(&body).contains("ERR "));
                ledger.always("error_probe_rejected", rejected, step, || {
                    format!(
                        "error probe ({kind}) unexpectedly returned HTTP {status}: {:?}",
                        String::from_utf8_lossy(&body)
                    )
                });
                if rejected {
                    ledger.sometimes("error_probe_rejected_cleanly", true);
                }
                format!("done probe({kind}) -> HTTP {status}")
            }
            (OpMeta::Status, GuestResult::Http { status, .. }) => {
                if status == 200 {
                    ledger.sometimes("status_succeeded", true);
                }
                format!("done status -> HTTP {status}")
            }
            (op, GuestResult::Error(e)) => format!("error ({}): {e}", meta_label(op)),
            (op, other) => format!("unexpected result ({}): {other:?}", meta_label(op)),
        }
    }

    fn op_label(&self, meta: &Self::OpMeta) -> String {
        meta_label(&meta.op)
    }

    fn on_quiet(&mut self, step: u64, ledger: &mut PropertyLedger) {
        self.faults = FaultConfig::none();
        self.backend.r2.brownout_remaining = 0;
        self.client.retry_push = true;
        ledger.eventually(
            PUSH_ACCEPTED_AFTER_QUIET,
            REPO_NAME,
            PUSH_RECOVERY_MS,
            step,
            || format!("no push to {REPO_NAME} was accepted after faults stopped"),
        );
    }

    fn check_invariants(&self, step: u64, ledger: &mut PropertyLedger) {
        check_git_server_invariants(&self.backend, &self.client, step, ledger);
    }

    fn record_tick_assertions(&self, ledger: &mut PropertyLedger) {
        ledger.sometimes(
            "repack_lease_expired_takeover",
            self.backend.do_stats.leases_expired_takeover > 0,
        );
        ledger.sometimes(
            "repack_deferred_delete_swept",
            self.backend.r2.stats.deletes > 0,
        );
        ledger.sometimes("repack_busy_lease", self.backend.do_stats.leases_busy > 0);
    }

    fn state_fingerprint(&self) -> String {
        let mut s = format!(
            "r2_objs={} do_repos={} acked={}",
            self.backend.r2.objects.len(),
            self.backend.durable.repos.len(),
            self.client.acked_pushes.len(),
        );
        if let Some(entry) = self.backend.durable.repos.get(REPO_NAME) {
            s.push_str(&format!(
                " ver={} refs={} packs={} retired={}",
                entry.version,
                entry.state.refs.len(),
                entry.state.packs.len(),
                entry.state.retired.len()
            ));
        }
        s
    }
}

// ---------------------------------------------------------------------------
// Deep git-server storage, graph, pack, and blame invariants
// ---------------------------------------------------------------------------

fn block_on_ready<F: Future>(fut: F) -> F::Output {
    fn clone(_: *const ()) -> RawWaker {
        RawWaker::new(std::ptr::null(), &VTABLE)
    }
    fn noop(_: *const ()) {}
    static VTABLE: RawWakerVTable = RawWakerVTable::new(clone, noop, noop, noop);
    let waker = unsafe { Waker::from_raw(RawWaker::new(std::ptr::null(), &VTABLE)) };
    let mut cx = Context::from_waker(&waker);
    let mut fut = Pin::from(Box::new(fut));
    match fut.as_mut().poll(&mut cx) {
        Poll::Ready(v) => v,
        Poll::Pending => panic!("MemStore future unexpectedly returned Pending"),
    }
}

fn filelog_key(repo: &str, id: &str) -> String {
    format!("{repo}/filelog/{id}")
}

fn check_git_server_invariants(
    backend: &SimBackend,
    client: &GitClientModel,
    step: u64,
    ledger: &mut PropertyLedger,
) {
    let Some(entry) = backend.durable.repos.get(REPO_NAME) else {
        return;
    };
    let state = &entry.state;

    let mut seen_packs = BTreeSet::new();
    let mut dup_pack = None;
    for p in &state.packs {
        if !seen_packs.insert(p.id.as_str()) {
            dup_pack = Some(p.id.clone());
            break;
        }
    }
    ledger.always("no_duplicate_pack_ids", dup_pack.is_none(), step, || {
        format!("duplicate pack id in RepoState.packs: {dup_pack:?}")
    });

    let mut seen_fl = BTreeSet::new();
    let mut dup_fl = None;
    for f in &state.filelog {
        if !seen_fl.insert(f.as_str()) {
            dup_fl = Some(f.clone());
            break;
        }
    }
    ledger.always("no_duplicate_filelog_ids", dup_fl.is_none(), step, || {
        format!("duplicate filelog id in RepoState.filelog: {dup_fl:?}")
    });

    let mut missing_pack_key = None;
    for p in &state.packs {
        let pk = pack_key(REPO_NAME, &p.id);
        let ik = index_key(REPO_NAME, &p.id);
        if !backend.r2.objects.contains_key(&pk) {
            missing_pack_key = Some(pk);
            break;
        }
        if !backend.r2.objects.contains_key(&ik) {
            missing_pack_key = Some(ik);
            break;
        }
    }
    ledger.always(
        "pack_manifest_backed_by_r2",
        missing_pack_key.is_none(),
        step,
        || {
            format!(
                "active pack missing in R2: {missing_pack_key:?} (packs={:?}, retired={:?})",
                state.packs.iter().map(|p| &p.id).collect::<Vec<_>>(),
                state.retired
            )
        },
    );

    let mut missing_fl_key = None;
    for f in &state.filelog {
        let fk = filelog_key(REPO_NAME, f);
        if !backend.r2.objects.contains_key(&fk) {
            missing_fl_key = Some(fk);
            break;
        }
    }
    ledger.always(
        "filelog_manifest_backed_by_r2",
        missing_fl_key.is_none(),
        step,
        || format!("active filelog segment missing in R2: {missing_fl_key:?}"),
    );

    let mut active_in_retired = None;
    for r in &state.retired {
        if seen_packs.contains(r.id.as_str()) || seen_fl.contains(r.id.as_str()) {
            active_in_retired = Some(r.id.clone());
            break;
        }
    }
    ledger.always(
        "active_pack_never_retired",
        active_in_retired.is_none(),
        step,
        || format!("active pack/filelog id also in retired list: {active_in_retired:?}"),
    );

    if missing_pack_key.is_none() && !state.refs.is_empty() {
        let mem = MemStore::default();
        for (k, v) in &backend.r2.objects {
            let _ = block_on_ready(mem.put(k, v.clone()));
        }
        let pack_ids: Vec<String> = state.packs.iter().map(|p| p.id.clone()).collect();
        git_server::odb::clear_index_cache_for_test();
        let odb = match block_on_ready(Odb::open(&mem, REPO_NAME, &pack_ids)) {
            Ok(o) => o,
            Err(e) => {
                ledger.always("refs_resolve_complete_graph", false, step, || {
                    format!("Odb::open failed: {e}")
                });
                return;
            }
        };

        let mut graph_err: Option<String> = None;
        'refs: for (refname, hex_oid) in &state.refs {
            let Some(oid) = Oid::from_hex(hex_oid) else {
                graph_err = Some(format!("ref {refname} has invalid hex oid {hex_oid}"));
                break 'refs;
            };
            let (obj_ty, obj_content) = match block_on_ready(odb.read(oid)) {
                Ok(Some(o)) => o,
                Ok(None) => {
                    graph_err = Some(format!(
                        "ref {refname} target object {hex_oid} missing in Odb"
                    ));
                    break 'refs;
                }
                Err(e) => {
                    graph_err = Some(format!("ref {refname} object {hex_oid} read error: {e}"));
                    break 'refs;
                }
            };
            if let Some((exp_ty, exp_data)) = client.known_objects.get(&oid) {
                if *exp_ty != obj_ty || *exp_data != *obj_content {
                    graph_err = Some(format!("object {hex_oid} content mismatch vs oracle"));
                    break 'refs;
                }
            }
            let (commit_oid, commit_content) = if obj_ty == ObjType::Tag {
                match block_on_ready(odb.peel_to_commit(oid)) {
                    Ok(peeled) => match block_on_ready(odb.read(peeled)) {
                        Ok(Some((ObjType::Commit, c))) => (peeled, c),
                        Ok(Some((other, _))) => {
                            graph_err = Some(format!(
                                "tag {refname} peeled to {other:?}, expected Commit"
                            ));
                            break 'refs;
                        }
                        Ok(None) => {
                            graph_err = Some(format!(
                                "tag {refname} target commit {peeled} missing in Odb"
                            ));
                            break 'refs;
                        }
                        Err(e) => {
                            graph_err = Some(format!("tag {refname} target read error: {e}"));
                            break 'refs;
                        }
                    },
                    Err(e) => {
                        graph_err = Some(format!("tag {refname} peel error: {e}"));
                        break 'refs;
                    }
                }
            } else if obj_ty == ObjType::Commit {
                (oid, obj_content)
            } else {
                graph_err = Some(format!(
                    "ref {refname} target {hex_oid} is {:?}, expected Commit or Tag",
                    obj_ty
                ));
                break 'refs;
            };
            let commit_hex = commit_oid.to_hex();
            let parsed = match parse_commit(&commit_content) {
                Ok(c) => c,
                Err(e) => {
                    graph_err = Some(format!("commit {commit_hex} parse error: {e}"));
                    break 'refs;
                }
            };
            if let Err(e) = verify_tree_recursive(&odb, parsed.tree, client, &commit_hex, "") {
                graph_err = Some(e);
                break 'refs;
            }
        }

        ledger.always(
            "refs_resolve_complete_graph",
            graph_err.is_none(),
            step,
            || graph_err.unwrap_or_default(),
        );
    }

    for (branch, model) in &client.branches {
        if client.maybe_deleted.contains(branch) {
            continue;
        }
        let present = state.refs.contains_key(branch);
        ledger.always("acked_branch_not_lost", present, step, || {
            format!(
                "acknowledged branch {branch} (tip {}) vanished from RepoState.refs",
                model.tip_oid
            )
        });
    }

    if state.refs.keys().any(|r| r.starts_with("refs/heads/")) {
        let head_valid = state.refs.contains_key(&state.head);
        ledger.always("head_valid_when_refs_nonempty", head_valid, step, || {
            format!(
                "HEAD {:?} does not exist in non-empty refs {:?}",
                state.head,
                state.refs.keys().collect::<Vec<_>>()
            )
        });
    }
}

fn verify_tree_recursive(
    odb: &Odb<'_>,
    tree_oid: Oid,
    client: &GitClientModel,
    commit_hex: &str,
    prefix: &str,
) -> Result<(), String> {
    let (tree_ty, tree_content) = match block_on_ready(odb.read(tree_oid)) {
        Ok(Some(o)) => o,
        Ok(None) => {
            return Err(format!(
                "tree {} ({prefix}) for commit {commit_hex} missing in Odb",
                tree_oid.to_hex()
            ));
        }
        Err(e) => {
            return Err(format!(
                "tree read error ({prefix}) for commit {commit_hex}: {e}"
            ));
        }
    };
    if tree_ty != ObjType::Tree {
        return Err(format!(
            "tree {} ({prefix}) for commit {commit_hex} has type {tree_ty:?}, expected Tree",
            tree_oid.to_hex()
        ));
    }
    let entries = parse_tree(&tree_content)
        .map_err(|e| format!("tree parse error ({prefix}) for commit {commit_hex}: {e}"))?;
    for te in entries {
        let full_path = if prefix.is_empty() {
            te.name.clone()
        } else {
            format!("{prefix}/{}", te.name)
        };
        if te.is_tree() {
            verify_tree_recursive(odb, te.oid, client, commit_hex, &full_path)?;
        } else {
            let (blob_ty, blob_content) = match block_on_ready(odb.read(te.oid)) {
                Ok(Some(o)) => o,
                Ok(None) => {
                    return Err(format!(
                        "blob {} ({full_path}) for commit {commit_hex} missing in Odb",
                        te.oid.to_hex()
                    ));
                }
                Err(e) => return Err(format!("blob read error for {full_path}: {e}")),
            };
            if let Some((exp_ty, exp_data)) = client.known_objects.get(&te.oid) {
                if *exp_ty != blob_ty || *exp_data != *blob_content {
                    return Err(format!(
                        "blob {} ({full_path}) content corrupted vs oracle",
                        te.oid.to_hex()
                    ));
                }
            }
        }
    }
    Ok(())
}

fn verify_fetch_pack(
    body: &[u8],
    want_oid: &str,
    has_have: bool,
    filtered: bool,
    shallow: bool,
    client: &GitClientModel,
) -> Result<(), String> {
    use git_server::object::hash_object;
    use git_server::pack::index::{resolve_pack, NoExternalBases};
    use git_server::pack::PackScanner;
    use git_server::pktline::{parse_all, Pkt};

    let pkts = parse_all(body).map_err(|e| format!("pkt-line parse error: {e:?}"))?;
    let mut in_packfile = false;
    let mut pack_bytes = Vec::new();
    for pkt in pkts {
        if let Pkt::Data(data) = pkt {
            if !in_packfile {
                if data == b"packfile\n" {
                    in_packfile = true;
                }
            } else if let Some((&band, payload)) = data.split_first() {
                if band == 1 {
                    pack_bytes.extend_from_slice(payload);
                } else if band == 3 {
                    return Ok(());
                }
            }
        }
    }
    if !in_packfile || pack_bytes.is_empty() {
        return Err(format!(
            "missing packfile section (body_len={})",
            body.len()
        ));
    }
    let mut scanner = PackScanner::new();
    scanner
        .feed(&pack_bytes)
        .map_err(|e| format!("PackScanner::feed error: {e}"))?;
    let scanned = scanner
        .finish()
        .map_err(|e| format!("PackScanner::finish error: {e}"))?;

    // For full (unfiltered, non-shallow, no-have) fetches, verify the returned
    // pack is completely self-contained and includes the wanted commit + all
    // of its blobs!
    if !filtered && !shallow && !has_have {
        let mem = MemStore::default();
        let resolved = block_on_ready(resolve_pack(
            &mem,
            "fetch.pack",
            &scanned,
            &NoExternalBases,
            Some(&pack_bytes),
        ))
        .map_err(|e| format!("full fetch pack failed to self-resolve: {e}"))?;

        let present: BTreeSet<Oid> = resolved.iter().map(|r| r.oid).collect();
        let want = Oid::from_hex(want_oid).ok_or("invalid want_oid")?;
        if !present.contains(&want) {
            return Err(format!(
                "full fetch pack missing wanted commit {want_oid} (got {} objects)",
                present.len()
            ));
        }
        if let Some(files) = client.commit_files.get(want_oid) {
            for (path, content) in files {
                let blob_oid = hash_object(ObjType::Blob, content);
                if !present.contains(&blob_oid) {
                    return Err(format!(
                        "full fetch pack for {want_oid} missing blob {} ({path})",
                        blob_oid.to_hex()
                    ));
                }
            }
        }
    }

    Ok(())
}

fn verify_blame_json(body: &[u8], path: &str, client: &GitClientModel) -> Result<(), String> {
    let val: serde_json::Value =
        serde_json::from_slice(body).map_err(|e| format!("invalid JSON: {e}"))?;
    let commit = val["commit"]
        .as_str()
        .ok_or("missing `commit` field in blame response")?;
    let lines = val["lines"]
        .as_array()
        .ok_or("missing `lines` array in blame response")?;

    for (idx, entry) in lines.iter().enumerate() {
        let line_no = entry["line"]
            .as_u64()
            .ok_or("blame line missing numeric `line`")?;
        if line_no as usize != idx + 1 {
            return Err(format!(
                "non-contiguous blame line number: expected {}, got {line_no}",
                idx + 1
            ));
        }
        let blamed_hex = entry["commit"]
            .as_str()
            .ok_or("blame line missing `commit`")?;
        if Oid::from_hex(blamed_hex).is_none() {
            return Err(format!("invalid blamed commit oid {blamed_hex}"));
        }
    }

    if let Some(files) = client.commit_files.get(commit) {
        if let Some(content) = files.get(path) {
            let text = String::from_utf8_lossy(content);
            let expected_lines = text.lines().count();
            if lines.len() != expected_lines {
                return Err(format!(
                    "blame for {commit}/{path} returned {} lines, expected {expected_lines}",
                    lines.len()
                ));
            }
        }
    }
    Ok(())
}

fn meta_label(meta: &OpMeta) -> String {
    match meta {
        OpMeta::Push {
            refname,
            used_thin_delta: true,
            ..
        } => format!("thin-push({refname})"),
        OpMeta::Push {
            refname,
            used_ofs_delta: true,
            ..
        } => format!("ofs-push({refname})"),
        OpMeta::Push { refname, .. } => format!("push({refname})"),
        OpMeta::MultiPush { .. } => "multi-push".to_string(),
        OpMeta::TagPush { refname, .. } => format!("tag-push({refname})"),
        OpMeta::BadPush { kind } => format!("bad-push({kind})"),
        OpMeta::DeleteRef { refname, .. } => format!("del({refname})"),
        OpMeta::Fetch { want_oid, .. } => format!("fetch({:.8})", want_oid),
        OpMeta::InfoRefs { service } => format!("info-refs({service})"),
        OpMeta::LsRefs { .. } => "ls-refs".to_string(),
        OpMeta::BlobRead { refname, path } => format!("blob({refname}/{path})"),
        OpMeta::BlameRead { refname, path } => format!("blame({refname}/{path})"),
        OpMeta::TreeRead {
            refname,
            subdir: Some(s),
        } => format!("tree({refname}/{s})"),
        OpMeta::TreeRead {
            refname,
            subdir: None,
        } => format!("tree({refname})"),
        OpMeta::RefsApi => "refs-api".to_string(),
        OpMeta::HttpRepack => "http-repack".to_string(),
        OpMeta::ErrorProbe { kind } => format!("probe({kind})"),
        OpMeta::Status => "status".to_string(),
        OpMeta::Repack { nonce } => format!("repack({nonce})"),
    }
}

fn host_req_tag(req: &HostReq) -> &'static str {
    match req {
        HostReq::R2Put { .. } => "R2Put",
        HostReq::R2Get { .. } => "R2Get",
        HostReq::R2GetRange { .. } => "R2GetRange",
        HostReq::R2Size { .. } => "R2Size",
        HostReq::R2Delete { .. } => "R2Delete",
        HostReq::R2UploadStart { .. } => "R2UploadStart",
        HostReq::R2UploadWrite { .. } => "R2UploadWrite",
        HostReq::R2UploadComplete { .. } => "R2UploadComplete",
        HostReq::R2UploadAbort { .. } => "R2UploadAbort",
        HostReq::DoLoad { .. } => "DoLoad",
        HostReq::DoApplyPush { .. } => "DoApplyPush",
        HostReq::DoApplyRepack { .. } => "DoApplyRepack",
        HostReq::DoRepackLease { .. } => "DoRepackLease",
        HostReq::DoRepackUnlease { .. } => "DoRepackUnlease",
    }
}

fn host_resp_tag(resp: &HostResp) -> String {
    match resp {
        HostResp::OkUnit => "Ok".to_string(),
        HostResp::BytesOpt(Some(b)) => format!("Bytes({}B)", b.len()),
        HostResp::BytesOpt(None) => "None".to_string(),
        HostResp::U64(n) => format!("U64({n})"),
        HostResp::U64Opt(o) => format!("U64Opt({o:?})"),
        HostResp::UploadId(id) => format!("UploadId({id})"),
        HostResp::Bool(b) => format!("Bool({b})"),
        HostResp::Json(j) => format!("Json({}B)", j.len()),
        HostResp::StorageErr(e) => {
            if e.contains("10001") {
                "Err(R2-10001)".to_string()
            } else {
                "Err(R2-perm)".to_string()
            }
        }
        HostResp::StateConflict => "Err(Conflict)".to_string(),
        HostResp::StateBackendErr(_) => "Err(DO)".to_string(),
    }
}
