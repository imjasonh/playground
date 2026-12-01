//! `git-server` target adapter for `uatu`.
//!
//! Encapsulates all `git-server`-specific concerns—simulated Cloudflare R2 and
//! Durable Objects, Git pack/push/fetch/repack workload generation, and
//! Git/storage invariants—behind the generic [`crate::target::Target`] trait.

use crate::oracle::{self, FetchOutcome, FetchRequest, Snapshot};
use crate::protocol::{GuestResult, HostReq, HostResp};
use crate::services::{FaultConfig, SimBackend};
use crate::workload::{GitClientModel, OpMeta, PushStatus, REPO_NAME};
use git_server::object::{parse_commit, parse_tree, ObjType, Oid};
use git_server::odb::{index_key, pack_key, Odb};
use git_server::refs::RepoState;
use git_server::storage::{MemStore, Store};
use std::collections::{BTreeMap, BTreeSet};
use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll, RawWaker, RawWakerVTable, Waker};
use uatu::choices::Choices;
use uatu::properties::PropertyLedger;
use uatu::sim::DEFAULT_OP_DEADLINE_MS;
use uatu::target::{OpCtx, ReqHandled, Target};

/// The `eventually` property that a push succeeds once faults stop.
pub const PUSH_ACCEPTED_AFTER_QUIET: &str = "push_accepted_after_quiet";

/// How long after faults stop a push must be accepted: twice the default
/// operation deadline, so an operation already in flight can finish and one
/// retried push can run after it.
const PUSH_RECOVERY_MS: i64 = 2 * DEFAULT_OP_DEADLINE_MS;

/// Per-worker metadata tracked alongside each `git-server` Worker VM.
#[derive(Debug, Clone)]
pub struct WorkerOpMeta {
    pub op: OpMeta,
    pub had_r2_transient: bool,
    /// Some storage or state-backend call failed during the operation.
    pub saw_backend_fault: bool,
    /// The refs of each repository state the operation loaded, in order.
    pub loaded: Vec<Snapshot>,
    /// Pack, index, and file-log keys the operation wrote or started a
    /// multipart upload for.
    pub written: BTreeSet<String>,
    /// Multipart uploads the operation started, mapped to whether its last
    /// complete or abort call failed.
    pub uploads: BTreeMap<u64, bool>,
    /// The state store reported that the operation's push landed a ref.
    pub push_landed: bool,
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
                saw_backend_fault: false,
                loaded: Vec::new(),
                written: BTreeSet::new(),
                uploads: BTreeMap::new(),
                push_landed: false,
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

        match (&req, &resp) {
            (HostReq::R2Put { key, .. }, _) => {
                if is_staged_key(key) {
                    meta.written.insert(key.clone());
                }
            }
            (HostReq::R2UploadStart { key }, HostResp::UploadId(id)) => {
                if is_staged_key(key) {
                    meta.written.insert(key.clone());
                }
                meta.uploads.insert(*id, false);
            }
            (HostReq::R2UploadComplete { upload_id } | HostReq::R2UploadAbort { upload_id }, _) => {
                if let Some(close_failed) = meta.uploads.get_mut(upload_id) {
                    *close_failed = matches!(resp, HostResp::StorageErr(_));
                }
            }
            (HostReq::DoApplyPush { .. }, HostResp::Json(json)) => {
                meta.push_landed = serde_json::from_str::<serde_json::Value>(json)
                    .is_ok_and(|v| v["applied"] == serde_json::Value::Bool(true));
            }
            _ => {}
        }

        match (&req, &resp) {
            (HostReq::DoLoad { .. }, HostResp::Json(json)) => {
                if let Ok((state, _, _)) = serde_json::from_str::<(RepoState, u64, i64)>(json) {
                    meta.loaded.push(Snapshot {
                        head: state.head,
                        refs: state.refs,
                        empty: state.packs.is_empty(),
                    });
                }
            }
            (_, HostResp::StorageErr(msg)) => {
                meta.saw_backend_fault = true;
                if msg.contains("10001") {
                    meta.had_r2_transient = true;
                }
            }
            (_, HostResp::StateBackendErr(_)) => meta.saw_backend_fault = true,
            _ => {}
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
        self.check_staged_cleanup(meta, step, ledger);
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
                    have_oid,
                    filter_spec,
                    shallow,
                    used_gzip,
                },
                GuestResult::Http { status, body, .. },
            ) => {
                if status == 200 {
                    let req = FetchRequest {
                        want: want_oid,
                        have: have_oid.as_deref(),
                        filter: *filter_spec,
                        shallow: *shallow,
                    };
                    let check =
                        oracle::check_fetch(&body, &req, meta.saw_backend_fault, &self.client);
                    ledger.always("fetch_200_complete_pack", check.is_ok(), step, || {
                        format!(
                            "HTTP 200 fetch for {want_oid} (have={have_oid:?}, filter={filter_spec:?}, shallow={shallow}): {}",
                            check.as_ref().err().map_or("", String::as_str)
                        )
                    });
                    match check {
                        Ok(FetchOutcome::Pack) => {
                            ledger.sometimes("fetch_succeeded", true);
                            if have_oid.is_some() {
                                ledger.sometimes("fetch_incremental_have_succeeded", true);
                            }
                            if filter_spec.is_some() {
                                ledger.sometimes("fetch_filtered_succeeded", true);
                            }
                            if *shallow {
                                ledger.sometimes("fetch_shallow_succeeded", true);
                            }
                            if *used_gzip {
                                ledger.sometimes("gzip_request_succeeded", true);
                            }
                        }
                        Ok(FetchOutcome::ErrorAfterFault) => {
                            ledger.sometimes("fetch_error_band_after_fault", true);
                        }
                        Err(_) => {}
                    }
                }
                format!(
                    "done fetch({:.8}) -> HTTP {status} ({}B)",
                    want_oid,
                    body.len()
                )
            }
            (
                OpMeta::InfoRefs { service },
                GuestResult::Http {
                    status,
                    headers,
                    body,
                },
            ) => {
                if status == 200 {
                    let valid = git_server::pktline::parse_all(&body).is_ok();
                    ledger.always("info_refs_200_valid_pktline", valid, step, || {
                        format!("GET info/refs?service={service} returned invalid pkt-line")
                    });
                    if valid {
                        ledger.sometimes("info_refs_succeeded", true);
                        if *service == "git-receive-pack" {
                            check_advertisement(&self.backend, &body, &headers, step, ledger);
                        }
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
                let r = oracle::resolve(&meta.loaded, refname, &self.client);
                let check = oracle::check_blob(status, &body, path, &r, &self.client);
                ledger.always("blob_read_matches_ref", check.is_ok(), step, || {
                    format!(
                        "GET blob {refname}/{path} -> HTTP {status}: {}",
                        check.as_ref().unwrap_err()
                    )
                });
                if status == 200 && check.is_ok() {
                    ledger.sometimes("blob_read_succeeded", true);
                }
                format!("done blob({refname}/{path}) -> HTTP {status}")
            }
            (OpMeta::BlameRead { refname, path }, GuestResult::Http { status, body, .. }) => {
                let r = oracle::resolve(&meta.loaded, refname, &self.client);
                let check = oracle::check_blame(status, &body, path, &r, &self.client);
                ledger.always("blame_matches_history", check.is_ok(), step, || {
                    format!(
                        "GET blame {refname}/{path} -> HTTP {status}: {}",
                        check.as_ref().unwrap_err()
                    )
                });
                if status == 200 && check.is_ok() {
                    ledger.sometimes("blame_read_succeeded", true);
                }
                format!("done blame({refname}/{path}) -> HTTP {status}")
            }
            (OpMeta::TreeRead { refname, subdir }, GuestResult::Http { status, body, .. }) => {
                let r = oracle::resolve(&meta.loaded, refname, &self.client);
                let dir = subdir.as_deref().unwrap_or("");
                let check = oracle::check_tree(status, &body, dir, &r, &self.client);
                ledger.always("tree_matches_commit", check.is_ok(), step, || {
                    format!(
                        "GET tree {refname}/{dir} -> HTTP {status}: {}",
                        check.as_ref().unwrap_err()
                    )
                });
                if status == 200 && check.is_ok() {
                    ledger.sometimes("tree_read_succeeded", true);
                    if subdir.is_some() {
                        ledger.sometimes("tree_subdir_read_succeeded", true);
                    }
                }
                format!("done tree({refname}/{dir}) -> HTTP {status}")
            }
            (OpMeta::RefsApi, GuestResult::Http { status, body, .. }) => {
                let check = oracle::check_refs(status, &body, &meta.loaded, &self.client);
                ledger.always("refs_api_matches_state", check.is_ok(), step, || {
                    format!("GET /api/refs: {}", check.as_ref().unwrap_err())
                });
                if status == 200 && check.is_ok() {
                    ledger.sometimes("refs_api_succeeded", true);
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

    fn on_quiet(&mut self, step: u64, ledger: &mut PropertyLedger) {
        self.faults = FaultConfig::none();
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

impl GitServerTarget {
    /// Checks that a finished operation left no open multipart upload, and
    /// that a push that landed no ref left none of the objects it wrote.
    fn check_staged_cleanup(&self, meta: &WorkerOpMeta, step: u64, ledger: &mut PropertyLedger) {
        let open: Vec<u64> = meta
            .uploads
            .iter()
            .filter(|(id, close_failed)| {
                !**close_failed && self.backend.r2.uploads.contains_key(id)
            })
            .map(|(id, _)| *id)
            .collect();
        ledger.always("multipart_upload_closed", open.is_empty(), step, || {
            format!(
                "{} finished with multipart upload(s) {open:?} neither completed nor aborted",
                meta_label(&meta.op)
            )
        });

        if matches!(meta.op, OpMeta::Repack { .. } | OpMeta::HttpRepack)
            || meta.push_landed
            || meta.saw_backend_fault
        {
            return;
        }
        let left: Vec<&String> = meta
            .written
            .iter()
            .filter(|k| self.backend.r2.objects.contains_key(*k))
            .collect();
        ledger.always(
            "unlanded_push_leaves_no_objects",
            left.is_empty(),
            step,
            || {
                format!(
                    "{} landed no ref but left {left:?} in storage",
                    meta_label(&meta.op)
                )
            },
        );
        if left.is_empty() && !meta.written.is_empty() {
            ledger.sometimes("unlanded_push_cleaned_up", true);
        }
    }
}

/// Whether `key` names a pack, a pack index, or a file-log segment or shard,
/// the objects a push stages before the state store decides whether it lands.
fn is_staged_key(key: &str) -> bool {
    key.contains("/pack/") || key.contains("/filelog/")
}

// ---------------------------------------------------------------------------
// Deep git-server storage, graph, pack, and blame invariants
// ---------------------------------------------------------------------------

pub(crate) fn block_on_ready<F: Future>(fut: F) -> F::Output {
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

fn check_advertisement(
    backend: &SimBackend,
    body: &[u8],
    headers: &[(String, String)],
    step: u64,
    ledger: &mut PropertyLedger,
) {
    let Some(refs) = advertised_refs(body) else {
        ledger.always("advert_parses_refs", false, step, || {
            "receive-pack advertisement did not parse".to_string()
        });
        return;
    };
    let Some(entry) = backend.durable.repos.get(REPO_NAME) else {
        return;
    };
    let committed = refs.is_empty() || entry.ref_versions.contains(&refs);
    ledger.always("advert_refs_were_committed", committed, step, || {
        format!("advertised refs {refs:?} were never a committed version")
    });
    if headers.iter().any(|(k, _)| k == "x-uatu-advert-hit") {
        ledger.sometimes("advert_served_from_cache", true);
        ledger.sometimes("advert_from_cache_was_behind", refs != entry.state.refs);
    }
}

/// The refs in a receive-pack advertisement, keyed by name. `None` when the
/// body is not a well-formed advertisement.
fn advertised_refs(body: &[u8]) -> Option<BTreeMap<String, String>> {
    let pkts = git_server::pktline::parse_all(body).ok()?;
    let mut refs = BTreeMap::new();
    for pkt in pkts {
        let git_server::pktline::Pkt::Data(bytes) = pkt else {
            continue;
        };
        let line = bytes.split(|b| *b == 0).next()?;
        let line = std::str::from_utf8(line).ok()?.trim_end_matches('\n');
        if line.starts_with("# service=") {
            continue;
        }
        let (oid, name) = line.split_once(' ')?;
        if name == "capabilities^{}" {
            continue;
        }
        refs.insert(name.to_string(), oid.to_string());
    }
    Some(refs)
}
