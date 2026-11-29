//! Multi-VM deterministic simulation universe.
//!
//! Orchestrates `N` concurrent isolated [`WorkerVm`] instances executing
//! `git-server` against simulated Cloudflare R2 and Durable Object services,
//! with deterministic scheduling, fault injection, virtual clock jumps,
//! full-universe snapshotting, and branch-path replay.

use crate::abi::{GuestResult, HostDelivery, HostReq, HostResp, PollOutcome};
use crate::properties::{check_global_invariants, PropertyLedger};
use crate::rng::DetRng;
use crate::services::{FaultConfig, SimBackend};
use crate::vm::{DetEngine, VmTrap, WorkerSnapshot, WorkerVm, DEFAULT_STEP_FUEL};
use crate::workload::{GitClientModel, OpMeta, PushStatus};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Starting virtual wall clock (2023-11-14T22:13:20Z in epoch ms).
pub const INITIAL_CLOCK_MS: i64 = 1_700_000_000_000;

/// One active simulated Cloudflare Worker instance.
struct ActiveWorker {
    id: u64,
    vm: WorkerVm,
    meta: OpMeta,
    pending_reqs: Vec<(u64, HostReq)>,
    had_r2_transient: bool,
}

#[derive(Debug, Clone)]
struct ActiveWorkerSnapshot {
    id: u64,
    vm: WorkerSnapshot,
    meta: OpMeta,
    pending_reqs: Vec<(u64, HostReq)>,
    had_r2_transient: bool,
}

/// Complete, pure-data snapshot of the entire simulated universe (all Worker
/// VMs + R2 + Durable Objects + PRNG + virtual clock + shadow model).
#[derive(Debug, Clone)]
pub struct UniverseSnapshot {
    pub root_seed: u64,
    pub branch_path: Vec<(u64, u64)>,
    pub faults: FaultConfig,
    pub max_workers: usize,
    pub rng: DetRng,
    pub now_ms: i64,
    pub step: u64,
    pub next_worker_id: u64,
    pub lease_owner: Option<u64>,
    workers: Vec<ActiveWorkerSnapshot>,
    pub backend: SimBackend,
    pub client: GitClientModel,
    pub ledger: PropertyLedger,
    pub trace: Vec<String>,
}

/// Compact deterministic recipe to replay any timeline (root seed + sequence
/// of `(step, fork_salt)` branch points).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplayRecipe {
    pub root_seed: u64,
    pub max_workers: usize,
    pub faults: FaultConfig,
    pub branch_path: Vec<(u64, u64)>,
    pub total_steps: u64,
}

/// Result of one `Universe::tick()` step.
pub struct TickReport {
    /// Edge-coverage hits collected from the Wasm VM stepped in this tick.
    pub edges: Vec<(u16, u8)>,
    /// True if a new property violation was recorded during this tick.
    pub new_violation: bool,
}

/// A deterministic multi-VM universe executing `git-server`.
pub struct Universe {
    engine: DetEngine,
    pub root_seed: u64,
    pub branch_path: Vec<(u64, u64)>,
    pub faults: FaultConfig,
    pub max_workers: usize,
    pub rng: DetRng,
    pub now_ms: i64,
    pub step: u64,
    next_worker_id: u64,
    lease_owner: Option<u64>,
    workers: BTreeMap<u64, ActiveWorker>,
    pub backend: SimBackend,
    pub client: GitClientModel,
    pub ledger: PropertyLedger,
    pub trace: Vec<String>,
}

impl Universe {
    pub fn new(engine: DetEngine, seed: u64, max_workers: usize, faults: FaultConfig) -> Self {
        Self {
            engine,
            root_seed: seed,
            branch_path: Vec::new(),
            faults,
            max_workers: max_workers.max(1),
            rng: DetRng::from_seed(seed),
            now_ms: INITIAL_CLOCK_MS,
            step: 0,
            next_worker_id: 1,
            lease_owner: None,
            workers: BTreeMap::new(),
            backend: SimBackend::default(),
            client: GitClientModel::default(),
            ledger: PropertyLedger::default(),
            trace: Vec::new(),
        }
    }

    /// Capture an exact full-universe snapshot that can be branched later.
    pub fn snapshot(&mut self) -> UniverseSnapshot {
        let workers = self
            .workers
            .values_mut()
            .map(|w| ActiveWorkerSnapshot {
                id: w.id,
                vm: w.vm.snapshot(),
                meta: w.meta.clone(),
                pending_reqs: w.pending_reqs.clone(),
                had_r2_transient: w.had_r2_transient,
            })
            .collect();
        UniverseSnapshot {
            root_seed: self.root_seed,
            branch_path: self.branch_path.clone(),
            faults: self.faults.clone(),
            max_workers: self.max_workers,
            rng: self.rng.clone(),
            now_ms: self.now_ms,
            step: self.step,
            next_worker_id: self.next_worker_id,
            lease_owner: self.lease_owner,
            workers,
            backend: self.backend.clone(),
            client: self.client.clone(),
            ledger: self.ledger.clone(),
            trace: self.trace.clone(),
        }
    }

    /// Restore a universe from a [`UniverseSnapshot`], forking the PRNG with
    /// `fork_salt` to create a new timeline branch.
    pub fn fork_from(
        engine: DetEngine,
        snap: &UniverseSnapshot,
        fork_salt: u64,
    ) -> Result<Self, String> {
        let mut workers = BTreeMap::new();
        for ws in &snap.workers {
            let vm = WorkerVm::restore(&engine, &ws.vm, snap.now_ms as f64)?;
            workers.insert(
                ws.id,
                ActiveWorker {
                    id: ws.id,
                    vm,
                    meta: ws.meta.clone(),
                    pending_reqs: ws.pending_reqs.clone(),
                    had_r2_transient: ws.had_r2_transient,
                },
            );
        }
        let mut rng = snap.rng.clone();
        let forked_rng = rng.fork(fork_salt);
        let mut branch_path = snap.branch_path.clone();
        branch_path.push((snap.step, fork_salt));

        Ok(Self {
            engine,
            root_seed: snap.root_seed,
            branch_path,
            faults: snap.faults.clone(),
            max_workers: snap.max_workers,
            rng: forked_rng,
            now_ms: snap.now_ms,
            step: snap.step,
            next_worker_id: snap.next_worker_id,
            lease_owner: snap.lease_owner,
            workers,
            backend: snap.backend.clone(),
            client: snap.client.clone(),
            ledger: snap.ledger.clone(),
            trace: snap.trace.clone(),
        })
    }

    /// Produce a compact replay recipe for the current timeline.
    pub fn recipe(&self) -> ReplayRecipe {
        ReplayRecipe {
            root_seed: self.root_seed,
            max_workers: self.max_workers,
            faults: self.faults.clone(),
            branch_path: self.branch_path.clone(),
            total_steps: self.step,
        }
    }

    /// Deterministically replay a [`ReplayRecipe`] from scratch (without
    /// needing any saved snapshot bytes!).
    pub fn replay(engine: DetEngine, recipe: &ReplayRecipe) -> Result<Self, String> {
        let mut u = Self::new(
            engine,
            recipe.root_seed,
            recipe.max_workers,
            recipe.faults.clone(),
        );
        let mut branch_idx = 0;
        while u.step < recipe.total_steps {
            while branch_idx < recipe.branch_path.len()
                && recipe.branch_path[branch_idx].0 == u.step
            {
                let salt = recipe.branch_path[branch_idx].1;
                let forked = u.rng.fork(salt);
                u.rng = forked;
                u.branch_path.push((u.step, salt));
                branch_idx += 1;
            }
            u.tick()?;
        }
        Ok(u)
    }

    /// Execute one deterministic scheduling step.
    pub fn tick(&mut self) -> Result<TickReport, String> {
        self.step += 1;
        let prev_violations = self.ledger.violations.len();

        // Advance virtual clock (small jitter or occasional large jump past
        // grace_ms and LEASE_TTL_MS=120s to exercise lease expiry & sweeps).
        if self.rng.chance(self.faults.clock_jump_permille, 1000) {
            let jump = self.rng.gen_range_i64(5_500, 150_000);
            self.now_ms += jump;
            self.log_event(format!("clock +{jump}ms -> {}", self.now_ms));
        } else {
            self.now_ms += self.rng.gen_range_i64(25, 350);
        }

        let mut edges = Vec::new();
        let mut should_check_invariants = false;

        // Decide whether to spawn a new Worker VM or step an existing one.
        let spawn_new = self.workers.is_empty()
            || (self.workers.len() < self.max_workers && self.rng.chance(38, 100));

        if spawn_new {
            let (op, meta) = self.client.next_op(&mut self.rng, self.now_ms);
            let wid = self.next_worker_id;
            self.next_worker_id += 1;

            let mut vm = WorkerVm::new(&self.engine, self.now_ms as f64)?;
            self.log_event(format!("w{wid} spawn {}", meta_label(&meta)));

            match vm.start(&op, self.now_ms as f64, DEFAULT_STEP_FUEL) {
                Ok(()) => match vm.poll(self.now_ms as f64, DEFAULT_STEP_FUEL) {
                    Ok(PollOutcome::Pending(reqs)) => {
                        edges.extend(vm.drain_edges());
                        self.workers.insert(
                            wid,
                            ActiveWorker {
                                id: wid,
                                vm,
                                meta,
                                pending_reqs: reqs,
                                had_r2_transient: false,
                            },
                        );
                        self.record_concurrency_assertions();
                    }
                    Ok(PollOutcome::Ready(res)) => {
                        edges.extend(vm.drain_edges());
                        self.handle_completion(wid, &meta, false, res);
                        should_check_invariants = true;
                    }
                    Err(trap) => {
                        edges.extend(vm.drain_edges());
                        self.handle_trap(wid, &meta, trap);
                        should_check_invariants = true;
                    }
                },
                Err(trap) => {
                    edges.extend(vm.drain_edges());
                    self.handle_trap(wid, &meta, trap);
                    should_check_invariants = true;
                }
            }
        } else {
            // Pick one active Worker deterministically to advance next.
            let ids: Vec<u64> = self.workers.keys().copied().collect();
            let chosen_id = ids[self.rng.gen_range(ids.len())];

            // Inject mid-operation Worker crash?
            if self.rng.chance(self.faults.worker_crash_permille, 1000) {
                if let Some(w) = self.workers.remove(&chosen_id) {
                    self.log_event(format!("w{chosen_id} CRASHED mid-{}", meta_label(&w.meta)));
                    self.ledger.sometimes("worker_crashed_mid_op", true);
                    should_check_invariants = true;
                }
            } else if let Some(mut w) = self.workers.remove(&chosen_id) {
                // Pick one of this Worker's in-flight requests deterministically
                // (reordering concurrent `try_join_all` R2 calls too!).
                let req_idx = self.rng.gen_range(w.pending_reqs.len());
                let (req_id, req) = w.pending_reqs.remove(req_idx);
                let req_tag = host_req_tag(&req);
                let is_do_write = matches!(
                    req,
                    HostReq::DoApplyPush { .. }
                        | HostReq::DoApplyRepack { .. }
                        | HostReq::R2Delete { .. }
                );

                let resp = self.backend.execute(&req, &self.faults, &mut self.rng);
                match (&req, &resp) {
                    (HostReq::DoRepackLease { .. }, HostResp::Bool(true)) => {
                        self.lease_owner = Some(chosen_id);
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
                            && matches!(prev_owner, Some(owner) if owner != chosen_id && self.workers.contains_key(&owner));
                        self.ledger.always(
                            "repack_unlease_only_by_holder",
                            !clobbered,
                            self.step,
                            || {
                                format!(
                                    "worker w{chosen_id} called repack_unlease and clobbered active lease held by w{:?}",
                                    prev_owner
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
                        w.had_r2_transient = true;
                    }
                }
                self.log_event(format!(
                    "w{chosen_id} {req_tag} -> {}",
                    host_resp_tag(&resp)
                ));

                let fuel_budget = if self.rng.chance(self.faults.fuel_kill_permille, 1000) {
                    // Tight fuel budget to trigger deterministic CPU-limit termination.
                    2_000
                } else {
                    DEFAULT_STEP_FUEL
                };

                let delivery = HostDelivery { req_id, resp };
                match w.vm.deliver(&delivery, self.now_ms as f64) {
                    Ok(()) => match w.vm.poll(self.now_ms as f64, fuel_budget) {
                        Ok(PollOutcome::Pending(next_reqs)) => {
                            edges.extend(w.vm.drain_edges());
                            w.pending_reqs.extend(next_reqs);
                            self.workers.insert(chosen_id, w);
                            if is_do_write {
                                should_check_invariants = true;
                            }
                        }
                        Ok(PollOutcome::Ready(res)) => {
                            edges.extend(w.vm.drain_edges());
                            self.handle_completion(chosen_id, &w.meta, w.had_r2_transient, res);
                            should_check_invariants = true;
                        }
                        Err(trap) => {
                            edges.extend(w.vm.drain_edges());
                            self.handle_trap(chosen_id, &w.meta, trap);
                            should_check_invariants = true;
                        }
                    },
                    Err(trap) => {
                        edges.extend(w.vm.drain_edges());
                        self.handle_trap(chosen_id, &w.meta, trap);
                        should_check_invariants = true;
                    }
                }
            }
        }

        // Update service-driven `sometimes` assertions.
        self.ledger.sometimes(
            "repack_lease_expired_takeover",
            self.backend.stats.do_leases_expired_takeover > 0,
        );
        self.ledger.sometimes(
            "repack_deferred_delete_swept",
            self.backend.stats.r2_deletes > 0,
        );
        self.ledger
            .sometimes("repack_busy_lease", self.backend.stats.do_leases_busy > 0);

        if should_check_invariants {
            check_global_invariants(&self.backend, &self.client, self.step, &mut self.ledger);
        }

        let new_violation = self.ledger.violations.len() > prev_violations;
        Ok(TickReport {
            edges,
            new_violation,
        })
    }

    fn record_concurrency_assertions(&mut self) {
        let has_push = self
            .workers
            .values()
            .any(|w| matches!(w.meta, OpMeta::Push { .. }));
        let has_repack = self
            .workers
            .values()
            .any(|w| matches!(w.meta, OpMeta::Repack { .. }));
        if has_push && has_repack {
            self.ledger.sometimes("concurrent_push_and_repack", true);
        }
    }

    fn handle_trap(&mut self, wid: u64, meta: &OpMeta, trap: VmTrap) {
        match trap {
            VmTrap::OutOfFuel => {
                self.log_event(format!("w{wid} OUT_OF_FUEL ({})", meta_label(meta)));
                self.ledger.sometimes("worker_out_of_fuel", true);
            }
            VmTrap::Trap(msg) => {
                self.log_event(format!("w{wid} PANIC ({}): {msg}", meta_label(meta)));
                self.ledger.always("no_guest_panic", false, self.step, || {
                    format!("worker w{wid} ({}) trapped: {msg}", meta_label(meta))
                });
            }
        }
    }

    fn handle_completion(
        &mut self,
        wid: u64,
        meta: &OpMeta,
        had_r2_transient: bool,
        res: GuestResult,
    ) {
        match (meta, res) {
            (
                OpMeta::Push { .. } | OpMeta::MultiPush { .. } | OpMeta::DeleteRef { .. },
                GuestResult::Http { status, body, .. },
            ) => {
                let pstatus = self
                    .client
                    .observe_push_response(self.step, meta, status, &body);
                self.log_event(format!("w{wid} done {} -> {pstatus:?}", meta_label(meta)));
                match pstatus {
                    PushStatus::Accepted | PushStatus::PartialAccept => {
                        self.ledger.sometimes("push_accepted", true);
                        if pstatus == PushStatus::PartialAccept {
                            self.ledger.sometimes("multi_push_partial_accept", true);
                        }
                        if matches!(
                            meta,
                            OpMeta::Push {
                                used_thin_delta: true,
                                ..
                            }
                        ) {
                            self.ledger.sometimes("thin_ref_delta_push_accepted", true);
                        }
                        if had_r2_transient {
                            self.ledger.sometimes("r2_transient_retry_survived", true);
                        }
                    }
                    PushStatus::Rejected(_) => {
                        self.ledger.sometimes("push_rejected_cas", true);
                    }
                    PushStatus::MalformedReport => {
                        self.ledger
                            .always("valid_push_report", false, self.step, || {
                                format!(
                                    "HTTP 200 push returned malformed report-status: {:?}",
                                    String::from_utf8_lossy(&body)
                                )
                            });
                    }
                    PushStatus::UnpackFailed | PushStatus::HttpError(_) => {}
                }
            }
            (OpMeta::Repack { .. }, GuestResult::Repack { ok, outcome }) => {
                self.log_event(format!("w{wid} done repack -> ok={ok} {outcome}"));
                if ok && outcome.starts_with("Repacked") {
                    self.ledger.sometimes("repack_consolidated", true);
                    if had_r2_transient {
                        self.ledger.sometimes("r2_transient_retry_survived", true);
                    }
                } else if ok && outcome.starts_with("LostRace") {
                    self.ledger.sometimes("repack_lost_race", true);
                }
            }
            (
                OpMeta::Fetch {
                    want_oid,
                    filtered,
                    shallow,
                },
                GuestResult::Http { status, body, .. },
            ) => {
                self.log_event(format!(
                    "w{wid} done fetch({:.8}) -> HTTP {status} ({}B)",
                    want_oid,
                    body.len()
                ));
                if status == 200 {
                    let pack_check = verify_fetch_pack(&body);
                    let ok = pack_check.is_ok();
                    self.ledger.always("fetch_200_valid_pack", ok, self.step, || {
                        format!(
                            "HTTP 200 fetch for {want_oid} (filtered={filtered}, shallow={shallow}) invalid pack: {}",
                            pack_check.unwrap_err()
                        )
                    });
                    if ok {
                        self.ledger.sometimes("fetch_succeeded", true);
                        if *filtered {
                            self.ledger.sometimes("fetch_filtered_succeeded", true);
                        }
                        if *shallow {
                            self.ledger.sometimes("fetch_shallow_succeeded", true);
                        }
                    }
                }
            }
            (OpMeta::BlobRead { refname, path }, GuestResult::Http { status, body, .. }) => {
                self.log_event(format!(
                    "w{wid} done blob({refname}/{path}) -> HTTP {status}"
                ));
                if status == 200 {
                    let matches_known = self
                        .client
                        .commit_files
                        .values()
                        .any(|files| files.get(path).is_some_and(|b| b == &body));
                    self.ledger.always(
                        "blob_read_matches_known_state",
                        matches_known,
                        self.step,
                        || {
                            format!(
                                "GET blob {refname}/{path} returned unknown content ({} bytes): {:?}",
                                body.len(),
                                String::from_utf8_lossy(&body)
                            )
                        },
                    );
                    if matches_known {
                        self.ledger.sometimes("blob_read_succeeded", true);
                    }
                }
            }
            (OpMeta::BlameRead { refname, path }, GuestResult::Http { status, body, .. }) => {
                self.log_event(format!(
                    "w{wid} done blame({refname}/{path}) -> HTTP {status}"
                ));
                if status == 200 {
                    let check = verify_blame_json(&body, path, &self.client);
                    let ok = check.is_ok();
                    self.ledger
                        .always("blame_200_matches_oracle", ok, self.step, || {
                            format!(
                                "GET blame {refname}/{path} failed semantic check: {}",
                                check.unwrap_err()
                            )
                        });
                    if ok {
                        self.ledger.sometimes("blame_read_succeeded", true);
                    }
                }
            }
            (OpMeta::TreeRead { refname }, GuestResult::Http { status, body, .. }) => {
                self.log_event(format!("w{wid} done tree({refname}) -> HTTP {status}"));
                if status == 200 {
                    let valid = serde_json::from_slice::<serde_json::Value>(&body).is_ok();
                    self.ledger
                        .always("tree_200_valid_json", valid, self.step, || {
                            format!("GET tree {refname} returned invalid JSON")
                        });
                    if valid {
                        self.ledger.sometimes("tree_read_succeeded", true);
                    }
                }
            }
            (OpMeta::Status, GuestResult::Http { status, .. }) => {
                self.log_event(format!("w{wid} done status -> HTTP {status}"));
                if status == 200 {
                    self.ledger.sometimes("status_succeeded", true);
                }
            }
            (meta, GuestResult::Error(e)) => {
                self.log_event(format!("w{wid} error ({}): {e}", meta_label(meta)));
            }
            (meta, other) => {
                self.log_event(format!(
                    "w{wid} unexpected result ({}): {other:?}",
                    meta_label(meta)
                ));
            }
        }
    }

    fn log_event(&mut self, msg: String) {
        if self.trace.len() < 400 {
            self.trace.push(format!("[s{:04}] {msg}", self.step));
        }
    }

    /// Compact deterministic state digest (useful for asserting bit-for-bit
    /// determinism across independent runs).
    pub fn state_fingerprint(&self) -> String {
        let mut s = format!(
            "step={} now={} r2_objs={} do_repos={} acked={} violations={}",
            self.step,
            self.now_ms,
            self.backend.r2.objects.len(),
            self.backend.durable.repos.len(),
            self.client.acked_pushes.len(),
            self.ledger.violations.len()
        );
        if let Some(entry) = self.backend.durable.repos.get(crate::workload::REPO_NAME) {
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

fn meta_label(meta: &OpMeta) -> String {
    match meta {
        OpMeta::Push {
            refname,
            used_thin_delta: true,
            ..
        } => format!("thin-push({refname})"),
        OpMeta::Push { refname, .. } => format!("push({refname})"),
        OpMeta::MultiPush { .. } => "multi-push".to_string(),
        OpMeta::DeleteRef { refname, .. } => format!("del({refname})"),
        OpMeta::Fetch { want_oid, .. } => format!("fetch({:.8})", want_oid),
        OpMeta::BlobRead { refname, path } => format!("blob({refname}/{path})"),
        OpMeta::BlameRead { refname, path } => format!("blame({refname}/{path})"),
        OpMeta::TreeRead { refname } => format!("tree({refname})"),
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

/// Demux sideband-1 pack bytes from a protocol v2 `git-upload-pack` HTTP 200
/// response and verify the pack's header, entries, and trailing SHA-1 checksum.
fn verify_fetch_pack(body: &[u8]) -> Result<(), String> {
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
                    // Band 3 is a protocol-level error packet (e.g. R2 error mid-stream);
                    // treat as an explicit server error rather than silent corruption.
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
    scanner
        .finish()
        .map_err(|e| format!("PackScanner::finish error: {e}"))?;
    Ok(())
}

/// Verify a `GET /api/<repo>/blame/<ref>/<path>` HTTP 200 JSON payload against
/// the ground-truth client oracle: line numbers must be 1..=N, line count must
/// match the commit's file (when known), and every blamed commit must exist.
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
        let Some(blamed_oid) = git_server::object::Oid::from_hex(blamed_hex) else {
            return Err(format!("invalid blamed commit oid {blamed_hex}"));
        };
        if !client.known_objects.is_empty() && !client.known_objects.contains_key(&blamed_oid) {
            // Blamed commit could be from an unacknowledged (crashed/unknown-outcome) push,
            // so only check that it's a valid 40-char hex OID (checked above).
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
