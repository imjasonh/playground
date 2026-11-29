//! Generic multi-VM deterministic simulation universe.
//!
//! Orchestrates `N` concurrent isolated [`WorkerVm`] instances executing any
//! Wasm [`Target`], with deterministic scheduling, hostcall reordering,
//! mid-operation Worker crashes, fuel/CPU kills, virtual clock jumps,
//! full-universe snapshotting, and branch-path replay.

use crate::abi::{RawDelivery, RawPollOutcome};
use crate::properties::PropertyLedger;
use crate::rng::DetRng;
use crate::target::{Target, VmFaultConfig};
use crate::vm::{DetEngine, VmTrap, WorkerSnapshot, WorkerVm, DEFAULT_STEP_FUEL};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Starting virtual wall clock (2023-11-14T22:13:20Z in epoch ms).
pub const INITIAL_CLOCK_MS: i64 = 1_700_000_000_000;

struct ActiveWorker<M> {
    id: u64,
    vm: WorkerVm,
    meta: M,
    pending_reqs: Vec<(u64, Vec<u8>)>,
    clock_skew_ms: i64,
}

#[derive(Debug, Clone)]
struct ActiveWorkerSnapshot<M> {
    id: u64,
    vm: WorkerSnapshot,
    meta: M,
    pending_reqs: Vec<(u64, Vec<u8>)>,
    clock_skew_ms: i64,
}

/// Complete, pure-data snapshot of a simulated universe (all Worker VMs +
/// warm idle isolates + target environment + PRNG + virtual clock + ledger).
#[derive(Debug, Clone)]
pub struct UniverseSnapshot<T: Target> {
    pub root_seed: u64,
    pub branch_path: Vec<(u64, u64)>,
    pub vm_faults: VmFaultConfig,
    pub max_workers: usize,
    pub rng: DetRng,
    pub now_ms: i64,
    pub step: u64,
    pub next_worker_id: u64,
    workers: Vec<ActiveWorkerSnapshot<T::OpMeta>>,
    idle_vms: Vec<WorkerSnapshot>,
    pub target: T,
    pub ledger: PropertyLedger,
    pub trace: Vec<String>,
}

/// Compact deterministic recipe to replay any timeline (root seed + sequence
/// of `(step, fork_salt)` branch points).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplayRecipe {
    pub root_seed: u64,
    pub max_workers: usize,
    pub vm_faults: VmFaultConfig,
    pub branch_path: Vec<(u64, u64)>,
    pub total_steps: u64,
}

/// Result of one [`Universe::tick`] step.
pub struct TickReport {
    /// Edge-coverage hits collected from the Wasm VM stepped in this tick.
    pub edges: Vec<(u16, u8)>,
    /// Unique coverage site IDs hit in this tick.
    pub sites: Vec<u32>,
    /// True if a new property violation was recorded during this tick.
    pub new_violation: bool,
}

/// A deterministic multi-VM universe executing any [`Target`].
pub struct Universe<T: Target> {
    engine: DetEngine,
    pub root_seed: u64,
    pub branch_path: Vec<(u64, u64)>,
    pub vm_faults: VmFaultConfig,
    pub max_workers: usize,
    pub rng: DetRng,
    pub now_ms: i64,
    pub step: u64,
    next_worker_id: u64,
    workers: BTreeMap<u64, ActiveWorker<T::OpMeta>>,
    idle_vms: Vec<WorkerVm>,
    pub target: T,
    pub ledger: PropertyLedger,
    pub trace: Vec<String>,
}

impl<T: Target> Universe<T> {
    pub fn new(
        engine: DetEngine,
        target: T,
        seed: u64,
        max_workers: usize,
        vm_faults: VmFaultConfig,
    ) -> Self {
        Self {
            engine,
            root_seed: seed,
            branch_path: Vec::new(),
            vm_faults,
            max_workers: max_workers.max(1),
            rng: DetRng::from_seed(seed),
            now_ms: INITIAL_CLOCK_MS,
            step: 0,
            next_worker_id: 1,
            workers: BTreeMap::new(),
            idle_vms: Vec::new(),
            target,
            ledger: PropertyLedger::default(),
            trace: Vec::new(),
        }
    }

    /// Capture an exact full-universe snapshot that can be branched later.
    pub fn snapshot(&mut self) -> UniverseSnapshot<T> {
        let workers = self
            .workers
            .values_mut()
            .map(|w| ActiveWorkerSnapshot {
                id: w.id,
                vm: w.vm.snapshot(),
                meta: w.meta.clone(),
                pending_reqs: w.pending_reqs.clone(),
                clock_skew_ms: w.clock_skew_ms,
            })
            .collect();
        let idle_vms = self.idle_vms.iter_mut().map(|vm| vm.snapshot()).collect();
        UniverseSnapshot {
            root_seed: self.root_seed,
            branch_path: self.branch_path.clone(),
            vm_faults: self.vm_faults.clone(),
            max_workers: self.max_workers,
            rng: self.rng.clone(),
            now_ms: self.now_ms,
            step: self.step,
            next_worker_id: self.next_worker_id,
            workers,
            idle_vms,
            target: self.target.clone(),
            ledger: self.ledger.clone(),
            trace: self.trace.clone(),
        }
    }

    /// Restore a universe from a [`UniverseSnapshot`], forking the PRNG with
    /// `fork_salt` to create a new timeline branch.
    pub fn fork_from(
        engine: DetEngine,
        snap: &UniverseSnapshot<T>,
        fork_salt: u64,
    ) -> Result<Self, String> {
        let mut workers = BTreeMap::new();
        for ws in &snap.workers {
            let vm = WorkerVm::restore(&engine, &ws.vm, (snap.now_ms + ws.clock_skew_ms) as f64)?;
            workers.insert(
                ws.id,
                ActiveWorker {
                    id: ws.id,
                    vm,
                    meta: ws.meta.clone(),
                    pending_reqs: ws.pending_reqs.clone(),
                    clock_skew_ms: ws.clock_skew_ms,
                },
            );
        }
        let mut idle_vms = Vec::with_capacity(snap.idle_vms.len());
        for iv in &snap.idle_vms {
            idle_vms.push(WorkerVm::restore(&engine, iv, snap.now_ms as f64)?);
        }
        let mut rng = snap.rng.clone();
        let forked_rng = rng.fork(fork_salt);
        let mut branch_path = snap.branch_path.clone();
        branch_path.push((snap.step, fork_salt));

        Ok(Self {
            engine,
            root_seed: snap.root_seed,
            branch_path,
            vm_faults: snap.vm_faults.clone(),
            max_workers: snap.max_workers,
            rng: forked_rng,
            now_ms: snap.now_ms,
            step: snap.step,
            next_worker_id: snap.next_worker_id,
            workers,
            idle_vms,
            target: snap.target.clone(),
            ledger: snap.ledger.clone(),
            trace: snap.trace.clone(),
        })
    }

    /// Produce a compact replay recipe for the current timeline.
    pub fn recipe(&self) -> ReplayRecipe {
        ReplayRecipe {
            root_seed: self.root_seed,
            max_workers: self.max_workers,
            vm_faults: self.vm_faults.clone(),
            branch_path: self.branch_path.clone(),
            total_steps: self.step,
        }
    }

    /// Deterministically replay a [`ReplayRecipe`] from scratch (without
    /// needing any saved snapshot bytes).
    pub fn replay(
        engine: DetEngine,
        initial_target: T,
        recipe: &ReplayRecipe,
    ) -> Result<Self, String> {
        let mut u = Self::new(
            engine,
            initial_target,
            recipe.root_seed,
            recipe.max_workers,
            recipe.vm_faults.clone(),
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

        // Advance virtual clock (normal jitter or occasional large jump).
        if self.rng.chance(self.vm_faults.clock_jump_permille, 1000) {
            let (lo, hi) = self.vm_faults.clock_jump_range_ms;
            let jump = self.rng.gen_range_i64(lo, hi);
            self.now_ms += jump;
            self.log_event(format!("clock +{jump}ms -> {}", self.now_ms));
        } else {
            self.now_ms += self.rng.gen_range_i64(25, 350);
        }

        let mut edges = Vec::new();
        let mut sites = Vec::new();
        let mut should_check_invariants = false;

        let spawn_new = self.workers.is_empty()
            || (self.workers.len() < self.max_workers && self.rng.chance(38, 100));

        if spawn_new {
            let (op_bytes, meta, label) = self.target.next_op(&mut self.rng, self.now_ms);
            let wid = self.next_worker_id;
            self.next_worker_id += 1;

            let skew = if self.vm_faults.clock_skew_ms > 0 {
                self.rng
                    .gen_range_i64(-self.vm_faults.clock_skew_ms, self.vm_faults.clock_skew_ms)
            } else {
                0
            };
            let worker_now = (self.now_ms + skew) as f64;

            let mut vm = if !self.idle_vms.is_empty() && self.rng.chance(65, 100) {
                self.ledger.sometimes("warm_isolate_reused", true);
                self.idle_vms.pop().unwrap()
            } else {
                WorkerVm::new(&self.engine, worker_now)?
            };
            self.log_event(format!("w{wid} spawn {label}"));

            match vm.start(&op_bytes, worker_now, DEFAULT_STEP_FUEL) {
                Ok(()) => match vm.poll(worker_now, DEFAULT_STEP_FUEL) {
                    Ok(RawPollOutcome::Pending(reqs)) => {
                        edges.extend(vm.drain_edges());
                        sites.extend(vm.drain_sites());
                        self.workers.insert(
                            wid,
                            ActiveWorker {
                                id: wid,
                                vm,
                                meta,
                                pending_reqs: reqs,
                                clock_skew_ms: skew,
                            },
                        );
                        let active_metas: Vec<&T::OpMeta> =
                            self.workers.values().map(|w| &w.meta).collect();
                        self.target.on_spawn_active(&active_metas, &mut self.ledger);
                    }
                    Ok(RawPollOutcome::Ready(res)) => {
                        edges.extend(vm.drain_edges());
                        sites.extend(vm.drain_sites());
                        if self.idle_vms.len() < self.vm_faults.warm_isolate_pool {
                            self.idle_vms.push(vm);
                        }
                        let line =
                            self.target
                                .on_complete(wid, &meta, &res, self.step, &mut self.ledger);
                        self.log_event(format!("w{wid} {line}"));
                        should_check_invariants = true;
                    }
                    Err(trap) => {
                        edges.extend(vm.drain_edges());
                        sites.extend(vm.drain_sites());
                        self.handle_trap(wid, &meta, trap);
                        should_check_invariants = true;
                    }
                },
                Err(trap) => {
                    edges.extend(vm.drain_edges());
                    sites.extend(vm.drain_sites());
                    self.handle_trap(wid, &meta, trap);
                    should_check_invariants = true;
                }
            }
        } else {
            let ids: Vec<u64> = self.workers.keys().copied().collect();
            let chosen_id = ids[self.rng.gen_range(ids.len())];

            if self.rng.chance(self.vm_faults.worker_crash_permille, 1000) {
                if let Some(w) = self.workers.remove(&chosen_id) {
                    let lbl = self.target.op_label(&w.meta);
                    self.log_event(format!("w{chosen_id} CRASHED mid-{lbl}"));
                    self.ledger.sometimes("worker_crashed_mid_op", true);
                    should_check_invariants = true;
                }
            } else if let Some(mut w) = self.workers.remove(&chosen_id) {
                let req_idx = self.rng.gen_range(w.pending_reqs.len());
                let (req_id, req_bytes) = w.pending_reqs.remove(req_idx);
                let other_active: Vec<u64> = self.workers.keys().copied().collect();

                let handled = self.target.handle_req(
                    chosen_id,
                    &mut w.meta,
                    &req_bytes,
                    &other_active,
                    &mut self.rng,
                    self.now_ms + w.clock_skew_ms,
                    self.step,
                    &mut self.ledger,
                );
                self.log_event(format!("w{chosen_id} {}", handled.trace_summary));

                let fuel_budget = if self.rng.chance(self.vm_faults.fuel_kill_permille, 1000) {
                    2_000
                } else {
                    DEFAULT_STEP_FUEL
                };

                let worker_now = (self.now_ms + w.clock_skew_ms) as f64;
                let delivery = RawDelivery {
                    req_id,
                    resp: handled.resp_bytes,
                };
                match w.vm.deliver(&delivery, worker_now) {
                    Ok(()) => match w.vm.poll(worker_now, fuel_budget) {
                        Ok(RawPollOutcome::Pending(next_reqs)) => {
                            edges.extend(w.vm.drain_edges());
                            sites.extend(w.vm.drain_sites());
                            w.pending_reqs.extend(next_reqs);
                            self.workers.insert(chosen_id, w);
                            if handled.check_invariants {
                                should_check_invariants = true;
                            }
                        }
                        Ok(RawPollOutcome::Ready(res)) => {
                            edges.extend(w.vm.drain_edges());
                            sites.extend(w.vm.drain_sites());
                            if self.idle_vms.len() < self.vm_faults.warm_isolate_pool {
                                self.idle_vms.push(w.vm);
                            }
                            let line = self.target.on_complete(
                                chosen_id,
                                &w.meta,
                                &res,
                                self.step,
                                &mut self.ledger,
                            );
                            self.log_event(format!("w{chosen_id} {line}"));
                            should_check_invariants = true;
                        }
                        Err(trap) => {
                            edges.extend(w.vm.drain_edges());
                            sites.extend(w.vm.drain_sites());
                            self.handle_trap(chosen_id, &w.meta, trap);
                            should_check_invariants = true;
                        }
                    },
                    Err(trap) => {
                        edges.extend(w.vm.drain_edges());
                        sites.extend(w.vm.drain_sites());
                        self.handle_trap(chosen_id, &w.meta, trap);
                        should_check_invariants = true;
                    }
                }
            }
        }

        self.target.record_tick_assertions(&mut self.ledger);

        if should_check_invariants {
            self.target.check_invariants(self.step, &mut self.ledger);
        }

        let new_violation = self.ledger.violations.len() > prev_violations;
        Ok(TickReport {
            edges,
            sites,
            new_violation,
        })
    }

    fn handle_trap(&mut self, wid: u64, meta: &T::OpMeta, trap: VmTrap) {
        let lbl = self.target.op_label(meta);
        match trap {
            VmTrap::OutOfFuel => {
                self.log_event(format!("w{wid} OUT_OF_FUEL ({lbl})"));
                self.ledger.sometimes("worker_out_of_fuel", true);
            }
            VmTrap::Trap(msg) => {
                self.log_event(format!("w{wid} PANIC ({lbl}): {msg}"));
                self.ledger.always("no_guest_panic", false, self.step, || {
                    format!("worker w{wid} ({lbl}) trapped: {msg}")
                });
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
        format!(
            "step={} now={} violations={} {}",
            self.step,
            self.now_ms,
            self.ledger.violations.len(),
            self.target.state_fingerprint()
        )
    }
}
