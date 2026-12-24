//! Deterministic multi-VM simulation universe.
//!
//! A [`Universe`] runs guest instances under a virtual clock and a scheduler
//! that draws every decision (what runs next, which faults fire, what the
//! workload does) from one [`Choices`] stream. The same seed, or the same
//! recorded choice sequence, always produces the same run.
//!
//! Each operation runs in its own short-lived instance, the way a serverless
//! platform runs requests. Completed instances can be kept warm and reused,
//! so state left in globals leaks into later requests as it does on a real
//! platform.
//!
//! A run can end in two phases that check `eventually` properties. In the
//! quiet phase the simulator stops injecting faults and obligations get
//! deadlines. In the drain phase that follows, it also stops starting new
//! operations, unless a target obligation is still open and may need new work
//! to discharge, and ticks until every obligation resolves.
//!
//! Universes snapshot and fork at any step, and every run can be replayed from
//! a [`ReplayRecipe`].

use crate::abi::{RawDelivery, RawPollOutcome};
use crate::choices::Choices;
use crate::properties::{PropertyLedger, Violation};
use crate::target::{OpCtx, Target, VmFaultConfig};
use crate::vm::{AssertKind, DetEngine, GuestSnapshot, GuestVm, VmTrap, DEFAULT_STEP_FUEL};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Initial virtual clock value (Unix epoch milliseconds, mid-Nov 2023).
pub const INITIAL_CLOCK_MS: i64 = 1_700_000_000_000;

/// The core `eventually` property that every started operation finishes,
/// whether it completes, traps, or dies in a crash.
pub const OP_COMPLETES: &str = "op_completes";

/// Fuel budget for a poll that the scheduler starves to simulate a CPU limit.
const STARVED_FUEL: u64 = 2_000;

/// Scheduler knobs that aren't faults.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScheduleConfig {
    /// Probability (per 1000) per tick of starting a new operation instead of
    /// advancing a running one.
    pub spawn_permille: u32,
    /// Inclusive `(min, max)` milliseconds the clock advances per tick.
    pub tick_ms: (i64, i64),
    /// Probability (per 1000) of reusing a warm instance for a new operation.
    pub warm_reuse_permille: u32,
    /// How long after the quiet phase starts an operation may stay in flight
    /// before [`OP_COMPLETES`] fails.
    pub op_deadline_ms: i64,
    /// Fuel for each start and poll of a guest, before fault injection
    /// starves any.
    #[serde(default = "default_poll_fuel")]
    pub poll_fuel: u64,
}

/// The default [`ScheduleConfig::op_deadline_ms`].
pub const DEFAULT_OP_DEADLINE_MS: i64 = 60_000;

fn default_poll_fuel() -> u64 {
    DEFAULT_STEP_FUEL
}

impl Default for ScheduleConfig {
    fn default() -> Self {
        Self {
            spawn_permille: 380,
            tick_ms: (25, 350),
            warm_reuse_permille: 650,
            op_deadline_ms: DEFAULT_OP_DEADLINE_MS,
            poll_fuel: DEFAULT_STEP_FUEL,
        }
    }
}

/// Everything about a simulation except the target and the seed.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SimConfig {
    /// Most operations in flight at once, each in its own instance.
    pub max_concurrent: usize,
    /// Most completed instances kept warm for reuse.
    pub warm_pool: usize,
    pub faults: VmFaultConfig,
    #[serde(default)]
    pub schedule: ScheduleConfig,
}

impl SimConfig {
    /// Request-scoped instances with a warm pool of 3 and default faults.
    pub fn request_scoped(max_concurrent: usize) -> Self {
        Self {
            max_concurrent: max_concurrent.max(1),
            warm_pool: 3,
            faults: VmFaultConfig::default(),
            schedule: ScheduleConfig::default(),
        }
    }

    pub fn with_faults(mut self, faults: VmFaultConfig) -> Self {
        self.faults = faults;
        self
    }

    /// Rejects a configuration under which no operation could run, such as
    /// one read from a recipe someone edited.
    pub fn validate(&self) -> Result<(), String> {
        if self.max_concurrent == 0 {
            return Err("max_concurrent must be at least 1".into());
        }
        Ok(())
    }
}

impl Default for SimConfig {
    fn default() -> Self {
        Self::request_scoped(3)
    }
}

/// A complete recipe to deterministically replay a timeline from scratch.
///
/// A recipe from the explorer names a seed and the forks that led to the
/// timeline. A shrunk recipe carries the recorded `choices` instead, and the
/// seed and forks are ignored.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplayRecipe {
    pub root_seed: u64,
    /// `(step, salt)` forks applied before the tick at `step`.
    pub branch_path: Vec<(u64, u64)>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub choices: Option<Vec<u64>>,
    pub sim: SimConfig,
    /// The quiet phase starts before the tick after this step.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub quiet_from_step: Option<u64>,
    /// The drain phase starts before the tick after this step.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub drain_from_step: Option<u64>,
    pub total_steps: u64,
    /// The arguments of a `uatu exec` run, program name first. They are in
    /// the guest's memory, so they change the run.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub argv: Option<Vec<String>>,
    /// The guest's environment in a `uatu exec` run, as `NAME=VALUE`
    /// entries. A replay uses these, not the replaying process's.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub env: Vec<String>,
    /// The Go test a `uatu exec` run ran.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub test: Option<String>,
}

/// Caps on one replay, so that a replay whose guest loops ends early
/// instead of running until it spends a poll's fuel.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplayLimits {
    /// Most `uatu.draw` calls across the run's guests.
    pub draws: Option<u64>,
    /// Most fuel across the run's guests.
    pub fuel: Option<u64>,
}

/// The [`ReplayLimits`] cap that ended a replay.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LimitHit {
    Draws,
    Fuel,
}

/// Per-tick output used by the explorer for coverage-guided scheduling.
pub struct TickReport {
    /// AFL-style `(edge_id, hit_count)` pairs observed during this tick.
    pub edges: Vec<(u16, u8)>,
    /// Unique coverage site IDs hit during this tick.
    pub sites: Vec<u32>,
    /// Whether at least one new property violation was recorded.
    pub new_violations: Vec<Violation>,
}

#[derive(Debug, Clone)]
struct OpState<M> {
    id: u64,
    meta: M,
    label: String,
    pending: Vec<(u64, Vec<u8>)>,
}

struct Instance<M> {
    vm: GuestVm,
    skew_ms: i64,
    op: OpState<M>,
}

#[derive(Clone)]
struct InstanceSnapshot<M> {
    id: u64,
    vm: GuestSnapshot,
    skew_ms: i64,
    op: OpState<M>,
}

/// A pure-data, cloneable snapshot of an entire universe.
#[derive(Clone)]
pub struct UniverseSnapshot<T: Target> {
    sim: SimConfig,
    root_seed: u64,
    branch_path: Vec<(u64, u64)>,
    choices: Choices,
    now_ms: i64,
    step: u64,
    quiet_from_step: Option<u64>,
    drain_from_step: Option<u64>,
    next_id: u64,
    instances: Vec<InstanceSnapshot<T::OpMeta>>,
    idle: Vec<GuestSnapshot>,
    tick_starts: Vec<usize>,
    guest_draws: u64,
    guest_fuel: u64,
    limits: ReplayLimits,
    limit_hit: Option<LimitHit>,
    target: T,
    ledger: PropertyLedger,
    trace: Vec<String>,
}

/// What happened to an instance after the scheduler ran it.
enum Outcome {
    Pending,
    Completed,
    Died,
}

enum Run {
    Start(Vec<u8>),
    Deliver(RawDelivery, u64),
}

#[derive(Default)]
struct TickOut {
    edges: Vec<(u16, u8)>,
    sites: Vec<u32>,
    check: bool,
}

/// One deterministic simulation timeline.
pub struct Universe<T: Target> {
    engine: DetEngine,
    pub sim: SimConfig,
    pub root_seed: u64,
    pub branch_path: Vec<(u64, u64)>,
    pub choices: Choices,
    pub now_ms: i64,
    pub step: u64,
    pub quiet_from_step: Option<u64>,
    pub drain_from_step: Option<u64>,
    next_id: u64,
    instances: BTreeMap<u64, Instance<T::OpMeta>>,
    idle: Vec<GuestVm>,
    /// `choices.len()` at the start of each tick, for the shrinker.
    pub tick_starts: Vec<usize>,
    /// How many values guests have drawn with `uatu.draw`.
    pub guest_draws: u64,
    /// How much fuel guests have used.
    pub guest_fuel: u64,
    /// Caps on the run's draws and fuel.
    pub limits: ReplayLimits,
    /// The cap in [`Self::limits`] that a guest reached, which ends a replay.
    pub limit_hit: Option<LimitHit>,
    /// The values guests' `uatu.draw` calls returned, in order, when set.
    /// [`Self::tick`] appends to it.
    pub draw_log: Option<Vec<u64>>,
    pub target: T,
    pub ledger: PropertyLedger,
    /// The last [`TRACE_CAP`] events.
    pub trace: Vec<String>,
}

/// How many trace events a [`Universe`] keeps.
pub const TRACE_CAP: usize = 400;

impl<T: Target> Universe<T> {
    /// Creates a universe that draws random choices from `seed`.
    pub fn new(engine: DetEngine, target: T, seed: u64, sim: SimConfig) -> Result<Self, String> {
        let mut u = Self::with_choices(engine, target, sim, Choices::from_seed(seed))?;
        u.root_seed = seed;
        Ok(u)
    }

    /// Creates a universe that draws from `choices`.
    pub fn with_choices(
        engine: DetEngine,
        target: T,
        sim: SimConfig,
        choices: Choices,
    ) -> Result<Self, String> {
        sim.validate()?;
        let ledger = PropertyLedger {
            now_ms: INITIAL_CLOCK_MS,
            ..PropertyLedger::default()
        };
        Ok(Self {
            engine,
            sim,
            root_seed: 0,
            branch_path: Vec::new(),
            choices,
            now_ms: INITIAL_CLOCK_MS,
            step: 0,
            quiet_from_step: None,
            drain_from_step: None,
            next_id: 0,
            instances: BTreeMap::new(),
            idle: Vec::new(),
            tick_starts: Vec::new(),
            guest_draws: 0,
            guest_fuel: 0,
            limits: ReplayLimits::default(),
            limit_hit: None,
            draw_log: None,
            target,
            ledger,
            trace: Vec::new(),
        })
    }

    /// Instantiates the guest with its clock at `now_ms` and seeds its WASI
    /// `random_get` from the choice stream, so no two instances share a
    /// random sequence and shrinking can reach the seeds.
    fn new_vm(&mut self, now_ms: f64) -> Result<GuestVm, String> {
        let mut vm = GuestVm::new(&self.engine, now_ms)?;
        vm.seed_random(self.choices.next_u64());
        Ok(vm)
    }

    /// Capture a complete, cloneable snapshot of this universe.
    pub fn snapshot(&mut self) -> UniverseSnapshot<T> {
        UniverseSnapshot {
            sim: self.sim.clone(),
            root_seed: self.root_seed,
            branch_path: self.branch_path.clone(),
            choices: self.choices.clone(),
            now_ms: self.now_ms,
            step: self.step,
            quiet_from_step: self.quiet_from_step,
            drain_from_step: self.drain_from_step,
            next_id: self.next_id,
            instances: self
                .instances
                .iter_mut()
                .map(|(&id, inst)| InstanceSnapshot {
                    id,
                    vm: inst.vm.snapshot(),
                    skew_ms: inst.skew_ms,
                    op: inst.op.clone(),
                })
                .collect(),
            idle: self.idle.iter_mut().map(GuestVm::snapshot).collect(),
            tick_starts: self.tick_starts.clone(),
            guest_draws: self.guest_draws,
            guest_fuel: self.guest_fuel,
            limits: self.limits,
            limit_hit: self.limit_hit,
            target: self.target.clone(),
            ledger: self.ledger.clone(),
            trace: self.trace.clone(),
        }
    }

    /// Restore a new universe from `snap` and fork its choice stream with
    /// `salt` so it diverges from its parent.
    pub fn fork_from(
        engine: DetEngine,
        snap: &UniverseSnapshot<T>,
        salt: u64,
    ) -> Result<Self, String> {
        let mut instances = BTreeMap::new();
        for s in &snap.instances {
            instances.insert(
                s.id,
                Instance {
                    vm: GuestVm::restore(&engine, &s.vm, (snap.now_ms + s.skew_ms) as f64)?,
                    skew_ms: s.skew_ms,
                    op: s.op.clone(),
                },
            );
        }
        let idle = snap
            .idle
            .iter()
            .map(|s| GuestVm::restore(&engine, s, snap.now_ms as f64))
            .collect::<Result<Vec<_>, _>>()?;
        let mut choices = snap.choices.clone();
        choices.fork(salt);
        let mut branch_path = snap.branch_path.clone();
        branch_path.push((snap.step, salt));
        Ok(Self {
            engine,
            sim: snap.sim.clone(),
            root_seed: snap.root_seed,
            branch_path,
            choices,
            now_ms: snap.now_ms,
            step: snap.step,
            quiet_from_step: snap.quiet_from_step,
            drain_from_step: snap.drain_from_step,
            next_id: snap.next_id,
            instances,
            idle,
            tick_starts: snap.tick_starts.clone(),
            guest_draws: snap.guest_draws,
            guest_fuel: snap.guest_fuel,
            limits: snap.limits,
            limit_hit: snap.limit_hit,
            draw_log: None,
            target: snap.target.clone(),
            ledger: snap.ledger.clone(),
            trace: snap.trace.clone(),
        })
    }

    /// A recipe that replays this timeline from scratch.
    pub fn recipe(&self) -> ReplayRecipe {
        ReplayRecipe {
            root_seed: self.root_seed,
            branch_path: self.branch_path.clone(),
            choices: self
                .choices
                .is_replay()
                .then(|| self.choices.record().to_vec()),
            sim: self.sim.clone(),
            quiet_from_step: self.quiet_from_step,
            drain_from_step: self.drain_from_step,
            total_steps: self.step,
            argv: None,
            env: Vec::new(),
            test: None,
        }
    }

    /// Deterministically replay a [`ReplayRecipe`] from scratch.
    pub fn replay(engine: DetEngine, target: T, recipe: &ReplayRecipe) -> Result<Self, String> {
        Self::replay_until(engine, target, recipe, |_| false)
    }

    /// Replays `recipe`, stopping early after any tick for which `stop`
    /// returns true.
    pub fn replay_until(
        engine: DetEngine,
        target: T,
        recipe: &ReplayRecipe,
        stop: impl FnMut(&Self) -> bool,
    ) -> Result<Self, String> {
        Self::replay_limited(engine, target, recipe, ReplayLimits::default(), stop)
    }

    /// Replays `recipe` under `limits`, stopping early after any tick for
    /// which `stop` returns true or in which a guest reached a limit.
    pub fn replay_limited(
        engine: DetEngine,
        target: T,
        recipe: &ReplayRecipe,
        limits: ReplayLimits,
        stop: impl FnMut(&Self) -> bool,
    ) -> Result<Self, String> {
        Self::replay_with(engine, target, recipe, |u| u.limits = limits, stop)
    }

    /// Replays `recipe`, calling `setup` on the new universe before its
    /// first tick and stopping early as [`Self::replay_limited`] does.
    pub fn replay_with(
        engine: DetEngine,
        target: T,
        recipe: &ReplayRecipe,
        setup: impl FnOnce(&mut Self),
        mut stop: impl FnMut(&Self) -> bool,
    ) -> Result<Self, String> {
        let (mut u, forks) = match &recipe.choices {
            Some(values) => (
                Self::with_choices(
                    engine,
                    target,
                    recipe.sim.clone(),
                    Choices::replay(values.clone()),
                )?,
                &[][..],
            ),
            None => (
                Self::new(engine, target, recipe.root_seed, recipe.sim.clone())?,
                &recipe.branch_path[..],
            ),
        };
        u.root_seed = recipe.root_seed;
        setup(&mut u);
        let mut fork_idx = 0;
        while u.step < recipe.total_steps {
            while fork_idx < forks.len() && forks[fork_idx].0 == u.step {
                let salt = forks[fork_idx].1;
                u.choices.fork(salt);
                u.branch_path.push((u.step, salt));
                fork_idx += 1;
            }
            if recipe.quiet_from_step == Some(u.step) {
                u.begin_quiet();
            }
            if recipe.drain_from_step == Some(u.step) {
                u.begin_drain();
            }
            u.tick()?;
            if stop(&u) || u.limit_hit.is_some() {
                break;
            }
        }
        Ok(u)
    }

    /// Reports whether the quiet phase has started.
    pub fn is_quiet(&self) -> bool {
        self.quiet_from_step.is_some()
    }

    /// Starts the quiet phase: from the next tick, the simulator injects no
    /// faults and `eventually` obligations get deadlines.
    pub fn begin_quiet(&mut self) {
        if self.quiet_from_step.is_some() {
            return;
        }
        self.quiet_from_step = Some(self.step);
        self.ledger.now_ms = self.now_ms;
        self.ledger.begin_quiet();
        self.target.on_quiet(self.step, &mut self.ledger);
        self.log_event("quiet: faults off".to_string());
    }

    /// Starts the drain phase, and the quiet phase if it hasn't started.
    pub fn begin_drain(&mut self) {
        self.begin_quiet();
        if self.drain_from_step.is_none() {
            self.drain_from_step = Some(self.step);
            self.log_event(
                "drain: no new operations unless a target obligation is open".to_string(),
            );
        }
    }

    /// Reports whether every `eventually` obligation has been discharged or
    /// has failed.
    pub fn settled(&self) -> bool {
        self.ledger.open_count() == 0
    }

    /// Reports whether the scheduler may start a new operation from the
    /// target's workload.
    fn may_start_ops(&self) -> bool {
        self.drain_from_step.is_none() || self.ledger.has_open_except(OP_COMPLETES)
    }

    /// Execute one deterministic scheduling step.
    pub fn tick(&mut self) -> Result<TickReport, String> {
        self.step += 1;
        self.tick_starts.push(self.choices.len());
        let faults = if self.is_quiet() {
            VmFaultConfig::none()
        } else {
            self.sim.faults.clone()
        };

        if self.choices.chance(faults.clock_jump_permille, 1000) {
            let (lo, hi) = faults.clock_jump_range_ms;
            let jump = self.choices.gen_range_i64(lo, hi);
            self.now_ms += jump;
            self.log_event(format!("clock +{jump}ms -> {}", self.now_ms));
        } else {
            let (lo, hi) = self.sim.schedule.tick_ms;
            self.now_ms += self.choices.gen_range_i64(lo, hi);
        }
        self.ledger.now_ms = self.now_ms;

        let mut out = TickOut::default();
        self.schedule(&faults, &mut out)?;

        if out.check {
            self.target.check_invariants(self.step, &mut self.ledger);
        }
        self.ledger.check_deadlines(self.step);

        Ok(TickReport {
            edges: out.edges,
            sites: out.sites,
            new_violations: self.ledger.take_recent_violations(),
        })
    }

    /// Spawns a new operation or advances a running one.
    fn schedule(&mut self, faults: &VmFaultConfig, out: &mut TickOut) -> Result<(), String> {
        let runnable: Vec<u64> = self
            .instances
            .iter()
            .filter(|(_, i)| !i.op.pending.is_empty())
            .map(|(&id, _)| id)
            .collect();
        let room = self.instances.len() < self.sim.max_concurrent && self.may_start_ops();
        let spawn = room
            && (runnable.is_empty() || self.choices.chance(self.sim.schedule.spawn_permille, 1000));

        if spawn {
            let (id, bytes, meta, label) = self.new_op();
            let skew_ms = self.draw_skew(faults);
            let now = (self.now_ms + skew_ms) as f64;
            let vm = if !self.idle.is_empty()
                && self
                    .choices
                    .chance(self.sim.schedule.warm_reuse_permille, 1000)
            {
                self.ledger.sometimes("warm_instance_reused", true);
                self.idle.pop().expect("idle pool is not empty")
            } else {
                self.new_vm(now)?
            };
            self.log_event(format!("w{id} spawn {label}"));
            let mut inst = Instance {
                vm,
                skew_ms,
                op: OpState {
                    id,
                    meta,
                    label,
                    pending: Vec::new(),
                },
            };
            match self.run(&mut inst, Run::Start(bytes), out) {
                Outcome::Pending => {
                    self.instances.insert(id, inst);
                    self.notify_spawn();
                }
                Outcome::Completed => self.keep_warm(inst.vm),
                Outcome::Died => {}
            }
            return Ok(());
        }
        if runnable.is_empty() {
            return Ok(());
        }

        let id = runnable[self.choices.gen_range(runnable.len())];
        let mut inst = self.instances.remove(&id).expect("runnable instance");
        if self.choices.chance(faults.worker_crash_permille, 1000) {
            self.log_event(format!("w{id} CRASHED mid-{}", inst.op.label));
            self.ledger.sometimes("worker_crashed_mid_op", true);
            self.ledger.discharge(OP_COMPLETES, &op_key(id));
            out.check = true;
            return Ok(());
        }
        let delivery = self.handle_next_req(&mut inst, out);
        let fuel = self.draw_fuel(faults);
        match self.run(&mut inst, Run::Deliver(delivery, fuel), out) {
            Outcome::Pending => {
                self.instances.insert(id, inst);
            }
            Outcome::Completed => self.keep_warm(inst.vm),
            Outcome::Died => {}
        }
        Ok(())
    }

    fn keep_warm(&mut self, vm: GuestVm) {
        if self.idle.len() < self.sim.warm_pool && vm.reusable() {
            self.idle.push(vm);
        }
    }

    /// Generates a new operation from the target and opens its
    /// [`OP_COMPLETES`] obligation.
    fn new_op(&mut self) -> (u64, Vec<u8>, T::OpMeta, String) {
        let (bytes, meta, label) = self.target.next_op(&mut self.choices, self.now_ms);
        let id = self.next_id;
        self.next_id += 1;
        self.ledger.eventually(
            OP_COMPLETES,
            &op_key(id),
            self.sim.schedule.op_deadline_ms,
            self.step,
            || label.clone(),
        );
        (id, bytes, meta, label)
    }

    /// Takes one pending host call from `inst`'s operation, runs it against
    /// the target, and returns the delivery for the guest.
    fn handle_next_req(
        &mut self,
        inst: &mut Instance<T::OpMeta>,
        out: &mut TickOut,
    ) -> RawDelivery {
        let active = self.active_ops();
        let op = &mut inst.op;
        let idx = self.choices.gen_range(op.pending.len());
        let (req_id, req) = op.pending.remove(idx);
        let ctx = OpCtx {
            op_id: op.id,
            active_ops: &active,
            now_ms: self.now_ms + inst.skew_ms,
            step: self.step,
        };
        let handled = self.target.handle_req(
            &mut op.meta,
            &req,
            &ctx,
            &mut self.choices,
            &mut self.ledger,
        );
        out.check |= handled.check_invariants;
        let op_id = op.id;
        self.log_event(format!("{} {}", op_key(op_id), handled.trace_summary));
        RawDelivery {
            req_id,
            resp: handled.resp_bytes,
        }
    }

    /// Runs one start or delivery on `inst` and polls it.
    fn run(&mut self, inst: &mut Instance<T::OpMeta>, run: Run, out: &mut TickOut) -> Outcome {
        let op_id = inst.op.id;
        let who = op_key(op_id);
        let now = (self.now_ms + inst.skew_ms) as f64;
        let fuel_left = self
            .limits
            .fuel
            .map_or(u64::MAX, |f| f.saturating_sub(self.guest_fuel));
        let capped = |fuel: u64| (fuel.min(fuel_left), fuel > fuel_left);
        let fuel_before = inst.vm.fuel_used;
        inst.vm.set_draw_limit(
            self.limits
                .draws
                .map_or(u64::MAX, |d| d.saturating_sub(self.guest_draws)),
        );
        if self.draw_log.is_some() {
            inst.vm.log_draws();
        }
        inst.vm.lend_choices(std::mem::replace(
            &mut self.choices,
            Choices::replay(Vec::new()),
        ));
        let (result, fuel_capped) = match run {
            Run::Start(bytes) => {
                let (fuel, capped) = capped(self.sim.schedule.poll_fuel);
                let r = inst.vm.start(&bytes, now, fuel).and_then(|()| {
                    // Under a cap, start and the first poll share it.
                    let left = if capped {
                        fuel.saturating_sub(inst.vm.fuel_used - fuel_before)
                    } else {
                        fuel
                    };
                    inst.vm.poll(now, left)
                });
                (r, capped)
            }
            Run::Deliver(d, fuel) => {
                let (fuel, capped) = capped(fuel);
                let r = inst
                    .vm
                    .deliver(&d, now)
                    .and_then(|()| inst.vm.poll(now, fuel));
                (r, capped)
            }
        };
        self.guest_fuel += inst.vm.fuel_used - fuel_before;
        self.choices = inst
            .vm
            .take_choices()
            .expect("the VM holds the lent choices");
        out.edges.extend(inst.vm.drain_edges());
        out.sites.extend(inst.vm.drain_sites());
        let (assertions, draws) = inst.vm.drain_guest_events();
        self.guest_draws += draws;
        if let Some(log) = self.draw_log.as_mut() {
            log.extend(inst.vm.take_drawn());
        }
        for a in assertions {
            match a.kind {
                AssertKind::Always => {
                    self.ledger
                        .always(&a.name, a.ok, self.step, || format!("{who}: {}", a.detail));
                }
                AssertKind::Sometimes => self.ledger.sometimes(&a.name, a.ok),
            }
        }
        match result {
            Ok(RawPollOutcome::Pending(reqs)) => {
                inst.op.pending.extend(reqs);
                Outcome::Pending
            }
            Ok(RawPollOutcome::Ready(res)) => {
                let active = self.active_ops();
                let ctx = OpCtx {
                    op_id,
                    active_ops: &active,
                    now_ms: self.now_ms + inst.skew_ms,
                    step: self.step,
                };
                let line = self
                    .target
                    .on_complete(&inst.op.meta, &res, &ctx, &mut self.ledger);
                self.ledger.discharge(OP_COMPLETES, &who);
                self.log_event(format!("{who} {line}"));
                out.check = true;
                Outcome::Completed
            }
            Err(trap) => {
                let hit = match trap {
                    VmTrap::DrawLimit => Some(LimitHit::Draws),
                    VmTrap::OutOfFuel if fuel_capped => Some(LimitHit::Fuel),
                    _ => None,
                };
                match hit {
                    Some(hit) => {
                        let what = match hit {
                            LimitHit::Draws => "draw",
                            LimitHit::Fuel => "fuel",
                        };
                        self.log_event(format!("{who} passed the replay's {what} limit"));
                        self.limit_hit = Some(hit);
                    }
                    None => self.handle_trap(op_id, &inst.op.label, trap),
                }
                self.ledger.discharge(OP_COMPLETES, &who);
                out.check = true;
                Outcome::Died
            }
        }
    }

    fn notify_spawn(&mut self) {
        let metas: Vec<&T::OpMeta> = self.instances.values().map(|i| &i.op.meta).collect();
        self.target.on_spawn_active(&metas, &mut self.ledger);
    }

    fn active_ops(&self) -> Vec<u64> {
        self.instances.keys().copied().collect()
    }

    /// Draws a clock skew in `[-max, max]` that shrinks toward 0.
    fn draw_skew(&mut self, faults: &VmFaultConfig) -> i64 {
        let max = faults.clock_skew_ms;
        if max <= 0 {
            return 0;
        }
        let v = self.choices.gen_range_i64(0, max.saturating_mul(2));
        if v % 2 == 0 {
            v / 2
        } else {
            -(v + 1) / 2
        }
    }

    fn draw_fuel(&mut self, faults: &VmFaultConfig) -> u64 {
        if self.choices.chance(faults.fuel_kill_permille, 1000) {
            STARVED_FUEL
        } else {
            self.sim.schedule.poll_fuel
        }
    }

    fn handle_trap(&mut self, op_id: u64, lbl: &str, trap: VmTrap) {
        let who = op_key(op_id);
        match trap {
            VmTrap::OutOfFuel => {
                self.log_event(format!("{who} OUT_OF_FUEL ({lbl})"));
                self.ledger.sometimes("worker_out_of_fuel", true);
            }
            VmTrap::DrawLimit => {
                self.log_event(format!("{who} DRAW_LIMIT ({lbl})"));
            }
            VmTrap::Trap(msg) => {
                self.log_event(format!("{who} PANIC ({lbl}): {msg}"));
                self.ledger.always("no_guest_panic", false, self.step, || {
                    format!("{who} ({lbl}) trapped: {msg}")
                });
            }
        }
    }

    fn log_event(&mut self, msg: String) {
        if self.trace.len() == TRACE_CAP {
            self.trace.remove(0);
        }
        self.trace.push(format!("[s{:04}] {msg}", self.step));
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

fn op_key(id: u64) -> String {
    format!("w{id}")
}
