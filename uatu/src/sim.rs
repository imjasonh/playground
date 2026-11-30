//! Deterministic multi-VM simulation universe.
//!
//! A [`Universe`] runs guest instances under a virtual clock and a scheduler
//! that draws every decision (what runs next, which faults fire, what the
//! workload does) from one [`Choices`] stream. The same seed, or the same
//! recorded choice sequence, always produces the same run.
//!
//! Two topologies are supported:
//!
//! - [`Topology::RequestScoped`]: each operation runs in its own short-lived
//!   instance, the way a serverless platform runs requests. Completed
//!   instances can be kept warm and reused, so state left in globals leaks
//!   into later requests as it does on a real platform.
//! - [`Topology::Nodes`]: a fixed set of long-lived instances (nodes), each
//!   running one operation at a time from its inbox. Targets send operations
//!   between nodes as [`Envelope`]s, and the network can drop, duplicate,
//!   reorder, and partition them. A crash restarts a node with fresh memory.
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
use crate::target::{Envelope, OpCtx, Target, VmFaultConfig};
use crate::vm::{
    AssertKind, DetEngine, GuestAbi, GuestSnapshot, GuestVm, VmTrap, DEFAULT_STEP_FUEL,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Initial virtual clock value (Unix epoch milliseconds, mid-Nov 2023).
pub const INITIAL_CLOCK_MS: i64 = 1_700_000_000_000;

/// The core `eventually` property that every started operation finishes,
/// whether it completes, traps, or dies in a crash.
pub const OP_COMPLETES: &str = "op_completes";

/// Fuel budget for a poll that the scheduler starves to simulate a CPU limit.
const STARVED_FUEL: u64 = 2_000;

/// How guest instances are arranged.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Topology {
    /// One short-lived instance per operation, at most `max_concurrent` at a
    /// time, keeping up to `warm_pool` completed instances for reuse.
    RequestScoped {
        max_concurrent: usize,
        warm_pool: usize,
    },
    /// `count` long-lived instances that each run one operation at a time.
    Nodes { count: usize },
}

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
    pub topology: Topology,
    pub faults: VmFaultConfig,
    #[serde(default)]
    pub schedule: ScheduleConfig,
}

impl SimConfig {
    /// Request-scoped instances with a warm pool of 3 and default faults.
    pub fn request_scoped(max_concurrent: usize) -> Self {
        Self {
            topology: Topology::RequestScoped {
                max_concurrent: max_concurrent.max(1),
                warm_pool: 3,
            },
            faults: VmFaultConfig::default(),
            schedule: ScheduleConfig::default(),
        }
    }

    /// `count` long-lived nodes with default faults.
    pub fn nodes(count: usize) -> Self {
        Self {
            topology: Topology::Nodes {
                count: count.max(1),
            },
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
        match self.topology {
            Topology::RequestScoped {
                max_concurrent: 0, ..
            } => Err("max_concurrent must be at least 1".into()),
            Topology::Nodes { count: 0 } => Err("a nodes topology needs at least 1 node".into()),
            _ => Ok(()),
        }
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
    pending: Vec<(u64, Vec<u8>)>,
}

#[derive(Debug, Clone)]
struct Queued<M> {
    id: u64,
    bytes: Vec<u8>,
    meta: M,
    label: String,
}

#[derive(Debug, Clone)]
struct InFlight<M> {
    from: Option<u64>,
    to: u64,
    bytes: Vec<u8>,
    meta: M,
    label: String,
}

#[derive(Debug, Clone)]
struct Partition {
    side_a: BTreeSet<u64>,
    until_step: u64,
}

impl Partition {
    fn blocks(&self, from: Option<u64>, to: u64) -> bool {
        from.is_some_and(|f| self.side_a.contains(&f) != self.side_a.contains(&to))
    }
}

struct Instance<M> {
    vm: GuestVm,
    skew_ms: i64,
    op: Option<OpState<M>>,
    inbox: VecDeque<Queued<M>>,
}

#[derive(Clone)]
struct InstanceSnapshot<M> {
    id: u64,
    vm: GuestSnapshot,
    skew_ms: i64,
    op: Option<OpState<M>>,
    inbox: VecDeque<Queued<M>>,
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
    backlog: VecDeque<Queued<T::OpMeta>>,
    network: Vec<InFlight<T::OpMeta>>,
    partition: Option<Partition>,
    tick_starts: Vec<usize>,
    guest_draws: u64,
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
    backlog: VecDeque<Queued<T::OpMeta>>,
    network: Vec<InFlight<T::OpMeta>>,
    partition: Option<Partition>,
    /// `choices.len()` at the start of each tick, for the shrinker.
    pub tick_starts: Vec<usize>,
    /// How many values guests have drawn with `uatu.draw`.
    pub guest_draws: u64,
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
        if matches!(sim.topology, Topology::Nodes { .. }) && engine.abi() == GuestAbi::Command {
            return Err(
                "a command guest runs one operation per instance, so it can't be a node".into(),
            );
        }
        let ledger = PropertyLedger {
            now_ms: INITIAL_CLOCK_MS,
            ..PropertyLedger::default()
        };
        let mut u = Self {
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
            backlog: VecDeque::new(),
            network: Vec::new(),
            partition: None,
            tick_starts: Vec::new(),
            guest_draws: 0,
            target,
            ledger,
            trace: Vec::new(),
        };
        if let Topology::Nodes { count } = u.sim.topology {
            for id in 0..count as u64 {
                let vm = u.new_vm(INITIAL_CLOCK_MS as f64)?;
                u.instances.insert(
                    id,
                    Instance {
                        vm,
                        skew_ms: 0,
                        op: None,
                        inbox: VecDeque::new(),
                    },
                );
            }
            u.next_id = count as u64;
        }
        Ok(u)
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
                    inbox: inst.inbox.clone(),
                })
                .collect(),
            idle: self.idle.iter_mut().map(GuestVm::snapshot).collect(),
            backlog: self.backlog.clone(),
            network: self.network.clone(),
            partition: self.partition.clone(),
            tick_starts: self.tick_starts.clone(),
            guest_draws: self.guest_draws,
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
                    inbox: s.inbox.clone(),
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
            backlog: snap.backlog.clone(),
            network: snap.network.clone(),
            partition: snap.partition.clone(),
            tick_starts: snap.tick_starts.clone(),
            guest_draws: snap.guest_draws,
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
            if stop(&u) {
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
    /// faults, partitions heal, and `eventually` obligations get deadlines.
    pub fn begin_quiet(&mut self) {
        if self.quiet_from_step.is_some() {
            return;
        }
        self.quiet_from_step = Some(self.step);
        self.partition = None;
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
    /// has failed and no message is in flight. A message opens its
    /// operation's obligation only when it's delivered.
    pub fn settled(&self) -> bool {
        self.ledger.open_count() == 0 && self.network.is_empty()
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
        match self.sim.topology {
            Topology::RequestScoped {
                max_concurrent,
                warm_pool,
            } => self.tick_request_scoped(max_concurrent, warm_pool, &faults, &mut out)?,
            Topology::Nodes { count } => self.tick_nodes(count, &faults, &mut out)?,
        }

        self.target.record_tick_assertions(&mut self.ledger);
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

    fn tick_request_scoped(
        &mut self,
        max_concurrent: usize,
        warm_pool: usize,
        faults: &VmFaultConfig,
        out: &mut TickOut,
    ) -> Result<(), String> {
        let runnable: Vec<u64> = self
            .instances
            .iter()
            .filter(|(_, i)| i.op.as_ref().is_some_and(|o| !o.pending.is_empty()))
            .map(|(&id, _)| id)
            .collect();
        let room = self.instances.len() < max_concurrent
            && (!self.backlog.is_empty() || self.may_start_ops());
        let spawn = room
            && (runnable.is_empty() || self.choices.chance(self.sim.schedule.spawn_permille, 1000));

        if spawn {
            let q = match self.backlog.pop_front() {
                Some(q) => q,
                None => self.new_op(),
            };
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
            self.log_event(format!("w{} spawn {}", q.id, q.label));
            let mut inst = Instance {
                vm,
                skew_ms,
                op: Some(OpState {
                    id: q.id,
                    meta: q.meta,
                    pending: Vec::new(),
                }),
                inbox: VecDeque::new(),
            };
            match self.run(q.id, None, &mut inst, Run::Start(q.bytes), out) {
                Outcome::Pending => {
                    self.instances.insert(q.id, inst);
                    self.notify_spawn();
                }
                Outcome::Completed => {
                    if self.idle.len() < warm_pool && inst.vm.reusable() {
                        self.idle.push(inst.vm);
                    }
                }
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
            let op = inst.op.take().expect("runnable instance has an op");
            let lbl = self.target.op_label(&op.meta);
            self.log_event(format!("w{id} CRASHED mid-{lbl}"));
            self.ledger.sometimes("worker_crashed_mid_op", true);
            self.ledger.discharge(OP_COMPLETES, &op_key(op.id));
            out.check = true;
            return Ok(());
        }
        let delivery = self.handle_next_req(id, None, &mut inst, out);
        let fuel = self.draw_fuel(faults);
        match self.run(id, None, &mut inst, Run::Deliver(delivery, fuel), out) {
            Outcome::Pending => {
                self.instances.insert(id, inst);
            }
            Outcome::Completed => {
                if self.idle.len() < warm_pool && inst.vm.reusable() {
                    self.idle.push(inst.vm);
                }
            }
            Outcome::Died => {}
        }
        Ok(())
    }

    fn tick_nodes(
        &mut self,
        count: usize,
        faults: &VmFaultConfig,
        out: &mut TickOut,
    ) -> Result<(), String> {
        if self
            .partition
            .as_ref()
            .is_some_and(|p| p.until_step <= self.step)
        {
            self.partition = None;
            self.log_event("partition healed".to_string());
        }
        if count >= 2
            && self.partition.is_none()
            && self.choices.chance(faults.net.partition_permille, 1000)
        {
            let mut side_a: BTreeSet<u64> = (0..count as u64)
                .filter(|_| self.choices.chance(1, 2))
                .collect();
            if side_a.is_empty() || side_a.len() == count {
                side_a = BTreeSet::from([0]);
            }
            let (lo, hi) = faults.net.partition_ticks;
            let ticks = self.choices.gen_range_i64(lo.max(1), hi.max(1)) as u64;
            self.log_event(format!("partition {side_a:?} for {ticks} ticks"));
            self.ledger.sometimes("network_partitioned", true);
            self.partition = Some(Partition {
                side_a,
                until_step: self.step.saturating_add(ticks),
            });
        }

        enum Action {
            Deliver(u64),
            Start(u64),
            Net(usize),
        }
        let mut actions = Vec::new();
        for (&id, inst) in &self.instances {
            match &inst.op {
                Some(op) if !op.pending.is_empty() => actions.push(Action::Deliver(id)),
                None if !inst.inbox.is_empty() => actions.push(Action::Start(id)),
                _ => {}
            }
        }
        for (idx, m) in self.network.iter().enumerate() {
            if !self
                .partition
                .as_ref()
                .is_some_and(|p| p.blocks(m.from, m.to))
            {
                actions.push(Action::Net(idx));
            }
        }

        let may_start = self.may_start_ops();
        if may_start
            && (actions.is_empty() || self.choices.chance(self.sim.schedule.spawn_permille, 1000))
        {
            let q = self.new_op();
            let node = self.choices.gen_range(count) as u64;
            self.log_event(format!("n{node} <- {}", q.label));
            self.instances
                .get_mut(&node)
                .expect("node exists")
                .inbox
                .push_back(q);
            return Ok(());
        }
        if actions.is_empty() {
            return Ok(());
        }

        match actions.swap_remove(self.choices.gen_range(actions.len())) {
            Action::Net(idx) => {
                let m = self.network.remove(idx);
                if self.choices.chance(faults.net.drop_permille, 1000) {
                    self.log_event(format!("n{} message dropped: {}", m.to, m.label));
                    self.ledger.sometimes("message_dropped", true);
                    return Ok(());
                }
                if self.choices.chance(faults.net.duplicate_permille, 1000) {
                    self.ledger.sometimes("message_duplicated", true);
                    self.network.push(m.clone());
                }
                let Some(inst) = self.instances.get_mut(&m.to) else {
                    self.log_event(format!("message to unknown node n{}: {}", m.to, m.label));
                    return Ok(());
                };
                let id = self.next_id;
                self.next_id += 1;
                inst.inbox.push_back(Queued {
                    id,
                    bytes: m.bytes,
                    meta: m.meta,
                    label: m.label.clone(),
                });
                self.open_op(id, &m.label);
                self.log_event(format!("n{} <- {}", m.to, m.label));
            }
            Action::Start(node) | Action::Deliver(node) => {
                let mut inst = self.instances.remove(&node).expect("node exists");
                if self.choices.chance(faults.worker_crash_permille, 1000) {
                    self.restart_node(node, &mut inst, "CRASHED")?;
                    self.instances.insert(node, inst);
                    out.check = true;
                    return Ok(());
                }
                let run = if let Some(op_id) = inst.op.as_ref().map(|o| o.id) {
                    let delivery = self.handle_next_req(op_id, Some(node), &mut inst, out);
                    Run::Deliver(delivery, self.draw_fuel(faults))
                } else {
                    let q = inst.inbox.pop_front().expect("start action has inbox");
                    self.log_event(format!("n{node} start w{} {}", q.id, q.label));
                    inst.op = Some(OpState {
                        id: q.id,
                        meta: q.meta,
                        pending: Vec::new(),
                    });
                    Run::Start(q.bytes)
                };
                let started = matches!(run, Run::Start(_));
                let op_id = inst.op.as_ref().map_or(0, |o| o.id);
                match self.run(op_id, Some(node), &mut inst, run, out) {
                    Outcome::Pending => {
                        self.instances.insert(node, inst);
                        if started {
                            self.notify_spawn();
                        }
                    }
                    Outcome::Completed => {
                        self.instances.insert(node, inst);
                    }
                    Outcome::Died => {
                        self.restart_node(node, &mut inst, "restarted after trap")?;
                        self.instances.insert(node, inst);
                    }
                }
            }
        }
        Ok(())
    }

    /// Replaces a node's VM with a fresh one, losing its memory and any
    /// operation in flight. Its inbox survives.
    fn restart_node(
        &mut self,
        node: u64,
        inst: &mut Instance<T::OpMeta>,
        why: &str,
    ) -> Result<(), String> {
        if let Some(op) = inst.op.take() {
            let lbl = self.target.op_label(&op.meta);
            self.log_event(format!("n{node} {why} mid-{lbl}"));
            self.ledger.sometimes("worker_crashed_mid_op", true);
            self.ledger.discharge(OP_COMPLETES, &op_key(op.id));
        } else {
            self.log_event(format!("n{node} {why}"));
        }
        self.ledger.sometimes("node_restarted", true);
        inst.vm = self.new_vm((self.now_ms + inst.skew_ms) as f64)?;
        Ok(())
    }

    /// Generates a new operation from the target and opens its
    /// [`OP_COMPLETES`] obligation.
    fn new_op(&mut self) -> Queued<T::OpMeta> {
        let (bytes, meta, label) = self.target.next_op(&mut self.choices, self.now_ms);
        let id = self.next_id;
        self.next_id += 1;
        self.open_op(id, &label);
        Queued {
            id,
            bytes,
            meta,
            label,
        }
    }

    fn open_op(&mut self, id: u64, label: &str) {
        self.ledger.eventually(
            OP_COMPLETES,
            &op_key(id),
            self.sim.schedule.op_deadline_ms,
            self.step,
            || label.to_string(),
        );
    }

    /// Takes one pending host call from `inst`'s operation, runs it against
    /// the target, and returns the delivery for the guest.
    fn handle_next_req(
        &mut self,
        op_id: u64,
        node: Option<u64>,
        inst: &mut Instance<T::OpMeta>,
        out: &mut TickOut,
    ) -> RawDelivery {
        let active = self.active_ops();
        let op = inst.op.as_mut().expect("instance has an op");
        let idx = self.choices.gen_range(op.pending.len());
        let (req_id, req) = op.pending.remove(idx);
        let ctx = OpCtx {
            op_id,
            node,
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
        self.log_event(format!("{} {}", who(op_id, node), handled.trace_summary));
        self.route_outbox(node);
        RawDelivery {
            req_id,
            resp: handled.resp_bytes,
        }
    }

    /// Runs one start or delivery on `inst` and polls it.
    fn run(
        &mut self,
        op_id: u64,
        node: Option<u64>,
        inst: &mut Instance<T::OpMeta>,
        run: Run,
        out: &mut TickOut,
    ) -> Outcome {
        let now = (self.now_ms + inst.skew_ms) as f64;
        let fuel = self.sim.schedule.poll_fuel;
        inst.vm.lend_choices(std::mem::replace(
            &mut self.choices,
            Choices::replay(Vec::new()),
        ));
        let result = match run {
            Run::Start(bytes) => inst
                .vm
                .start(&bytes, now, fuel)
                .and_then(|()| inst.vm.poll(now, fuel)),
            Run::Deliver(d, fuel) => inst
                .vm
                .deliver(&d, now)
                .and_then(|()| inst.vm.poll(now, fuel)),
        };
        self.choices = inst
            .vm
            .take_choices()
            .expect("the VM holds the lent choices");
        out.edges.extend(inst.vm.drain_edges());
        out.sites.extend(inst.vm.drain_sites());
        let (assertions, draws) = inst.vm.drain_guest_events();
        self.guest_draws += draws;
        for a in assertions {
            match a.kind {
                AssertKind::Always => {
                    let who = who(op_id, node);
                    self.ledger
                        .always(&a.name, a.ok, self.step, || format!("{who}: {}", a.detail));
                }
                AssertKind::Sometimes => self.ledger.sometimes(&a.name, a.ok),
            }
        }
        match result {
            Ok(RawPollOutcome::Pending(reqs)) => {
                inst.op
                    .as_mut()
                    .expect("instance has an op")
                    .pending
                    .extend(reqs);
                Outcome::Pending
            }
            Ok(RawPollOutcome::Ready(res)) => {
                let op = inst.op.take().expect("instance has an op");
                let active = self.active_ops();
                let ctx = OpCtx {
                    op_id,
                    node,
                    active_ops: &active,
                    now_ms: self.now_ms + inst.skew_ms,
                    step: self.step,
                };
                let line = self
                    .target
                    .on_complete(&op.meta, &res, &ctx, &mut self.ledger);
                self.ledger.discharge(OP_COMPLETES, &op_key(op_id));
                self.log_event(format!("{} {line}", who(op_id, node)));
                self.route_outbox(node);
                out.check = true;
                Outcome::Completed
            }
            Err(trap) => {
                let op = inst.op.take().expect("instance has an op");
                self.handle_trap(op_id, node, &op.meta, trap);
                self.ledger.discharge(OP_COMPLETES, &op_key(op_id));
                out.check = true;
                Outcome::Died
            }
        }
    }

    fn route_outbox(&mut self, from: Option<u64>) {
        for env in self.target.drain_outbox() {
            let Envelope {
                to,
                bytes,
                meta,
                label,
            } = env;
            match self.sim.topology {
                Topology::RequestScoped { .. } => {
                    let id = self.next_id;
                    self.next_id += 1;
                    self.open_op(id, &label);
                    self.backlog.push_back(Queued {
                        id,
                        bytes,
                        meta,
                        label,
                    });
                }
                Topology::Nodes { .. } => self.network.push(InFlight {
                    from,
                    to,
                    bytes,
                    meta,
                    label,
                }),
            }
        }
    }

    fn notify_spawn(&mut self) {
        let metas: Vec<&T::OpMeta> = self
            .instances
            .values()
            .filter_map(|i| i.op.as_ref().map(|o| &o.meta))
            .collect();
        self.target.on_spawn_active(&metas, &mut self.ledger);
    }

    fn active_ops(&self) -> Vec<u64> {
        self.instances
            .values()
            .filter_map(|i| i.op.as_ref().map(|o| o.id))
            .collect()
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

    fn handle_trap(&mut self, op_id: u64, node: Option<u64>, meta: &T::OpMeta, trap: VmTrap) {
        let lbl = self.target.op_label(meta);
        let who = who(op_id, node);
        match trap {
            VmTrap::OutOfFuel => {
                self.log_event(format!("{who} OUT_OF_FUEL ({lbl})"));
                self.ledger.sometimes("worker_out_of_fuel", true);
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

fn who(op_id: u64, node: Option<u64>) -> String {
    match node {
        Some(n) => format!("n{n}/w{op_id}"),
        None => format!("w{op_id}"),
    }
}
