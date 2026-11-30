//! Target-agnostic interface for plugging any Wasm system under test into
//! `uatu`'s deterministic multi-VM universe and multiverse explorer.

use crate::choices::Choices;
use crate::properties::PropertyLedger;
use serde::{Deserialize, Serialize};

/// Generic VM-level fault-injection probabilities (all expressed per 1000).
/// Target-specific backend faults (for example storage errors) live inside
/// each [`Target`] implementation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VmFaultConfig {
    /// Probability (per 1000) of killing a guest instance mid-operation.
    pub worker_crash_permille: u32,
    /// Probability (per 1000) of advancing the virtual clock by a large jump.
    pub clock_jump_permille: u32,
    /// Range `(min_ms, max_ms)` for large virtual clock jumps.
    pub clock_jump_range_ms: (i64, i64),
    /// Maximum per-instance clock skew `[-clock_skew_ms, +clock_skew_ms]`
    /// (models wall-clock drift between machines).
    #[serde(default)]
    pub clock_skew_ms: i64,
    /// Probability (per 1000) of starving a guest's fuel budget to simulate
    /// deterministic CPU-limit termination.
    pub fuel_kill_permille: u32,
    /// Faults for messages between nodes in the [`crate::sim::Topology::Nodes`]
    /// topology.
    #[serde(default)]
    pub net: NetFaultConfig,
}

impl Default for VmFaultConfig {
    fn default() -> Self {
        Self {
            worker_crash_permille: 25,
            clock_jump_permille: 40,
            clock_jump_range_ms: (5_500, 150_000),
            clock_skew_ms: 3_000,
            fuel_kill_permille: 10,
            net: NetFaultConfig::default(),
        }
    }
}

impl VmFaultConfig {
    pub fn none() -> Self {
        Self {
            worker_crash_permille: 0,
            clock_jump_permille: 0,
            clock_jump_range_ms: (0, 0),
            clock_skew_ms: 0,
            fuel_kill_permille: 0,
            net: NetFaultConfig::none(),
        }
    }
}

/// Network faults between nodes (probabilities per 1000). Messages are always
/// delivered in an order the scheduler picks, so reordering needs no knob.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NetFaultConfig {
    /// Probability (per 1000) that a message is lost.
    pub drop_permille: u32,
    /// Probability (per 1000) that a delivered message is delivered again
    /// later.
    pub duplicate_permille: u32,
    /// Probability (per 1000) per tick of splitting the nodes into two sides
    /// that can't reach each other.
    pub partition_permille: u32,
    /// Inclusive `(min, max)` number of ticks a partition lasts.
    pub partition_ticks: (i64, i64),
}

impl Default for NetFaultConfig {
    fn default() -> Self {
        Self {
            drop_permille: 20,
            duplicate_permille: 10,
            partition_permille: 5,
            partition_ticks: (10, 60),
        }
    }
}

impl NetFaultConfig {
    pub fn none() -> Self {
        Self {
            drop_permille: 0,
            duplicate_permille: 0,
            partition_permille: 0,
            partition_ticks: (0, 0),
        }
    }
}

/// Outcome of [`Target::handle_req`] returned to the scheduler.
pub struct ReqHandled {
    /// Opaque response bytes delivered back to the suspended Wasm guest.
    pub resp_bytes: Vec<u8>,
    /// Compact label for the deterministic event trace.
    pub trace_summary: String,
    /// Whether this request mutated shared state and should trigger an
    /// immediate [`Target::check_invariants`] pass.
    pub check_invariants: bool,
}

/// Where and when an operation is running.
#[derive(Debug, Clone, Copy)]
pub struct OpCtx<'a> {
    /// The operation's ID, unique within a universe.
    pub op_id: u64,
    /// The node running the operation, in the
    /// [`crate::sim::Topology::Nodes`] topology.
    pub node: Option<u64>,
    /// The IDs of the other operations in flight.
    pub active_ops: &'a [u64],
    /// The universe clock, before the instance's skew.
    pub now_ms: i64,
    pub step: u64,
}

/// An operation that a target sends to a node, for example a reply from one
/// node to another. In the request-scoped topology the `to` field is ignored
/// and the operation joins the queue of operations to start.
#[derive(Debug, Clone)]
pub struct Envelope<M> {
    pub to: u64,
    pub bytes: Vec<u8>,
    pub meta: M,
    pub label: String,
}

/// A pluggable system under test (workload generator + simulated environment +
/// domain-specific invariants) driven by `uatu`'s deterministic Wasm VM.
///
/// Implementing `Clone` allows [`crate::sim::Universe`] to capture and fork
/// complete full-universe snapshots at any scheduling step.
///
/// Draw every decision from the [`Choices`] stream the simulator passes in,
/// never from another source of randomness, so runs replay and shrink.
pub trait Target: Clone {
    /// Target-specific per-operation metadata (kept alongside each running
    /// operation and cloned into universe snapshots).
    type OpMeta: Clone;

    /// Generate the next operation payload to start, plus its metadata and a
    /// short trace label.
    fn next_op(&mut self, choices: &mut Choices, now_ms: i64) -> (Vec<u8>, Self::OpMeta, String);

    /// Observe that a new operation is now running alongside `active_metas`
    /// (useful for recording concurrency `sometimes` assertions).
    fn on_spawn_active(&mut self, _active_metas: &[&Self::OpMeta], _ledger: &mut PropertyLedger) {}

    /// Execute one suspended host call against the target's simulated
    /// environment (storage, network, database, and so on).
    fn handle_req(
        &mut self,
        meta: &mut Self::OpMeta,
        req_bytes: &[u8],
        ctx: &OpCtx<'_>,
        choices: &mut Choices,
        ledger: &mut PropertyLedger,
    ) -> ReqHandled;

    /// Observe an operation completing with `result_bytes`. Returns a short
    /// trace line describing the outcome.
    fn on_complete(
        &mut self,
        meta: &Self::OpMeta,
        result_bytes: &[u8],
        ctx: &OpCtx<'_>,
        ledger: &mut PropertyLedger,
    ) -> String;

    /// Operations to send to nodes, collected after each call to
    /// [`Target::handle_req`] and [`Target::on_complete`].
    fn drain_outbox(&mut self) -> Vec<Envelope<Self::OpMeta>> {
        Vec::new()
    }

    /// Called once when the run enters its quiet phase. Turn off
    /// target-level faults here, and open `eventually` obligations for
    /// whatever the system should achieve once faults stop.
    fn on_quiet(&mut self, _step: u64, _ledger: &mut PropertyLedger) {}

    /// Format a short label for `meta` (used in crash/trap trace lines).
    fn op_label(&self, meta: &Self::OpMeta) -> String;

    /// Run global invariants over the target's simulated state and record any
    /// `always` / `sometimes` assertions in `ledger`.
    fn check_invariants(&self, step: u64, ledger: &mut PropertyLedger);

    /// Update any service/counter-driven `sometimes` assertions after a tick.
    fn record_tick_assertions(&self, _ledger: &mut PropertyLedger) {}

    /// Deterministic compact digest of target state (used for determinism
    /// checks and replay verification).
    fn state_fingerprint(&self) -> String;
}
