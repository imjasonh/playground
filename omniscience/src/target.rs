//! Target-agnostic interface for plugging any Wasm system under test into
//! `omniscience`'s deterministic multi-VM universe and multiverse explorer.

use crate::properties::PropertyLedger;
use crate::rng::DetRng;
use serde::{Deserialize, Serialize};

/// Generic VM-level fault-injection probabilities (all expressed per 1000).
/// Target-specific backend faults (e.g. R2/DO errors) live inside each
/// [`Target`] implementation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VmFaultConfig {
    /// Probability (per 1000) of killing an active Worker VM mid-operation.
    pub worker_crash_permille: u32,
    /// Probability (per 1000) of advancing the virtual clock by a large jump.
    pub clock_jump_permille: u32,
    /// Range `(min_ms, max_ms)` for large virtual clock jumps.
    pub clock_jump_range_ms: (i64, i64),
    /// Maximum per-worker clock skew `[-clock_skew_ms, +clock_skew_ms]`
    /// (models NTP/colo wall-clock drift between concurrent Workers).
    #[serde(default)]
    pub clock_skew_ms: i64,
    /// Probability (per 1000) of starving a Worker's fuel budget to simulate
    /// deterministic CPU-limit termination.
    pub fuel_kill_permille: u32,
    /// Maximum number of cleanly completed Worker VMs retained in a warm
    /// isolate pool for reuse across requests (exposes isolate-local cache
    /// staleness bugs).
    #[serde(default)]
    pub warm_isolate_pool: usize,
}

impl Default for VmFaultConfig {
    fn default() -> Self {
        Self {
            worker_crash_permille: 25,
            clock_jump_permille: 40,
            clock_jump_range_ms: (5_500, 150_000),
            clock_skew_ms: 3_000,
            fuel_kill_permille: 10,
            warm_isolate_pool: 3,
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
            warm_isolate_pool: 0,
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

/// A pluggable system under test (workload generator + simulated environment +
/// domain-specific invariants) driven by `omniscience`'s deterministic Wasm VM.
///
/// Implementing `Clone` allows [`crate::sim::Universe`] to capture and fork
/// complete full-universe snapshots at any scheduling step.
pub trait Target: Clone {
    /// Target-specific per-worker metadata (kept alongside each active Wasm VM
    /// and cloned into universe snapshots).
    type OpMeta: Clone;

    /// Generate the next deterministic operation payload (`Vec<u8>`) to send to
    /// a newly spawned Worker VM, plus its metadata and a short trace label.
    fn next_op(&mut self, rng: &mut DetRng, now_ms: i64) -> (Vec<u8>, Self::OpMeta, String);

    /// Observe that a new Worker VM is now active alongside `active_metas`
    /// (useful for recording concurrency `sometimes` assertions).
    fn on_spawn_active(&mut self, _active_metas: &[&Self::OpMeta], _ledger: &mut PropertyLedger) {}

    /// Execute one suspended hostcall from `worker_id` against the target's
    /// simulated environment (storage, network, DB, etc.).
    #[allow(clippy::too_many_arguments)]
    fn handle_req(
        &mut self,
        worker_id: u64,
        meta: &mut Self::OpMeta,
        req_bytes: &[u8],
        active_worker_ids: &[u64],
        rng: &mut DetRng,
        now_ms: i64,
        step: u64,
        ledger: &mut PropertyLedger,
    ) -> ReqHandled;

    /// Observe a Worker VM completing its operation with `result_bytes`.
    /// Returns a short trace line describing the outcome.
    fn on_complete(
        &mut self,
        worker_id: u64,
        meta: &Self::OpMeta,
        result_bytes: &[u8],
        step: u64,
        ledger: &mut PropertyLedger,
    ) -> String;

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
