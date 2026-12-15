//! Engine telemetry: the counters, gauges, and latencies the engine reports,
//! the [`MetricsSink`] that receives them, and exporters for Prometheus,
//! OpenTelemetry, and Workers Analytics Engine.
//!
//! The engine always counts into the [`EngineMetrics`] of its node, which
//! [`crate::engine::LtxDatabase::metrics`] returns. A sink set in
//! [`Telemetry`] receives every event as well. Events carry an enum, a number,
//! and a fixed set of labels, so reporting one allocates nothing.

use crate::cache::EngineMetrics;
use crate::ltx::PageKind;
use crate::store::AsyncObjectStore;
use crate::store::BoxFuture;
use crate::store::CasWriteOutcome;
use crate::store::ObjectMeta;
use crate::store::PutCondition;
use crate::store::StoreError;
use crate::store::StoredObjectOpt;
use crate::store::SyncObjectStore;
use serde::Deserialize;
use serde::Serialize;
use std::fmt;
use std::sync::Arc;
use std::sync::Mutex;

#[cfg(feature = "analytics-engine")]
pub mod analytics_engine;
#[cfg(feature = "otel")]
pub mod otel;
#[cfg(feature = "prometheus")]
pub mod prometheus;

/// Where a page read was served from.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CacheTier {
    /// The in-memory frame arena that `xFetch` borrows from.
    Tier1,
    /// The segment slab cache.
    Tier2,
    /// A range read from the object store.
    Origin,
}

impl CacheTier {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Tier1 => "tier1",
            Self::Tier2 => "tier2",
            Self::Origin => "origin",
        }
    }
}

fn page_kind_str(kind: PageKind) -> &'static str {
    match kind {
        PageKind::Header => "header",
        PageKind::Interior => "interior",
        PageKind::Leaf => "leaf",
    }
}

/// An object-store operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum StoreOp {
    Get,
    GetRange,
    Head,
    Put,
    Delete,
    List,
}

impl StoreOp {
    pub const ALL: [Self; 6] = [
        Self::Get,
        Self::GetRange,
        Self::Head,
        Self::Put,
        Self::Delete,
        Self::List,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Get => "get",
            Self::GetRange => "get_range",
            Self::Head => "head",
            Self::Put => "put",
            Self::Delete => "delete",
            Self::List => "list",
        }
    }
}

/// The labels of one event. Only [`Counter::PageReads`] sets a tier and page
/// kind, and only [`Counter::StoreRequests`] and [`Latency::StoreRequest`] set
/// an operation.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct Labels {
    pub tier: Option<CacheTier>,
    pub page_kind: Option<PageKind>,
    pub op: Option<StoreOp>,
}

impl Labels {
    pub const NONE: Self = Self {
        tier: None,
        page_kind: None,
        op: None,
    };

    pub const fn tier1(kind: PageKind) -> Self {
        Self {
            tier: Some(CacheTier::Tier1),
            page_kind: Some(kind),
            op: None,
        }
    }

    pub const fn tier(tier: CacheTier) -> Self {
        Self {
            tier: Some(tier),
            page_kind: None,
            op: None,
        }
    }

    pub const fn op(op: StoreOp) -> Self {
        Self {
            tier: None,
            page_kind: None,
            op: Some(op),
        }
    }

    /// Returns the name and value of each label that is set.
    pub fn pairs(self) -> impl Iterator<Item = (&'static str, &'static str)> {
        [
            self.tier.map(|t| ("tier", t.as_str())),
            self.page_kind.map(|k| ("page_kind", page_kind_str(k))),
            self.op.map(|op| ("op", op.as_str())),
        ]
        .into_iter()
        .flatten()
    }
}

const PAGE_READ_SERIES: [Labels; 5] = [
    Labels::tier1(PageKind::Header),
    Labels::tier1(PageKind::Interior),
    Labels::tier1(PageKind::Leaf),
    Labels::tier(CacheTier::Tier2),
    Labels::tier(CacheTier::Origin),
];

const STORE_REQUEST_SERIES: [Labels; 6] = [
    Labels::op(StoreOp::Get),
    Labels::op(StoreOp::GetRange),
    Labels::op(StoreOp::Head),
    Labels::op(StoreOp::Put),
    Labels::op(StoreOp::Delete),
    Labels::op(StoreOp::List),
];

/// A monotonic count.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Counter {
    /// Pages read, by tier, and by page kind in Tier 1. An origin read is one
    /// coalesced range request, not one page.
    PageReads,
    XfetchHits,
    XreadCopies,
    PrefetchBytesFetched,
    PrefetchBytesConsumed,
    BatchesFlushed,
    BatchTransactions,
    DirtyPagesIn,
    UniquePagesWritten,
    ManifestCasConflicts,
    LeaseAcquisitions,
    FencedDemotions,
    CompactionRuns,
    GcSweeps,
    GcDeletedSegments,
    ChecksumFailures,
    /// Requests that an [`InstrumentedStore`] sent, by operation.
    StoreRequests,
}

impl Counter {
    pub const ALL: [Self; 17] = [
        Self::PageReads,
        Self::XfetchHits,
        Self::XreadCopies,
        Self::PrefetchBytesFetched,
        Self::PrefetchBytesConsumed,
        Self::BatchesFlushed,
        Self::BatchTransactions,
        Self::DirtyPagesIn,
        Self::UniquePagesWritten,
        Self::ManifestCasConflicts,
        Self::LeaseAcquisitions,
        Self::FencedDemotions,
        Self::CompactionRuns,
        Self::GcSweeps,
        Self::GcDeletedSegments,
        Self::ChecksumFailures,
        Self::StoreRequests,
    ];

    /// The metric name, without a unit or `_total` suffix.
    pub fn name(self) -> &'static str {
        match self {
            Self::PageReads => "ltx_vfs_page_reads",
            Self::XfetchHits => "ltx_vfs_xfetch_hits",
            Self::XreadCopies => "ltx_vfs_xread_copies",
            Self::PrefetchBytesFetched => "ltx_vfs_prefetch_fetched_bytes",
            Self::PrefetchBytesConsumed => "ltx_vfs_prefetch_consumed_bytes",
            Self::BatchesFlushed => "ltx_sequencer_batches_flushed",
            Self::BatchTransactions => "ltx_sequencer_batch_transactions",
            Self::DirtyPagesIn => "ltx_sequencer_dirty_pages_in",
            Self::UniquePagesWritten => "ltx_sequencer_unique_pages_written",
            Self::ManifestCasConflicts => "ltx_sequencer_manifest_cas_conflicts",
            Self::LeaseAcquisitions => "ltx_leader_lease_acquisitions",
            Self::FencedDemotions => "ltx_leader_fenced_demotions",
            Self::CompactionRuns => "ltx_compaction_runs",
            Self::GcSweeps => "ltx_gc_sweeps",
            Self::GcDeletedSegments => "ltx_gc_deleted_segments",
            Self::ChecksumFailures => "ltx_checksum_failures",
            Self::StoreRequests => "ltx_store_requests",
        }
    }

    /// Returns the label sets that the engine reports this counter with.
    pub fn series(self) -> &'static [Labels] {
        match self {
            Self::PageReads => &PAGE_READ_SERIES,
            Self::StoreRequests => &STORE_REQUEST_SERIES,
            _ => &[Labels::NONE],
        }
    }

    pub fn help(self) -> &'static str {
        match self {
            Self::PageReads => "Pages read by the VFS, by cache tier; origin counts range requests",
            Self::XfetchHits => "Pages that xFetch lent from Tier 1 without a copy",
            Self::XreadCopies => "Pages that xRead copied into a SQLite buffer",
            Self::PrefetchBytesFetched => "Bytes fetched from the object store by range reads",
            Self::PrefetchBytesConsumed => "Bytes of cached pages handed to SQLite",
            Self::BatchesFlushed => "Group-commit batches committed",
            Self::BatchTransactions => "Transactions committed in group-commit batches",
            Self::DirtyPagesIn => "Dirty page writes received by the sequencer",
            Self::UniquePagesWritten => "Distinct pages written after coalescing",
            Self::ManifestCasConflicts => "Commits or compactions that lost a manifest CAS",
            Self::LeaseAcquisitions => "Writer leases acquired",
            Self::FencedDemotions => "Writes refused because a newer epoch fenced this node",
            Self::CompactionRuns => "Compactions committed",
            Self::GcSweeps => "Garbage-collection sweeps",
            Self::GcDeletedSegments => "Segments deleted by garbage collection",
            Self::ChecksumFailures => "Objects or frames that failed a checksum or decode",
            Self::StoreRequests => "Object-store requests, by operation",
        }
    }
}

/// A value that can go down.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Gauge {
    /// L0 segments in the manifest of the branch last committed or resolved.
    L0Segments,
}

impl Gauge {
    pub const ALL: [Self; 1] = [Self::L0Segments];

    pub fn name(self) -> &'static str {
        match self {
            Self::L0Segments => "ltx_compaction_l0_segments",
        }
    }

    pub fn help(self) -> &'static str {
        match self {
            Self::L0Segments => "L0 segments in the last manifest this node read or wrote",
        }
    }
}

/// A duration. The engine reports one only when [`Telemetry::clock`] is set.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Latency {
    /// From the start of a batch commit to the successful ref CAS.
    Commit,
    /// One coalesced Tier 3 range read.
    Tier3Fetch,
    /// One object-store request through an [`InstrumentedStore`].
    StoreRequest,
}

impl Latency {
    pub const ALL: [Self; 3] = [Self::Commit, Self::Tier3Fetch, Self::StoreRequest];

    /// The metric name, in seconds.
    pub fn name(self) -> &'static str {
        match self {
            Self::Commit => "ltx_commit_duration_seconds",
            Self::Tier3Fetch => "ltx_tier3_fetch_duration_seconds",
            Self::StoreRequest => "ltx_store_request_duration_seconds",
        }
    }

    pub fn help(self) -> &'static str {
        match self {
            Self::Commit => "Batch commit latency, from start to ref CAS",
            Self::Tier3Fetch => "Latency of one coalesced Tier 3 range read",
            Self::StoreRequest => "Latency of one object-store request",
        }
    }
}

/// Receives engine telemetry. The engine calls it with its lock held, on
/// SQLite's read path, so an implementation must not block.
pub trait MetricsSink: Send + Sync {
    fn add(&self, counter: Counter, labels: Labels, value: u64);
    fn set(&self, gauge: Gauge, value: u64);
    fn observe(&self, latency: Latency, labels: Labels, micros: u64);
}

/// A time source for latencies, in microseconds. The library never reads the
/// system clock itself, so a deterministic test can install a fake one.
pub trait Clock: Send + Sync {
    fn now_micros(&self) -> u64;
}

/// Optional telemetry hooks for a node. The default has neither, and costs
/// one branch per event.
#[derive(Clone, Default)]
pub struct Telemetry {
    pub sink: Option<Arc<dyn MetricsSink>>,
    pub clock: Option<Arc<dyn Clock>>,
}

impl Telemetry {
    pub fn with_sink(sink: Arc<dyn MetricsSink>) -> Self {
        Self {
            sink: Some(sink),
            clock: None,
        }
    }

    pub fn now_micros(&self) -> Option<u64> {
        self.clock.as_ref().map(|c| c.now_micros())
    }

    pub fn add(&self, counter: Counter, labels: Labels, value: u64) {
        if let Some(sink) = &self.sink {
            sink.add(counter, labels, value);
        }
    }

    pub fn observe_since(&self, latency: Latency, labels: Labels, started: Option<u64>) {
        if let (Some(sink), Some(started), Some(now)) = (&self.sink, started, self.now_micros()) {
            sink.observe(latency, labels, now.saturating_sub(started));
        }
    }
}

impl fmt::Debug for Telemetry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Telemetry")
            .field("sink", &self.sink.is_some())
            .field("clock", &self.clock.is_some())
            .finish()
    }
}

/// Upper bounds, in microseconds, of the [`LatencyHistogram`] buckets. One
/// more bucket counts everything above the last bound.
pub const LATENCY_BUCKETS_MICROS: [u64; 14] = [
    100, 250, 500, 1_000, 2_500, 5_000, 10_000, 25_000, 50_000, 100_000, 250_000, 500_000,
    1_000_000, 2_500_000,
];

/// A fixed-bucket latency histogram. `buckets[i]` counts observations at or
/// below `LATENCY_BUCKETS_MICROS[i]` and above the bound before it.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct LatencyHistogram {
    pub buckets: [u64; 15],
    pub count: u64,
    pub sum_micros: u64,
}

impl LatencyHistogram {
    pub fn record(&mut self, micros: u64) {
        let i = LATENCY_BUCKETS_MICROS.partition_point(|&bound| bound < micros);
        self.buckets[i] += 1;
        self.count += 1;
        self.sum_micros = self.sum_micros.saturating_add(micros);
    }

    /// Returns the upper bound of the bucket that holds quantile `q`, or
    /// `None` when the histogram is empty. The overflow bucket reports the
    /// last finite bound.
    pub fn quantile_micros(&self, q: f64) -> Option<u64> {
        if self.count == 0 {
            return None;
        }
        let rank = ((q.clamp(0.0, 1.0) * self.count as f64).ceil() as u64).max(1);
        let mut seen = 0;
        for (i, n) in self.buckets.iter().enumerate() {
            seen += n;
            if seen >= rank {
                return Some(LATENCY_BUCKETS_MICROS[i.min(LATENCY_BUCKETS_MICROS.len() - 1)]);
            }
        }
        LATENCY_BUCKETS_MICROS.last().copied()
    }

    /// Returns the observations recorded since `earlier`, a previous copy of
    /// this histogram.
    pub fn since(&self, earlier: &Self) -> Self {
        let mut buckets = [0; 15];
        for (i, b) in buckets.iter_mut().enumerate() {
            *b = self.buckets[i].saturating_sub(earlier.buckets[i]);
        }
        Self {
            buckets,
            count: self.count.saturating_sub(earlier.count),
            sum_micros: self.sum_micros.saturating_sub(earlier.sum_micros),
        }
    }
}

/// Object-store requests by operation.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct StoreRequestCounts {
    pub get: u64,
    pub get_range: u64,
    pub head: u64,
    pub put: u64,
    pub delete: u64,
    pub list: u64,
}

impl StoreRequestCounts {
    pub fn get_mut(&mut self, op: StoreOp) -> &mut u64 {
        match op {
            StoreOp::Get => &mut self.get,
            StoreOp::GetRange => &mut self.get_range,
            StoreOp::Head => &mut self.head,
            StoreOp::Put => &mut self.put,
            StoreOp::Delete => &mut self.delete,
            StoreOp::List => &mut self.list,
        }
    }

    pub fn by_op(&self, op: StoreOp) -> u64 {
        match op {
            StoreOp::Get => self.get,
            StoreOp::GetRange => self.get_range,
            StoreOp::Head => self.head,
            StoreOp::Put => self.put,
            StoreOp::Delete => self.delete,
            StoreOp::List => self.list,
        }
    }

    pub fn total(&self) -> u64 {
        StoreOp::ALL.iter().map(|&op| self.by_op(op)).sum()
    }
}

impl EngineMetrics {
    /// Returns the value of `counter` for one label set. Labels that the
    /// counter doesn't use are ignored.
    pub fn counter(&self, counter: Counter, labels: Labels) -> u64 {
        match counter {
            Counter::PageReads => {
                let tier1 =
                    self.vfs_reads_t1_header + self.vfs_reads_t1_interior + self.vfs_reads_t1_leaf;
                match (labels.tier, labels.page_kind) {
                    (Some(CacheTier::Tier1) | None, Some(PageKind::Header)) => {
                        self.vfs_reads_t1_header
                    }
                    (Some(CacheTier::Tier1) | None, Some(PageKind::Interior)) => {
                        self.vfs_reads_t1_interior
                    }
                    (Some(CacheTier::Tier1) | None, Some(PageKind::Leaf)) => self.vfs_reads_t1_leaf,
                    (Some(CacheTier::Tier1), None) => tier1,
                    (Some(CacheTier::Tier2), _) => self.vfs_reads_t2_warm,
                    (Some(CacheTier::Origin), _) => self.vfs_reads_t3_origin,
                    (None, None) => tier1 + self.vfs_reads_t2_warm + self.vfs_reads_t3_origin,
                }
            }
            Counter::XfetchHits => self.vfs_xfetch_hits,
            Counter::XreadCopies => self.vfs_xread_copies,
            Counter::PrefetchBytesFetched => self.vfs_prefetch_bytes_fetched,
            Counter::PrefetchBytesConsumed => self.vfs_prefetch_bytes_consumed,
            Counter::BatchesFlushed => self.sequencer_batches_flushed,
            Counter::BatchTransactions => self.sequencer_batch_tx_total,
            Counter::DirtyPagesIn => self.sequencer_dirty_pages_in,
            Counter::UniquePagesWritten => self.sequencer_unique_pages_written,
            Counter::ManifestCasConflicts => self.sequencer_manifest_cas_conflicts_total,
            Counter::LeaseAcquisitions => self.leader_lease_acquisitions_total,
            Counter::FencedDemotions => self.leader_fenced_demotions_total,
            Counter::CompactionRuns => self.compaction_runs_total,
            Counter::GcSweeps => self.gc_sweeps_total,
            Counter::GcDeletedSegments => self.gc_deleted_segments_total,
            Counter::ChecksumFailures => self.ltx_checksum_failures_total,
            Counter::StoreRequests => match labels.op {
                Some(op) => self.store_requests.by_op(op),
                None => self.store_requests.total(),
            },
        }
    }

    pub fn gauge(&self, gauge: Gauge) -> u64 {
        match gauge {
            Gauge::L0Segments => self.compaction_l0_segment_count,
        }
    }

    pub fn histogram(&self, latency: Latency) -> &LatencyHistogram {
        match latency {
            Latency::Commit => &self.commit_latency,
            Latency::Tier3Fetch => &self.tier3_fetch_latency,
            Latency::StoreRequest => &self.store_request_latency,
        }
    }

    pub fn add(&mut self, counter: Counter, labels: Labels, value: u64) {
        let field = match counter {
            Counter::PageReads => match (labels.tier, labels.page_kind) {
                (Some(CacheTier::Tier1) | None, Some(PageKind::Header)) => {
                    &mut self.vfs_reads_t1_header
                }
                (Some(CacheTier::Tier1) | None, Some(PageKind::Interior)) => {
                    &mut self.vfs_reads_t1_interior
                }
                (Some(CacheTier::Tier1) | None, _) => &mut self.vfs_reads_t1_leaf,
                (Some(CacheTier::Tier2), _) => &mut self.vfs_reads_t2_warm,
                (Some(CacheTier::Origin), _) => &mut self.vfs_reads_t3_origin,
            },
            Counter::XfetchHits => &mut self.vfs_xfetch_hits,
            Counter::XreadCopies => &mut self.vfs_xread_copies,
            Counter::PrefetchBytesFetched => &mut self.vfs_prefetch_bytes_fetched,
            Counter::PrefetchBytesConsumed => &mut self.vfs_prefetch_bytes_consumed,
            Counter::BatchesFlushed => &mut self.sequencer_batches_flushed,
            Counter::BatchTransactions => &mut self.sequencer_batch_tx_total,
            Counter::DirtyPagesIn => &mut self.sequencer_dirty_pages_in,
            Counter::UniquePagesWritten => &mut self.sequencer_unique_pages_written,
            Counter::ManifestCasConflicts => &mut self.sequencer_manifest_cas_conflicts_total,
            Counter::LeaseAcquisitions => &mut self.leader_lease_acquisitions_total,
            Counter::FencedDemotions => &mut self.leader_fenced_demotions_total,
            Counter::CompactionRuns => &mut self.compaction_runs_total,
            Counter::GcSweeps => &mut self.gc_sweeps_total,
            Counter::GcDeletedSegments => &mut self.gc_deleted_segments_total,
            Counter::ChecksumFailures => &mut self.ltx_checksum_failures_total,
            Counter::StoreRequests => match labels.op {
                Some(op) => self.store_requests.get_mut(op),
                None => return,
            },
        };
        *field += value;
    }

    pub fn set(&mut self, gauge: Gauge, value: u64) {
        match gauge {
            Gauge::L0Segments => self.compaction_l0_segment_count = value,
        }
    }

    pub fn observe(&mut self, latency: Latency, micros: u64) {
        match latency {
            Latency::Commit => self.commit_latency.record(micros),
            Latency::Tier3Fetch => self.tier3_fetch_latency.record(micros),
            Latency::StoreRequest => self.store_request_latency.record(micros),
        }
    }
}

/// Aggregates the events of any number of nodes and stores into one
/// [`EngineMetrics`], for example to export a process-wide total.
impl MetricsSink for Mutex<EngineMetrics> {
    fn add(&self, counter: Counter, labels: Labels, value: u64) {
        self.lock()
            .expect("metrics mutex")
            .add(counter, labels, value);
    }

    fn set(&self, gauge: Gauge, value: u64) {
        self.lock().expect("metrics mutex").set(gauge, value);
    }

    fn observe(&self, latency: Latency, _labels: Labels, micros: u64) {
        self.lock().expect("metrics mutex").observe(latency, micros);
    }
}

/// The metrics of one node: its own [`EngineMetrics`], plus the sink and
/// clock from [`Telemetry`].
#[derive(Debug, Default)]
pub struct NodeMetrics {
    local: EngineMetrics,
    telemetry: Telemetry,
}

impl NodeMetrics {
    pub fn new(telemetry: Telemetry) -> Self {
        Self {
            local: EngineMetrics::default(),
            telemetry,
        }
    }

    /// The counts this node recorded, whatever sink is set.
    pub fn local(&self) -> &EngineMetrics {
        &self.local
    }

    pub fn telemetry(&self) -> &Telemetry {
        &self.telemetry
    }

    pub fn set_telemetry(&mut self, telemetry: Telemetry) {
        self.telemetry = telemetry;
    }

    #[inline]
    pub fn add(&mut self, counter: Counter, labels: Labels, value: u64) {
        self.local.add(counter, labels, value);
        if let Some(sink) = &self.telemetry.sink {
            sink.add(counter, labels, value);
        }
    }

    #[inline]
    pub fn set(&mut self, gauge: Gauge, value: u64) {
        self.local.set(gauge, value);
        if let Some(sink) = &self.telemetry.sink {
            sink.set(gauge, value);
        }
    }

    /// Returns the clock reading to pass to [`Self::observe_since`], or
    /// `None` when no clock is set.
    #[inline]
    pub fn start_timer(&self) -> Option<u64> {
        self.telemetry.now_micros()
    }

    pub fn observe_since(&mut self, latency: Latency, labels: Labels, started: Option<u64>) {
        let (Some(started), Some(now)) = (started, self.telemetry.now_micros()) else {
            return;
        };
        let micros = now.saturating_sub(started);
        self.local.observe(latency, micros);
        if let Some(sink) = &self.telemetry.sink {
            sink.observe(latency, labels, micros);
        }
    }
}

/// Wraps an object store and reports each request to a [`MetricsSink`] as
/// [`Counter::StoreRequests`] and, with a clock, [`Latency::StoreRequest`].
pub struct InstrumentedStore<S: ?Sized> {
    telemetry: Telemetry,
    inner: Arc<S>,
}

impl<S: ?Sized> InstrumentedStore<S> {
    pub fn new(inner: Arc<S>, telemetry: Telemetry) -> Self {
        Self { telemetry, inner }
    }

    pub fn inner(&self) -> &Arc<S> {
        &self.inner
    }

    fn begin(&self, op: StoreOp) -> Option<u64> {
        self.telemetry
            .add(Counter::StoreRequests, Labels::op(op), 1);
        self.telemetry.now_micros()
    }

    fn end<T>(&self, op: StoreOp, started: Option<u64>, result: T) -> T {
        self.telemetry
            .observe_since(Latency::StoreRequest, Labels::op(op), started);
        result
    }
}

impl<S: SyncObjectStore + ?Sized> SyncObjectStore for InstrumentedStore<S> {
    fn get_with_meta(&self, key: &str) -> Result<StoredObjectOpt, StoreError> {
        let t = self.begin(StoreOp::Get);
        self.end(StoreOp::Get, t, self.inner.get_with_meta(key))
    }

    fn get_range(&self, key: &str, offset: u64, len: u64) -> Result<Option<Vec<u8>>, StoreError> {
        let t = self.begin(StoreOp::GetRange);
        self.end(StoreOp::GetRange, t, self.inner.get_range(key, offset, len))
    }

    fn head(&self, key: &str) -> Result<Option<ObjectMeta>, StoreError> {
        let t = self.begin(StoreOp::Head);
        self.end(StoreOp::Head, t, self.inner.head(key))
    }

    fn put_conditional(
        &self,
        key: &str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> Result<CasWriteOutcome, StoreError> {
        let t = self.begin(StoreOp::Put);
        let result = self.inner.put_conditional(key, data, condition, now_ms);
        self.end(StoreOp::Put, t, result)
    }

    fn delete(&self, key: &str) -> Result<(), StoreError> {
        let t = self.begin(StoreOp::Delete);
        self.end(StoreOp::Delete, t, self.inner.delete(key))
    }

    fn list_prefix(&self, prefix: &str) -> Result<Vec<ObjectMeta>, StoreError> {
        let t = self.begin(StoreOp::List);
        self.end(StoreOp::List, t, self.inner.list_prefix(prefix))
    }
}

impl<S: AsyncObjectStore + ?Sized> AsyncObjectStore for InstrumentedStore<S> {
    fn get_with_meta<'a>(
        &'a self,
        key: &'a str,
    ) -> BoxFuture<'a, Result<StoredObjectOpt, StoreError>> {
        Box::pin(async move {
            let t = self.begin(StoreOp::Get);
            let result = self.inner.get_with_meta(key).await;
            self.end(StoreOp::Get, t, result)
        })
    }

    fn get_range<'a>(
        &'a self,
        key: &'a str,
        offset: u64,
        len: u64,
    ) -> BoxFuture<'a, Result<Option<Vec<u8>>, StoreError>> {
        Box::pin(async move {
            let t = self.begin(StoreOp::GetRange);
            let result = self.inner.get_range(key, offset, len).await;
            self.end(StoreOp::GetRange, t, result)
        })
    }

    fn head<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<Option<ObjectMeta>, StoreError>> {
        Box::pin(async move {
            let t = self.begin(StoreOp::Head);
            let result = self.inner.head(key).await;
            self.end(StoreOp::Head, t, result)
        })
    }

    fn put_conditional<'a>(
        &'a self,
        key: &'a str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> BoxFuture<'a, Result<CasWriteOutcome, StoreError>> {
        Box::pin(async move {
            let t = self.begin(StoreOp::Put);
            let result = self
                .inner
                .put_conditional(key, data, condition, now_ms)
                .await;
            self.end(StoreOp::Put, t, result)
        })
    }

    fn delete<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<(), StoreError>> {
        Box::pin(async move {
            let t = self.begin(StoreOp::Delete);
            let result = self.inner.delete(key).await;
            self.end(StoreOp::Delete, t, result)
        })
    }

    fn list_prefix<'a>(
        &'a self,
        prefix: &'a str,
    ) -> BoxFuture<'a, Result<Vec<ObjectMeta>, StoreError>> {
        Box::pin(async move {
            let t = self.begin(StoreOp::List);
            let result = self.inner.list_prefix(prefix).await;
            self.end(StoreOp::List, t, result)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::LtxDatabase;
    use crate::sequencer::NodeConfig;
    use crate::store::poll_immediate;
    use crate::store::MemObjectStore;
    use crate::store::SyncAsAsyncStore;
    use std::sync::atomic::AtomicU64;
    use std::sync::atomic::Ordering;

    /// A clock that advances 7 microseconds on every reading.
    #[derive(Default)]
    struct StepClock(AtomicU64);

    impl Clock for StepClock {
        fn now_micros(&self) -> u64 {
            self.0.fetch_add(7, Ordering::Relaxed)
        }
    }

    #[test]
    fn histogram_buckets_and_quantiles() {
        let mut h = LatencyHistogram::default();
        assert_eq!(h.quantile_micros(0.5), None);
        for micros in [50, 100, 101, 900, 3_000_000] {
            h.record(micros);
        }
        assert_eq!(h.buckets[0], 2, "50 and 100 are at or below 100");
        assert_eq!(h.buckets[1], 1);
        assert_eq!(h.buckets[3], 1);
        assert_eq!(h.buckets[14], 1);
        assert_eq!(h.count, 5);
        assert_eq!(h.sum_micros, 3_001_151);
        assert_eq!(h.quantile_micros(0.5), Some(250));
        assert_eq!(h.quantile_micros(0.99), Some(2_500_000));

        let earlier = h.clone();
        h.record(400);
        let delta = h.since(&earlier);
        assert_eq!(delta.count, 1);
        assert_eq!(delta.buckets[2], 1);
        assert_eq!(delta.sum_micros, 400);
    }

    #[test]
    fn counter_round_trips_through_engine_metrics() {
        let mut m = EngineMetrics::default();
        for (i, &counter) in Counter::ALL.iter().enumerate() {
            let labels = match counter {
                Counter::PageReads => Labels::tier1(PageKind::Interior),
                Counter::StoreRequests => Labels::op(StoreOp::Head),
                _ => Labels::NONE,
            };
            m.add(counter, labels, i as u64 + 2);
            assert_eq!(m.counter(counter, labels), i as u64 + 2, "{counter:?}");
        }
        m.add(Counter::PageReads, Labels::tier(CacheTier::Origin), 3);
        assert_eq!(m.vfs_reads_t3_origin, 3);
        assert_eq!(m.counter(Counter::PageReads, Labels::NONE), 5);
        m.set(Gauge::L0Segments, 9);
        assert_eq!(m.gauge(Gauge::L0Segments), 9);
    }

    #[test]
    fn tier1_page_reads_without_a_kind_sum_every_kind() {
        let mut m = EngineMetrics::default();
        m.add(Counter::PageReads, Labels::tier1(PageKind::Header), 1);
        m.add(Counter::PageReads, Labels::tier1(PageKind::Interior), 2);
        m.add(Counter::PageReads, Labels::tier1(PageKind::Leaf), 4);
        m.add(Counter::PageReads, Labels::tier(CacheTier::Tier2), 8);
        let tier1 = Labels::tier(CacheTier::Tier1);
        assert_eq!(m.counter(Counter::PageReads, tier1), 7);
        let interior = Labels {
            page_kind: Some(PageKind::Interior),
            ..Labels::NONE
        };
        assert_eq!(m.counter(Counter::PageReads, interior), 2);
        assert_eq!(m.counter(Counter::PageReads, Labels::NONE), 15);
    }

    #[test]
    fn engine_reports_to_sink_and_keeps_local_counts() {
        let store = MemObjectStore::new();
        let adapter = SyncAsAsyncStore(&store);
        let sink = Arc::new(Mutex::new(EngineMetrics::default()));
        let cfg = NodeConfig {
            db_id: "sink".to_string(),
            telemetry: Telemetry {
                sink: Some(sink.clone()),
                clock: Some(Arc::new(StepClock::default())),
            },
            ..NodeConfig::default()
        };
        let mut db = LtxDatabase::new_sans_io("sink.db", cfg, 1_000);
        poll_immediate(db.execute_async(
            &adapter,
            Some("main"),
            None,
            "CREATE TABLE t (id INTEGER PRIMARY KEY, v TEXT); INSERT INTO t VALUES (1, 'a');",
            1_000,
        ))
        .unwrap();
        poll_immediate(db.execute_async(&adapter, Some("main"), None, "SELECT v FROM t", 1_000))
            .unwrap();

        let local = db.metrics();
        let shared = sink.lock().unwrap().clone();
        assert!(local.sequencer_batches_flushed > 0);
        assert!(local.leader_lease_acquisitions_total > 0);
        assert_eq!(local, shared, "the sink sees every event the node counts");
        assert_eq!(
            local.commit_latency.count, local.sequencer_batches_flushed,
            "one latency per committed batch"
        );
        assert!(local.commit_latency.sum_micros > 0);
    }

    #[test]
    fn engine_without_clock_records_no_latency() {
        let store = MemObjectStore::new();
        let adapter = SyncAsAsyncStore(&store);
        let mut db = LtxDatabase::new_sans_io("noclock.db", NodeConfig::default(), 1_000);
        poll_immediate(db.execute_async(
            &adapter,
            Some("main"),
            None,
            "CREATE TABLE t (id INTEGER PRIMARY KEY)",
            1_000,
        ))
        .unwrap();
        let m = db.metrics();
        assert!(m.sequencer_batches_flushed > 0);
        assert_eq!(m.commit_latency, LatencyHistogram::default());
    }

    #[test]
    fn set_telemetry_attaches_a_sink_to_an_open_database() {
        let store = MemObjectStore::new();
        let adapter = SyncAsAsyncStore(&store);
        let mut db = LtxDatabase::new_sans_io("late.db", NodeConfig::default(), 1_000);
        poll_immediate(db.execute_async(
            &adapter,
            Some("main"),
            None,
            "CREATE TABLE t (id INTEGER PRIMARY KEY)",
            1_000,
        ))
        .unwrap();
        let sink = Arc::new(Mutex::new(EngineMetrics::default()));
        db.set_telemetry(Telemetry::with_sink(sink.clone()));
        poll_immediate(db.execute_async(
            &adapter,
            Some("main"),
            None,
            "INSERT INTO t VALUES (1)",
            1_000,
        ))
        .unwrap();
        let shared = sink.lock().unwrap().clone();
        assert_eq!(shared.sequencer_batches_flushed, 1);
        assert_eq!(db.metrics().sequencer_batches_flushed, 2);
    }

    #[test]
    fn instrumented_store_counts_each_operation() {
        let sink = Arc::new(Mutex::new(EngineMetrics::default()));
        let store = InstrumentedStore::new(
            Arc::new(MemObjectStore::new()),
            Telemetry {
                sink: Some(sink.clone()),
                clock: Some(Arc::new(StepClock::default())),
            },
        );
        store
            .put_conditional("a", b"hello".to_vec(), PutCondition::Unconditional, 1)
            .unwrap();
        store.get_with_meta("a").unwrap();
        store.get_range("a", 1, 2).unwrap();
        store.head("a").unwrap();
        store.list_prefix("").unwrap();
        store.delete("a").unwrap();

        let m = sink.lock().unwrap().clone();
        for op in StoreOp::ALL {
            assert_eq!(m.store_requests.by_op(op), 1, "{op:?}");
        }
        assert_eq!(m.store_request_latency.count, 6);
        assert_eq!(m.store_request_latency.sum_micros, 6 * 7);
    }

    #[test]
    fn instrumented_async_store_counts_engine_requests() {
        let mem = MemObjectStore::new();
        let sink = Arc::new(Mutex::new(EngineMetrics::default()));
        let store = InstrumentedStore::new(
            Arc::new(SyncAsAsyncStore(&mem)),
            Telemetry::with_sink(sink.clone()),
        );
        let mut db = LtxDatabase::new_sans_io("async.db", NodeConfig::default(), 1_000);
        poll_immediate(db.execute_async(
            &store,
            Some("main"),
            None,
            "CREATE TABLE t (id INTEGER PRIMARY KEY)",
            1_000,
        ))
        .unwrap();
        let (gets, puts) = mem.op_counts();
        let m = sink.lock().unwrap().clone();
        assert!(m.store_requests.put > 0);
        assert_eq!(m.store_requests.put, puts);
        assert_eq!(m.store_requests.get + m.store_requests.get_range, gets);
    }
}
