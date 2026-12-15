//! Converts two [`EngineMetrics`] snapshots into Workers Analytics Engine
//! data points. A Worker passes each [`DataPoint`], serialized as JSON, to
//! `writeDataPoint` on its Analytics Engine binding.
//!
//! Doubles are positional, so each kind of point has a fixed column list:
//! [`READ_DOUBLES`], [`WRITE_DOUBLES`], and [`LATENCY_DOUBLES`]. `blob1` names
//! the kind. Counters are the change since the previous snapshot, so a query
//! can `SUM()` them; the L0 gauge is its current value.

use crate::cache::EngineMetrics;
use crate::ltx::PageKind;
use crate::metrics::CacheTier;
use crate::metrics::Counter;
use crate::metrics::Gauge;
use crate::metrics::Labels;
use crate::metrics::Latency;
use crate::metrics::LatencyHistogram;
use crate::metrics::StoreOp;
use serde::Serialize;

/// Analytics Engine accepts up to 20 blobs and 20 doubles in a data point.
pub const MAX_BLOBS: usize = 20;
pub const MAX_DOUBLES: usize = 20;
/// Analytics Engine accepts one index of up to 96 bytes.
pub const MAX_INDEX_BYTES: usize = 96;

/// One `writeDataPoint` argument.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct DataPoint {
    pub indexes: Vec<String>,
    pub blobs: Vec<String>,
    pub doubles: Vec<f64>,
}

const READS: [(&str, Counter, Labels); 16] = [
    (
        "tier1_header_reads",
        Counter::PageReads,
        Labels::tier1(PageKind::Header),
    ),
    (
        "tier1_interior_reads",
        Counter::PageReads,
        Labels::tier1(PageKind::Interior),
    ),
    (
        "tier1_leaf_reads",
        Counter::PageReads,
        Labels::tier1(PageKind::Leaf),
    ),
    (
        "tier2_reads",
        Counter::PageReads,
        Labels::tier(CacheTier::Tier2),
    ),
    (
        "origin_range_reads",
        Counter::PageReads,
        Labels::tier(CacheTier::Origin),
    ),
    ("xfetch_hits", Counter::XfetchHits, Labels::NONE),
    ("xread_copies", Counter::XreadCopies, Labels::NONE),
    (
        "prefetch_fetched_bytes",
        Counter::PrefetchBytesFetched,
        Labels::NONE,
    ),
    (
        "prefetch_consumed_bytes",
        Counter::PrefetchBytesConsumed,
        Labels::NONE,
    ),
    ("checksum_failures", Counter::ChecksumFailures, Labels::NONE),
    (
        "store_get",
        Counter::StoreRequests,
        Labels::op(StoreOp::Get),
    ),
    (
        "store_get_range",
        Counter::StoreRequests,
        Labels::op(StoreOp::GetRange),
    ),
    (
        "store_head",
        Counter::StoreRequests,
        Labels::op(StoreOp::Head),
    ),
    (
        "store_put",
        Counter::StoreRequests,
        Labels::op(StoreOp::Put),
    ),
    (
        "store_delete",
        Counter::StoreRequests,
        Labels::op(StoreOp::Delete),
    ),
    (
        "store_list",
        Counter::StoreRequests,
        Labels::op(StoreOp::List),
    ),
];

const WRITES: [(&str, Counter); 10] = [
    ("batches", Counter::BatchesFlushed),
    ("batch_transactions", Counter::BatchTransactions),
    ("dirty_pages_in", Counter::DirtyPagesIn),
    ("unique_pages_written", Counter::UniquePagesWritten),
    ("manifest_cas_conflicts", Counter::ManifestCasConflicts),
    ("lease_acquisitions", Counter::LeaseAcquisitions),
    ("fenced_demotions", Counter::FencedDemotions),
    ("compaction_runs", Counter::CompactionRuns),
    ("gc_sweeps", Counter::GcSweeps),
    ("gc_deleted_segments", Counter::GcDeletedSegments),
];

/// Columns of a `reads` point, `double1` first.
pub const READ_DOUBLES: [&str; 16] = {
    let mut names = [""; 16];
    let mut i = 0;
    while i < READS.len() {
        names[i] = READS[i].0;
        i += 1;
    }
    names
};

/// Columns of a `writes` point: the counters in order, then the L0 gauge.
pub const WRITE_DOUBLES: [&str; 11] = {
    let mut names = ["l0_segments"; 11];
    let mut i = 0;
    while i < WRITES.len() {
        names[i] = WRITES[i].0;
        i += 1;
    }
    names
};

/// Columns of a `latency` point: for commits, Tier 3 range reads, and store
/// requests, the count, the total in milliseconds, and bucket estimates of the
/// median and 99th percentile in milliseconds.
pub const LATENCY_DOUBLES: [&str; 12] = [
    "commit_count",
    "commit_sum_ms",
    "commit_p50_ms",
    "commit_p99_ms",
    "tier3_fetch_count",
    "tier3_fetch_sum_ms",
    "tier3_fetch_p50_ms",
    "tier3_fetch_p99_ms",
    "store_request_count",
    "store_request_sum_ms",
    "store_request_p50_ms",
    "store_request_p99_ms",
];

/// Returns a `reads`, a `writes`, and a `latency` point for the change from
/// `previous` to `current`. Each point is indexed by `index`, cut to
/// [`MAX_INDEX_BYTES`], and carries `blobs` after the kind, cut to the 19
/// that fit.
pub fn data_points(
    previous: &EngineMetrics,
    current: &EngineMetrics,
    index: &str,
    blobs: &[&str],
) -> Vec<DataPoint> {
    let delta =
        |c: Counter, l: Labels| current.counter(c, l).saturating_sub(previous.counter(c, l)) as f64;
    let reads = READS.iter().map(|&(_, c, l)| delta(c, l)).collect();
    let mut writes: Vec<f64> = WRITES
        .iter()
        .map(|&(_, c)| delta(c, Labels::NONE))
        .collect();
    writes.push(current.gauge(Gauge::L0Segments) as f64);
    let mut latency = Vec::with_capacity(LATENCY_DOUBLES.len());
    for l in Latency::ALL {
        latency.extend(latency_doubles(
            &current.histogram(l).since(previous.histogram(l)),
        ));
    }

    let index = truncate_utf8(index, MAX_INDEX_BYTES);
    let point = |kind: &str, doubles: Vec<f64>| DataPoint {
        indexes: vec![index.to_string()],
        blobs: std::iter::once(kind)
            .chain(blobs.iter().copied())
            .take(MAX_BLOBS)
            .map(str::to_string)
            .collect(),
        doubles,
    };
    vec![
        point("reads", reads),
        point("writes", writes),
        point("latency", latency),
    ]
}

fn latency_doubles(h: &LatencyHistogram) -> [f64; 4] {
    let ms = |micros: Option<u64>| micros.unwrap_or(0) as f64 / 1000.0;
    [
        h.count as f64,
        h.sum_micros as f64 / 1000.0,
        ms(h.quantile_micros(0.5)),
        ms(h.quantile_micros(0.99)),
    ]
}

fn truncate_utf8(s: &str, max: usize) -> &str {
    if s.len() <= max {
        return s;
    }
    let mut end = max;
    while !s.is_char_boundary(end) {
        end -= 1;
    }
    &s[..end]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn points_fit_analytics_engine_limits() {
        let long_index = "é".repeat(60);
        let blobs: Vec<String> = (0..25).map(|i| format!("b{i}")).collect();
        let blob_refs: Vec<&str> = blobs.iter().map(String::as_str).collect();
        let points = data_points(
            &EngineMetrics::default(),
            &EngineMetrics::default(),
            &long_index,
            &blob_refs,
        );
        assert_eq!(points.len(), 3);
        let columns = [
            READ_DOUBLES.as_slice(),
            WRITE_DOUBLES.as_slice(),
            LATENCY_DOUBLES.as_slice(),
        ];
        for (p, names) in points.iter().zip(columns) {
            assert_eq!(p.indexes.len(), 1);
            assert_eq!(p.indexes[0].len(), 96, "48 two-byte characters");
            assert_eq!(p.blobs.len(), MAX_BLOBS);
            assert_eq!(p.blobs[1], "b0");
            assert!(p.doubles.len() <= MAX_DOUBLES);
            assert_eq!(p.doubles.len(), names.len());
        }
        assert_eq!(points[0].blobs[0], "reads");
        assert_eq!(points[1].blobs[0], "writes");
        assert_eq!(points[2].blobs[0], "latency");
        assert_eq!(truncate_utf8("aé", 2), "a");
    }

    #[test]
    fn doubles_are_deltas_in_column_order() {
        let mut before = EngineMetrics::default();
        before.add(Counter::XfetchHits, Labels::NONE, 10);
        before.add(Counter::BatchesFlushed, Labels::NONE, 4);
        before.observe(Latency::Commit, 2_000);
        let mut after = before.clone();
        after.add(Counter::XfetchHits, Labels::NONE, 5);
        after.add(Counter::PageReads, Labels::tier(CacheTier::Origin), 2);
        after.add(Counter::StoreRequests, Labels::op(StoreOp::Put), 3);
        after.add(Counter::BatchesFlushed, Labels::NONE, 1);
        after.set(Gauge::L0Segments, 6);
        after.observe(Latency::Commit, 40_000);
        after.observe(Latency::Commit, 40_000);

        let points = data_points(&before, &after, "db", &["node-1"]);
        let col = |names: &[&str], name: &str| names.iter().position(|n| *n == name).unwrap();
        let reads = &points[0].doubles;
        assert_eq!(reads[col(&READ_DOUBLES, "xfetch_hits")], 5.0);
        assert_eq!(reads[col(&READ_DOUBLES, "origin_range_reads")], 2.0);
        assert_eq!(reads[col(&READ_DOUBLES, "store_put")], 3.0);
        assert_eq!(reads.iter().sum::<f64>(), 10.0);
        let writes = &points[1].doubles;
        assert_eq!(writes[col(&WRITE_DOUBLES, "batches")], 1.0);
        assert_eq!(writes[col(&WRITE_DOUBLES, "l0_segments")], 6.0);
        let latency = &points[2].doubles;
        assert_eq!(latency[col(&LATENCY_DOUBLES, "commit_count")], 2.0);
        assert_eq!(latency[col(&LATENCY_DOUBLES, "commit_sum_ms")], 80.0);
        assert_eq!(latency[col(&LATENCY_DOUBLES, "commit_p50_ms")], 50.0);
        assert_eq!(latency[col(&LATENCY_DOUBLES, "tier3_fetch_count")], 0.0);
        assert_eq!(points[0].blobs, vec!["reads", "node-1"]);
        assert_eq!(points[0].indexes, vec!["db"]);
    }

    #[test]
    fn point_serializes_as_write_data_point_argument() {
        let point = DataPoint {
            indexes: vec!["db".to_string()],
            blobs: vec!["writes".to_string()],
            doubles: vec![1.0, 2.5],
        };
        assert_eq!(
            serde_json::to_string(&point).unwrap(),
            r#"{"indexes":["db"],"blobs":["writes"],"doubles":[1.0,2.5]}"#
        );
    }
}
