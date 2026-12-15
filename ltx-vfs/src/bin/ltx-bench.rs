//! Benchmarks ltx-vfs against any store that `open_store_from_uri` opens, or
//! against a node's `/v1/query` endpoint, and checks the results against SLO
//! thresholds.

use clap::Parser;
use clap::ValueEnum;
use ltx_vfs::cache::EngineMetrics;
use ltx_vfs::cloud_store::open_store_from_uri;
use ltx_vfs::engine::EngineError;
use ltx_vfs::engine::LtxDatabase;
use ltx_vfs::engine::QueryResult;
use ltx_vfs::engine::SqlValue;
use ltx_vfs::engine::DEFAULT_GROUP_COMMIT_MAX_BYTES;
use ltx_vfs::metrics::Clock;
use ltx_vfs::metrics::Counter;
use ltx_vfs::metrics::Gauge;
use ltx_vfs::metrics::InstrumentedStore;
use ltx_vfs::metrics::Labels;
use ltx_vfs::metrics::NodeMetrics;
use ltx_vfs::metrics::StoreOp;
use ltx_vfs::metrics::StoreRequestCounts;
use ltx_vfs::metrics::Telemetry;
use ltx_vfs::protocol::ErrorResponse;
use ltx_vfs::protocol::QueryRequest;
use ltx_vfs::protocol::QueryResponse;
use ltx_vfs::protocol::MIN_TXID_HEADER;
use ltx_vfs::protocol::QUERY_PATH;
use ltx_vfs::protocol::TRACEPARENT_HEADER;
use ltx_vfs::protocol::TXID_HEADER;
use ltx_vfs::sequencer::NodeConfig;
use ltx_vfs::sequencer::SequencerError;
use ltx_vfs::store::poll_immediate;
use ltx_vfs::store::CasWriteOutcome;
use ltx_vfs::store::MemObjectStore;
use ltx_vfs::store::ObjectMeta;
use ltx_vfs::store::PutCondition;
use ltx_vfs::store::StoreError;
use ltx_vfs::store::StoredObjectOpt;
use ltx_vfs::store::SyncAsAsyncStore;
use ltx_vfs::store::SyncObjectStore;
use ltx_vfs::trace::SpanIds;
use serde::Deserialize;
use serde::Serialize;
use serde_json::Map;
use serde_json::Value;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::AtomicU64;
use std::sync::atomic::Ordering;
use std::sync::Arc;
use std::sync::Mutex;
use std::time::Duration;
use std::time::Instant;
use std::time::SystemTime;
use std::time::UNIX_EPOCH;

#[derive(Parser)]
#[command(
    name = "ltx-bench",
    about = "Benchmarks ltx-vfs group commit, cold and warm reads, and leader failover"
)]
struct Cli {
    /// Store URI (`memory://`, a directory, `gs://bucket[/prefix]`, or
    /// `s3://bucket[/prefix]`).
    #[arg(long, default_value = "memory://")]
    store: String,
    /// Latency to add to each store request.
    #[arg(long, value_enum, default_value_t = Profile::None)]
    latency: Profile,
    /// Scenarios to run.
    #[arg(
        long,
        value_enum,
        value_delimiter = ',',
        default_value = "tps,cold,fanout,failover,hotpath"
    )]
    scenarios: Vec<Scenario>,
    /// Seed for latency jitter, keys, and trace IDs.
    #[arg(long, default_value_t = 1)]
    seed: u64,
    /// Prefix of the database IDs this run writes. Defaults to the start time.
    #[arg(long)]
    run_id: Option<String>,
    /// Write transactions in the `tps` scenario.
    #[arg(long, default_value_t = 2_000)]
    txs: usize,
    /// Transactions per group commit.
    #[arg(long, default_value_t = 50)]
    batch_size: usize,
    /// Database size for the `cold` scenario, in MB.
    #[arg(long, default_value_t = 100)]
    db_mb: u64,
    /// Compact the `cold` scenario's database before the lookups.
    #[arg(long)]
    compact: bool,
    /// Cold point lookups, each on a new node.
    #[arg(long, default_value_t = 50)]
    cold_samples: usize,
    /// Reader threads in the `fanout` scenario.
    #[arg(long, default_value_t = 4)]
    readers: usize,
    /// Point lookups per reader.
    #[arg(long, default_value_t = 200)]
    reads_per_reader: usize,
    /// Writer lease TTL in the `failover` scenario.
    #[arg(long, default_value_t = 3_000)]
    lease_ttl_ms: i64,
    /// How often the standby retries the lease after the leader stops.
    #[arg(long, default_value_t = 250)]
    failover_poll_ms: i64,
    /// Queries per round in the `hotpath` scenario.
    #[arg(long, default_value_t = 200)]
    hotpath_queries: usize,
    /// Base URL of a node. Runs writes, lookups, and fan-out over `/v1/query`
    /// instead of opening the store.
    #[arg(long)]
    endpoint: Option<String>,
    /// Rows the remote mode writes before its lookups.
    #[arg(long, default_value_t = 1_000)]
    remote_rows: usize,
    /// File for the JSON results. Defaults to standard output.
    #[arg(long)]
    out: Option<PathBuf>,
    /// JSON file of SLO thresholds. The exit status is 1 when one fails.
    #[arg(long)]
    slo: Option<PathBuf>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum, Serialize)]
#[serde(rename_all = "lowercase")]
enum Profile {
    None,
    Gcs,
    S3,
    R2,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
enum Scenario {
    Tps,
    Cold,
    Fanout,
    Failover,
    Hotpath,
}

/// Per-request latency of one provider. These are rough same-region figures
/// for first-byte time, not measurements.
#[derive(Clone, Copy, Debug)]
struct LatencyProfile {
    get_ms: f64,
    head_ms: f64,
    put_ms: f64,
    delete_ms: f64,
    list_ms: f64,
    mb_per_sec: f64,
}

impl Profile {
    fn latency(self) -> Option<LatencyProfile> {
        match self {
            Self::None => None,
            Self::Gcs => Some(LatencyProfile {
                get_ms: 30.0,
                head_ms: 20.0,
                put_ms: 60.0,
                delete_ms: 30.0,
                list_ms: 40.0,
                mb_per_sec: 100.0,
            }),
            Self::S3 => Some(LatencyProfile {
                get_ms: 20.0,
                head_ms: 15.0,
                put_ms: 35.0,
                delete_ms: 20.0,
                list_ms: 30.0,
                mb_per_sec: 90.0,
            }),
            Self::R2 => Some(LatencyProfile {
                get_ms: 35.0,
                head_ms: 25.0,
                put_ms: 60.0,
                delete_ms: 35.0,
                list_ms: 50.0,
                mb_per_sec: 80.0,
            }),
        }
    }
}

/// Sleeps before each request for the profile's first-byte time plus the
/// transfer time, jittered by ±25%, with one request in 100 taking 5 times
/// as long.
struct LatencyStore {
    inner: Arc<dyn SyncObjectStore>,
    profile: Option<LatencyProfile>,
    enabled: AtomicBool,
    rng: Mutex<SpanIds>,
    injected_micros: AtomicU64,
}

impl LatencyStore {
    fn new(inner: Arc<dyn SyncObjectStore>, profile: Profile, seed: u64) -> Self {
        Self {
            inner,
            profile: profile.latency(),
            enabled: AtomicBool::new(true),
            rng: Mutex::new(SpanIds::new(seed)),
            injected_micros: AtomicU64::new(0),
        }
    }

    fn set_enabled(&self, enabled: bool) {
        self.enabled.store(enabled, Ordering::Relaxed);
    }

    fn delay(&self, pick: fn(&LatencyProfile) -> f64, bytes: usize) {
        let Some(p) = self.profile else {
            return;
        };
        if !self.enabled.load(Ordering::Relaxed) {
            return;
        }
        let r = u64::from_be_bytes(self.rng.lock().expect("rng mutex").span_id());
        let jitter = 0.75 + (r >> 11) as f64 / (1u64 << 53) as f64 * 0.5;
        let tail = if r.is_multiple_of(100) { 5.0 } else { 1.0 };
        let transfer_ms = bytes as f64 / (p.mb_per_sec * 1_000.0);
        let micros = ((pick(&p) * jitter * tail + transfer_ms) * 1_000.0) as u64;
        self.injected_micros.fetch_add(micros, Ordering::Relaxed);
        std::thread::sleep(Duration::from_micros(micros));
    }
}

impl SyncObjectStore for LatencyStore {
    fn get_with_meta(&self, key: &str) -> Result<StoredObjectOpt, StoreError> {
        let out = self.inner.get_with_meta(key)?;
        let len = out.as_ref().map_or(0, |o| o.0.len());
        self.delay(|p| p.get_ms, len);
        Ok(out)
    }

    fn get_range(&self, key: &str, offset: u64, len: u64) -> Result<Option<Vec<u8>>, StoreError> {
        self.delay(|p| p.get_ms, len as usize);
        self.inner.get_range(key, offset, len)
    }

    fn head(&self, key: &str) -> Result<Option<ObjectMeta>, StoreError> {
        self.delay(|p| p.head_ms, 0);
        self.inner.head(key)
    }

    fn put_conditional(
        &self,
        key: &str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> Result<CasWriteOutcome, StoreError> {
        self.delay(|p| p.put_ms, data.len());
        self.inner.put_conditional(key, data, condition, now_ms)
    }

    fn delete(&self, key: &str) -> Result<(), StoreError> {
        self.delay(|p| p.delete_ms, 0);
        self.inner.delete(key)
    }

    fn list_prefix(&self, prefix: &str) -> Result<Vec<ObjectMeta>, StoreError> {
        self.delay(|p| p.list_ms, 0);
        self.inner.list_prefix(prefix)
    }
}

struct WallClock(Instant);

impl Clock for WallClock {
    fn now_micros(&self) -> u64 {
        self.0.elapsed().as_micros() as u64
    }
}

type BenchStore = InstrumentedStore<LatencyStore>;

/// The store every local scenario shares, with request counts kept in
/// `requests`.
struct Harness {
    store: Arc<BenchStore>,
    requests: Arc<Mutex<EngineMetrics>>,
    run_id: String,
    seed: u64,
}

impl Harness {
    fn new(base: Arc<dyn SyncObjectStore>, profile: Profile, seed: u64, run_id: String) -> Self {
        let requests = Arc::new(Mutex::new(EngineMetrics::default()));
        let telemetry = Telemetry {
            sink: Some(requests.clone()),
            clock: Some(Arc::new(WallClock(Instant::now()))),
        };
        let latency = Arc::new(LatencyStore::new(base, profile, seed));
        Self {
            store: Arc::new(InstrumentedStore::new(latency, telemetry)),
            requests,
            run_id,
            seed,
        }
    }

    fn cfg(&self, scenario: &str, node: &str) -> NodeConfig {
        NodeConfig {
            node_id: node.to_string(),
            db_id: format!("{}-{scenario}", self.run_id),
            ..NodeConfig::default()
        }
    }

    fn counts(&self) -> StoreRequestCounts {
        self.requests
            .lock()
            .expect("request counts mutex")
            .store_requests
            .clone()
    }

    fn latency(&self) -> &LatencyStore {
        self.store.inner()
    }
}

fn requests_between(a: &StoreRequestCounts, b: &StoreRequestCounts) -> u64 {
    b.total() - a.total()
}

fn ms(d: Duration) -> f64 {
    d.as_secs_f64() * 1_000.0
}

/// Returns the nearest-rank quantile of `samples` in milliseconds.
fn quantile_ms(samples: &[Duration], q: f64) -> f64 {
    if samples.is_empty() {
        return 0.0;
    }
    let mut sorted = samples.to_vec();
    sorted.sort();
    let rank = ((q * sorted.len() as f64).ceil() as usize).clamp(1, sorted.len());
    ms(sorted[rank - 1])
}

fn mean_ms(samples: &[Duration]) -> f64 {
    if samples.is_empty() {
        return 0.0;
    }
    samples.iter().map(|d| ms(*d)).sum::<f64>() / samples.len() as f64
}

fn round3(v: f64) -> f64 {
    (v * 1_000.0).round() / 1_000.0
}

fn exec(
    db: &mut LtxDatabase,
    store: &BenchStore,
    sql: &str,
    now_ms: i64,
) -> Result<QueryResult, String> {
    poll_immediate(db.execute_async(&SyncAsAsyncStore(store), Some("main"), None, sql, now_ms))
        .map_err(|e| e.to_string())
}

const NOW_MS: i64 = 1_000_000;
const PAYLOAD_SQL: &str = "printf('%0900d', x)";

#[derive(Serialize)]
struct GroupCommit {
    txs: usize,
    batch_size: usize,
    batches: usize,
    seconds: f64,
    tps: f64,
    batch_p50_ms: f64,
    batch_p99_ms: f64,
    store_requests_per_batch: f64,
    puts_per_batch: f64,
}

fn run_tps(h: &Harness, txs: usize, batch_size: usize) -> Result<GroupCommit, String> {
    let mut db = LtxDatabase::new_sans_io("bench-tps.db", h.cfg("tps", "tps-leader"), NOW_MS);
    exec(
        &mut db,
        &h.store,
        "CREATE TABLE kv (k INTEGER PRIMARY KEY, v TEXT NOT NULL)",
        NOW_MS,
    )?;
    let before = h.counts();
    let chunk = batch_size.max(1);
    let mut batch_times = Vec::new();
    let started = Instant::now();
    let mut id = 1;
    while id <= txs {
        let end = (id + chunk - 1).min(txs);
        let stmts: Vec<String> = (id..=end)
            .map(|k| format!("INSERT INTO kv VALUES ({k}, 'payload-{k:08}')"))
            .collect();
        let t = Instant::now();
        poll_immediate(db.execute_group_commit_async(
            &SyncAsAsyncStore(&*h.store),
            "main",
            &stmts,
            DEFAULT_GROUP_COMMIT_MAX_BYTES,
            NOW_MS,
        ))
        .map_err(|e| e.to_string())?;
        batch_times.push(t.elapsed());
        id = end + 1;
    }
    let seconds = started.elapsed().as_secs_f64();
    let after = h.counts();
    let batches = batch_times.len().max(1);
    Ok(GroupCommit {
        txs,
        batch_size: chunk,
        batches: batch_times.len(),
        seconds: round3(seconds),
        tps: round3(txs as f64 / seconds),
        batch_p50_ms: round3(quantile_ms(&batch_times, 0.5)),
        batch_p99_ms: round3(quantile_ms(&batch_times, 0.99)),
        store_requests_per_batch: round3(requests_between(&before, &after) as f64 / batches as f64),
        puts_per_batch: round3(
            (after.by_op(StoreOp::Put) - before.by_op(StoreOp::Put)) as f64 / batches as f64,
        ),
    })
}

/// Writes about `mb` MB of 900-byte rows into `kv` with store latency off,
/// then compacts it when `compact` is set. Returns the row count, the seconds
/// it took, and the writer's L0 segment count afterward.
fn populate(
    h: &Harness,
    scenario: &str,
    mb: u64,
    compact: bool,
) -> Result<(u64, f64, u64), String> {
    let started = Instant::now();
    h.latency().set_enabled(false);
    let mut db = LtxDatabase::new_sans_io(
        format!("bench-{scenario}-writer.db"),
        h.cfg(scenario, &format!("{scenario}-writer")),
        NOW_MS,
    );
    let rows = (mb * 1_000_000 / 1_000).max(100);
    let result = (|| -> Result<(), String> {
        exec(
            &mut db,
            &h.store,
            "CREATE TABLE kv (k INTEGER PRIMARY KEY, v TEXT NOT NULL)",
            NOW_MS,
        )?;
        let chunk = 4_000;
        let mut start = 1;
        while start <= rows {
            let end = (start + chunk - 1).min(rows);
            exec(
                &mut db,
                &h.store,
                &format!(
                    "WITH RECURSIVE c(x) AS (SELECT {start} UNION ALL SELECT x + 1 FROM c \
                     WHERE x < {end}) INSERT INTO kv SELECT x, {PAYLOAD_SQL} FROM c"
                ),
                NOW_MS,
            )?;
            start = end + 1;
        }
        for _ in 0..if compact { 8 } else { 0 } {
            let compacted = poll_immediate(db.compact_branch_async(
                &SyncAsAsyncStore(&*h.store),
                "main",
                true,
                NOW_MS,
            ))
            .map_err(|e| e.to_string())?;
            if !compacted {
                break;
            }
        }
        Ok(())
    })();
    h.latency().set_enabled(true);
    result?;
    Ok((
        rows,
        started.elapsed().as_secs_f64(),
        db.metrics().gauge(Gauge::L0Segments),
    ))
}

#[derive(Serialize)]
struct ColdLookup {
    rows: u64,
    db_bytes: u64,
    populate_seconds: f64,
    compacted: bool,
    l0_segments: u64,
    samples: usize,
    p50_ms: f64,
    p99_ms: f64,
    mean_ms: f64,
    store_requests_p50: f64,
    store_requests_max: u64,
    get_range_per_lookup: f64,
}

fn run_cold(h: &Harness, mb: u64, compact: bool, samples: usize) -> Result<ColdLookup, String> {
    let (rows, populate_seconds, l0_segments) = populate(h, "cold", mb, compact)?;
    let mut ids = SpanIds::new(h.seed);
    let mut times = Vec::new();
    let mut requests = Vec::new();
    let mut ranges = 0;
    let mut db_bytes = 0;
    for i in 0..samples.max(1) {
        let key = u64::from_be_bytes(ids.span_id()) % rows + 1;
        let mut db = LtxDatabase::new_sans_io(
            format!("bench-cold-{i}.db"),
            h.cfg("cold", &format!("cold-reader-{i}")),
            NOW_MS,
        );
        let before = h.counts();
        let t = Instant::now();
        let r = exec(
            &mut db,
            &h.store,
            &format!("SELECT length(v) FROM kv WHERE k = {key}"),
            NOW_MS,
        )?;
        times.push(t.elapsed());
        let after = h.counts();
        if r.rows.len() != 1 {
            return Err(format!(
                "cold lookup of key {key} returned {} rows",
                r.rows.len()
            ));
        }
        requests.push(requests_between(&before, &after));
        ranges += after.by_op(StoreOp::GetRange) - before.by_op(StoreOp::GetRange);
        if i == 0 {
            h.latency().set_enabled(false);
            let size = exec(
                &mut db,
                &h.store,
                "SELECT page_count * page_size FROM pragma_page_count, pragma_page_size",
                NOW_MS,
            );
            h.latency().set_enabled(true);
            if let Some(Some(SqlValue::Integer(n))) = size?.rows.first().map(|row| row.first()) {
                db_bytes = *n as u64;
            }
        }
    }
    let mut sorted = requests.clone();
    sorted.sort();
    Ok(ColdLookup {
        rows,
        db_bytes,
        populate_seconds: round3(populate_seconds),
        compacted: compact,
        l0_segments,
        samples: times.len(),
        p50_ms: round3(quantile_ms(&times, 0.5)),
        p99_ms: round3(quantile_ms(&times, 0.99)),
        mean_ms: round3(mean_ms(&times)),
        store_requests_p50: sorted[(sorted.len() - 1) / 2] as f64,
        store_requests_max: *sorted.last().expect("at least one sample"),
        get_range_per_lookup: round3(ranges as f64 / times.len() as f64),
    })
}

#[derive(Serialize)]
struct Fanout {
    readers: usize,
    reads_per_reader: usize,
    seconds: f64,
    qps: f64,
    p50_ms: f64,
    p99_ms: f64,
    store_requests_per_read: f64,
}

fn run_fanout(h: &Harness, readers: usize, reads: usize) -> Result<Fanout, String> {
    let (rows, _, _) = populate(h, "fanout", 2, false)?;
    let readers = readers.max(1);
    let mut warm = Vec::new();
    for r in 0..readers {
        let mut db = LtxDatabase::new_sans_io(
            format!("bench-fanout-{r}.db"),
            h.cfg("fanout", &format!("fanout-reader-{r}")),
            NOW_MS,
        );
        h.latency().set_enabled(false);
        let res = exec(&mut db, &h.store, "SELECT count(length(v)) FROM kv", NOW_MS);
        h.latency().set_enabled(true);
        res?;
        warm.push(db);
    }
    let before = h.counts();
    let started = Instant::now();
    let samples: Vec<Result<Vec<Duration>, String>> = std::thread::scope(|scope| {
        let handles: Vec<_> = warm
            .into_iter()
            .enumerate()
            .map(|(r, mut db)| {
                let store = &h.store;
                let seed = h.seed.wrapping_add(r as u64 + 1);
                scope.spawn(move || {
                    let mut ids = SpanIds::new(seed);
                    let mut times = Vec::with_capacity(reads);
                    for _ in 0..reads {
                        let key = u64::from_be_bytes(ids.span_id()) % rows + 1;
                        let t = Instant::now();
                        exec(
                            &mut db,
                            store,
                            &format!("SELECT length(v) FROM kv WHERE k = {key}"),
                            NOW_MS,
                        )?;
                        times.push(t.elapsed());
                    }
                    Ok(times)
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|t| t.join().expect("reader thread"))
            .collect()
    });
    let seconds = started.elapsed().as_secs_f64();
    let after = h.counts();
    let mut times = Vec::new();
    for s in samples {
        times.extend(s?);
    }
    Ok(Fanout {
        readers,
        reads_per_reader: reads,
        seconds: round3(seconds),
        qps: round3(times.len() as f64 / seconds),
        p50_ms: round3(quantile_ms(&times, 0.5)),
        p99_ms: round3(quantile_ms(&times, 0.99)),
        store_requests_per_read: round3(
            requests_between(&before, &after) as f64 / times.len().max(1) as f64,
        ),
    })
}

#[derive(Serialize)]
struct Failover {
    lease_ttl_ms: i64,
    poll_ms: i64,
    attempts: u64,
    lease_wait_ms: i64,
    takeover_ms: f64,
    recovery_ms: f64,
    rows_visible: i64,
}

/// The leader commits and stops. A standby retries a write every `poll_ms`
/// of virtual time until the lease expires. Recovery is that virtual wait
/// plus the measured time of the write that takes over.
fn run_failover(h: &Harness, lease_ttl_ms: i64, poll_ms: i64) -> Result<Failover, String> {
    let cfg = |node: &str| NodeConfig {
        lease_ttl_ms,
        ..h.cfg("failover", node)
    };
    let crash_ms = NOW_MS;
    {
        let mut leader = LtxDatabase::new_sans_io("bench-failover-a.db", cfg("leader"), crash_ms);
        exec(
            &mut leader,
            &h.store,
            "CREATE TABLE kv (k INTEGER PRIMARY KEY, v TEXT); INSERT INTO kv VALUES (1, 'a')",
            crash_ms,
        )?;
    }
    let mut standby = LtxDatabase::new_sans_io("bench-failover-b.db", cfg("standby"), crash_ms);
    let mut attempts = 0;
    let mut now = crash_ms;
    let takeover = loop {
        now += poll_ms.max(1);
        attempts += 1;
        let t = Instant::now();
        match poll_immediate(standby.execute_async(
            &SyncAsAsyncStore(&*h.store),
            Some("main"),
            None,
            "INSERT INTO kv VALUES (2, 'b')",
            now,
        )) {
            Ok(_) => break t.elapsed(),
            Err(EngineError::Sequencer(SequencerError::LeaseHeldByOther { .. })) => {}
            Err(e) => return Err(format!("standby write failed: {e}")),
        }
        if now - crash_ms > lease_ttl_ms * 10 {
            return Err("standby never acquired the lease".to_string());
        }
    };
    let count = exec(&mut standby, &h.store, "SELECT count(*) FROM kv", now)?;
    let rows_visible = match count.rows.first().and_then(|r| r.first()) {
        Some(SqlValue::Integer(n)) => *n,
        _ => -1,
    };
    let lease_wait_ms = now - crash_ms;
    Ok(Failover {
        lease_ttl_ms,
        poll_ms,
        attempts,
        lease_wait_ms,
        takeover_ms: round3(ms(takeover)),
        recovery_ms: round3(lease_wait_ms as f64 + ms(takeover)),
        rows_visible,
    })
}

#[derive(Serialize)]
struct Hotpath {
    rows: usize,
    queries_per_round: usize,
    rounds: usize,
    tier1_reads_per_query: f64,
    no_sink_us_per_query: f64,
    counting_sink_us_per_query: f64,
    sink_overhead_pct: f64,
    add_ns_no_sink: f64,
    add_ns_counting_sink: f64,
}

/// Times a full-scan query served from Tier 1, alternating rounds between a
/// node with no sink and one whose sink counts every event, and times one
/// counter event on each.
fn run_hotpath(queries: usize) -> Result<Hotpath, String> {
    const ROWS: usize = 2_000;
    const ROUNDS: usize = 5;
    let store = MemObjectStore::new();
    let adapter = SyncAsAsyncStore(&store);
    let cfg = |node: &str| NodeConfig {
        node_id: node.to_string(),
        db_id: "hotpath".to_string(),
        ..NodeConfig::default()
    };
    let mut writer = LtxDatabase::new_sans_io("bench-hot-w.db", cfg("w"), NOW_MS);
    poll_immediate(writer.execute_async(
        &adapter,
        Some("main"),
        None,
        &format!(
            "CREATE TABLE kv (k INTEGER PRIMARY KEY, v TEXT NOT NULL); WITH RECURSIVE \
             c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c WHERE x < {ROWS}) \
             INSERT INTO kv SELECT x, printf('%0100d', x) FROM c"
        ),
        NOW_MS,
    ))
    .map_err(|e| e.to_string())?;
    let mut plain = LtxDatabase::new_sans_io("bench-hot-a.db", cfg("plain"), NOW_MS);
    let mut counted = LtxDatabase::new_sans_io("bench-hot-b.db", cfg("counted"), NOW_MS);
    counted.set_telemetry(Telemetry::with_sink(Arc::new(Mutex::new(
        EngineMetrics::default(),
    ))));
    let scan = "SELECT sum(length(v)) FROM kv";
    let run = |db: &mut LtxDatabase, n: usize| -> Result<Duration, String> {
        let t = Instant::now();
        for _ in 0..n {
            poll_immediate(db.execute_async(&adapter, Some("main"), None, scan, NOW_MS))
                .map_err(|e| e.to_string())?;
        }
        Ok(t.elapsed())
    };
    run(&mut plain, 20)?;
    run(&mut counted, 20)?;
    let reads_before = plain.metrics().counter(Counter::PageReads, Labels::NONE);
    let mut plain_rounds = Vec::new();
    let mut counted_rounds = Vec::new();
    for _ in 0..ROUNDS {
        plain_rounds.push(run(&mut plain, queries)?);
        counted_rounds.push(run(&mut counted, queries)?);
    }
    let reads = plain.metrics().counter(Counter::PageReads, Labels::NONE) - reads_before;
    let per_query =
        |rounds: &[Duration]| quantile_ms(rounds, 0.5) * 1_000.0 / queries.max(1) as f64;
    let plain_us = per_query(&plain_rounds);
    let counted_us = per_query(&counted_rounds);

    const EVENTS: u64 = 5_000_000;
    let time_adds = |metrics: &mut NodeMetrics| {
        let t = Instant::now();
        for i in 0..EVENTS {
            metrics.add(
                Counter::XfetchHits,
                Labels::NONE,
                std::hint::black_box(i & 1),
            );
        }
        std::hint::black_box(&metrics);
        t.elapsed().as_nanos() as f64 / EVENTS as f64
    };
    let add_plain = time_adds(&mut NodeMetrics::default());
    let add_counted = time_adds(&mut NodeMetrics::new(Telemetry::with_sink(Arc::new(
        Mutex::new(EngineMetrics::default()),
    ))));
    Ok(Hotpath {
        rows: ROWS,
        queries_per_round: queries,
        rounds: ROUNDS,
        tier1_reads_per_query: round3(reads as f64 / (queries * ROUNDS).max(1) as f64),
        no_sink_us_per_query: round3(plain_us),
        counting_sink_us_per_query: round3(counted_us),
        sink_overhead_pct: round3((counted_us / plain_us - 1.0) * 100.0),
        add_ns_no_sink: round3(add_plain),
        add_ns_counting_sink: round3(add_counted),
    })
}

/// A client of a node's `/v1/query` endpoint that reads its own writes and
/// starts a trace for each request.
struct Remote {
    agent: ureq::Agent,
    url: String,
    min_txid: AtomicU64,
    ids: Mutex<SpanIds>,
}

impl Remote {
    fn new(endpoint: &str, seed: u64) -> Self {
        Self {
            agent: ureq::AgentBuilder::new()
                .timeout(Duration::from_secs(30))
                .build(),
            url: format!("{}{QUERY_PATH}", endpoint.trim_end_matches('/')),
            min_txid: AtomicU64::new(0),
            ids: Mutex::new(SpanIds::new(seed)),
        }
    }

    fn query(&self, sql: &str) -> Result<QueryResponse, String> {
        let body = serde_json::to_string(&QueryRequest {
            sql: sql.to_string(),
            branch: None,
            idempotency_key: None,
        })
        .map_err(|e| e.to_string())?;
        let mut last = String::new();
        for attempt in 0..5 {
            let trace = self.ids.lock().expect("ids mutex").root();
            let resp = self
                .agent
                .post(&self.url)
                .set("content-type", "application/json")
                .set(TRACEPARENT_HEADER, &trace.to_string())
                .set(
                    MIN_TXID_HEADER,
                    &self.min_txid.load(Ordering::Relaxed).to_string(),
                )
                .send_string(&body);
            match resp {
                Ok(r) => {
                    let txid = r.header(TXID_HEADER).and_then(|v| v.parse().ok());
                    let text = r.into_string().map_err(|e| e.to_string())?;
                    let out: QueryResponse =
                        serde_json::from_str(&text).map_err(|e| e.to_string())?;
                    self.min_txid
                        .fetch_max(txid.unwrap_or(out.txid), Ordering::Relaxed);
                    return Ok(out);
                }
                Err(ureq::Error::Status(status, r)) => {
                    let text = r.into_string().unwrap_or_default();
                    let retry = serde_json::from_str::<ErrorResponse>(&text)
                        .map(|e| e.code.is_retryable())
                        .unwrap_or(status == 503);
                    last = format!("HTTP {status}: {text}");
                    if !retry {
                        break;
                    }
                }
                Err(e) => last = e.to_string(),
            }
            std::thread::sleep(Duration::from_millis(20 << attempt));
        }
        Err(last)
    }
}

#[derive(Serialize)]
struct Timed {
    count: usize,
    seconds: f64,
    per_second: f64,
    p50_ms: f64,
    p99_ms: f64,
}

impl Timed {
    fn new(times: &[Duration], seconds: f64) -> Self {
        Self {
            count: times.len(),
            seconds: round3(seconds),
            per_second: round3(times.len() as f64 / seconds),
            p50_ms: round3(quantile_ms(times, 0.5)),
            p99_ms: round3(quantile_ms(times, 0.99)),
        }
    }
}

fn timed<F: FnMut(usize) -> Result<(), String>>(n: usize, mut f: F) -> Result<Timed, String> {
    let started = Instant::now();
    let mut times = Vec::with_capacity(n);
    for i in 0..n {
        let t = Instant::now();
        f(i)?;
        times.push(t.elapsed());
    }
    Ok(Timed::new(&times, started.elapsed().as_secs_f64()))
}

fn run_remote(cli: &Cli, run_id: &str, report: &mut Map<String, Value>) -> Result<(), String> {
    let endpoint = cli
        .endpoint
        .as_deref()
        .expect("remote mode has an endpoint");
    let remote = Remote::new(endpoint, cli.seed);
    let table = format!(
        "bench_{}",
        run_id.replace(|c: char| !c.is_ascii_alphanumeric(), "_")
    );
    remote.query(&format!(
        "CREATE TABLE IF NOT EXISTS {table} (k INTEGER PRIMARY KEY, v TEXT NOT NULL)"
    ))?;
    let rows = cli.remote_rows.max(1);
    let mut skipped = Vec::new();
    for scenario in &cli.scenarios {
        match scenario {
            Scenario::Tps => {
                let writes = timed(cli.txs, |i| {
                    remote
                        .query(&format!(
                            "INSERT OR REPLACE INTO {table} VALUES ({}, 'w-{i}')",
                            rows + 1 + i
                        ))
                        .map(drop)
                })?;
                report.insert("remote_write".to_string(), json(&writes)?);
            }
            Scenario::Cold => {
                remote.query(&format!(
                    "WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c WHERE x < \
                     {rows}) INSERT OR REPLACE INTO {table} SELECT x, {PAYLOAD_SQL} FROM c"
                ))?;
                let mut ids = SpanIds::new(cli.seed);
                let lookups = timed(cli.cold_samples, |_| {
                    let key = u64::from_be_bytes(ids.span_id()) % rows as u64 + 1;
                    let r =
                        remote.query(&format!("SELECT length(v) FROM {table} WHERE k = {key}"))?;
                    if r.rows.len() == 1 {
                        Ok(())
                    } else {
                        Err(format!(
                            "lookup of key {key} returned {} rows",
                            r.rows.len()
                        ))
                    }
                })?;
                report.insert("remote_lookup".to_string(), json(&lookups)?);
            }
            Scenario::Fanout => {
                let started = Instant::now();
                let results: Vec<Result<Vec<Duration>, String>> = std::thread::scope(|scope| {
                    let handles: Vec<_> = (0..cli.readers.max(1))
                        .map(|r| {
                            let remote = &remote;
                            let table = &table;
                            scope.spawn(move || {
                                let mut times = Vec::new();
                                for i in 0..cli.reads_per_reader {
                                    let key = (r * 7919 + i) % rows + 1;
                                    let t = Instant::now();
                                    remote.query(&format!(
                                        "SELECT length(v) FROM {table} WHERE k = {key}"
                                    ))?;
                                    times.push(t.elapsed());
                                }
                                Ok(times)
                            })
                        })
                        .collect();
                    handles
                        .into_iter()
                        .map(|h| h.join().expect("reader thread"))
                        .collect()
                });
                let mut times = Vec::new();
                for r in results {
                    times.extend(r?);
                }
                let fanout = Timed::new(&times, started.elapsed().as_secs_f64());
                report.insert("remote_fanout".to_string(), json(&fanout)?);
            }
            Scenario::Failover | Scenario::Hotpath => skipped.push(format!("{scenario:?}")),
        }
    }
    if !skipped.is_empty() {
        report.insert(
            "remote_skipped".to_string(),
            Value::from(format!(
                "{} need the store, not an endpoint",
                skipped.join(", ").to_lowercase()
            )),
        );
    }
    Ok(())
}

fn json<T: Serialize>(v: &T) -> Result<Value, String> {
    serde_json::to_value(v).map_err(|e| e.to_string())
}

fn run_local(cli: &Cli, run_id: &str, report: &mut Map<String, Value>) -> Result<(), String> {
    let base = open_store_from_uri(&cli.store).map_err(|e| e.to_string())?;
    let h = Harness::new(base, cli.latency, cli.seed, run_id.to_string());
    for scenario in &cli.scenarios {
        let (key, value) = match scenario {
            Scenario::Tps => (
                "group_commit",
                json(&run_tps(&h, cli.txs, cli.batch_size)?)?,
            ),
            Scenario::Cold => (
                "cold_lookup",
                json(&run_cold(&h, cli.db_mb, cli.compact, cli.cold_samples)?)?,
            ),
            Scenario::Fanout => (
                "fanout",
                json(&run_fanout(&h, cli.readers, cli.reads_per_reader)?)?,
            ),
            Scenario::Failover => (
                "failover",
                json(&run_failover(&h, cli.lease_ttl_ms, cli.failover_poll_ms)?)?,
            ),
            Scenario::Hotpath => ("hotpath", json(&run_hotpath(cli.hotpath_queries)?)?),
        };
        report.insert(key.to_string(), value);
    }
    report.insert(
        "injected_latency_ms".to_string(),
        Value::from(round3(
            h.latency().injected_micros.load(Ordering::Relaxed) as f64 / 1_000.0,
        )),
    );
    Ok(())
}

/// Bounds on one result, named by a dotted path such as
/// `cold_lookup.p99_ms`.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Bound {
    min: Option<f64>,
    max: Option<f64>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SloFile {
    thresholds: BTreeMap<String, Bound>,
}

#[derive(Debug, Serialize)]
struct SloCheck {
    metric: String,
    value: Option<f64>,
    min: Option<f64>,
    max: Option<f64>,
    passed: bool,
}

/// Checks every threshold. A metric missing from the results fails.
fn check_slo(report: &Value, slo: &SloFile) -> Vec<SloCheck> {
    slo.thresholds
        .iter()
        .map(|(metric, bound)| {
            let value = metric
                .split('.')
                .try_fold(report, |v, part| v.get(part))
                .and_then(Value::as_f64);
            let passed = value.is_some_and(|v| {
                bound.min.is_none_or(|min| v >= min) && bound.max.is_none_or(|max| v <= max)
            });
            SloCheck {
                metric: metric.clone(),
                value,
                min: bound.min,
                max: bound.max,
                passed,
            }
        })
        .collect()
}

/// Runs the benchmark and returns whether every SLO passed.
fn run(cli: &Cli) -> Result<bool, String> {
    let run_id = cli.run_id.clone().unwrap_or_else(|| {
        let ms = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_millis())
            .unwrap_or_default();
        format!("bench-{ms}")
    });
    let slo: Option<SloFile> = match &cli.slo {
        Some(path) => {
            let text = std::fs::read_to_string(path)
                .map_err(|e| format!("reading {}: {e}", path.display()))?;
            Some(serde_json::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))?)
        }
        None => None,
    };

    let mut report = Map::new();
    let mut config = Map::new();
    config.insert("run_id".to_string(), Value::from(run_id.clone()));
    config.insert("seed".to_string(), Value::from(cli.seed));
    match &cli.endpoint {
        Some(endpoint) => {
            config.insert("endpoint".to_string(), Value::from(endpoint.clone()));
            report.insert("config".to_string(), Value::Object(config));
            run_remote(cli, &run_id, &mut report)?;
        }
        None => {
            config.insert("store".to_string(), Value::from(cli.store.clone()));
            config.insert("latency".to_string(), json(&cli.latency)?);
            report.insert("config".to_string(), Value::Object(config));
            run_local(cli, &run_id, &mut report)?;
        }
    }

    let mut passed = true;
    if let Some(slo) = &slo {
        let checks = check_slo(&Value::Object(report.clone()), slo);
        passed = checks.iter().all(|c| c.passed);
        for c in checks.iter().filter(|c| !c.passed) {
            eprintln!(
                "SLO failed: {} = {:?} (min {:?}, max {:?})",
                c.metric, c.value, c.min, c.max
            );
        }
        report.insert("slo".to_string(), json(&checks)?);
    }

    let text = serde_json::to_string_pretty(&Value::Object(report)).map_err(|e| e.to_string())?;
    match &cli.out {
        Some(path) => std::fs::write(path, text + "\n")
            .map_err(|e| format!("writing {}: {e}", path.display()))?,
        None => println!("{text}"),
    }
    Ok(passed)
}

fn main() -> ExitCode {
    let (cli, _ping) = whbiab::parse::<Cli>(env!("CARGO_PKG_VERSION"));
    match run(&cli) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ltx_vfs::protocol::ErrorCode;
    use std::io::BufRead;
    use std::io::BufReader;
    use std::io::Read;
    use std::io::Write;
    use std::net::TcpListener;

    fn cli(args: &[&str]) -> Cli {
        Cli::try_parse_from(std::iter::once("ltx-bench").chain(args.iter().copied()))
            .expect("valid flags")
    }

    fn smoke_args(out: &str) -> Vec<String> {
        [
            "--txs",
            "60",
            "--batch-size",
            "20",
            "--db-mb",
            "1",
            "--cold-samples",
            "4",
            "--readers",
            "2",
            "--reads-per-reader",
            "5",
            "--lease-ttl-ms",
            "1000",
            "--failover-poll-ms",
            "300",
            "--hotpath-queries",
            "5",
            "--out",
            out,
        ]
        .map(str::to_string)
        .to_vec()
    }

    #[test]
    fn every_scenario_runs_on_memory_and_fs_stores_with_latency() {
        let dir = tempfile::tempdir().unwrap();
        let slo_path = dir.path().join("slo.json");
        std::fs::write(
            &slo_path,
            r#"{"thresholds": {
                "group_commit.tps": {"min": 1},
                "cold_lookup.p99_ms": {"max": 60000},
                "cold_lookup.store_requests_p50": {"min": 1},
                "failover.rows_visible": {"min": 2, "max": 2},
                "failover.recovery_ms": {"min": 1000}
            }}"#,
        )
        .unwrap();
        let fs_root = dir.path().join("bucket");
        for (store, latency) in [("memory://", "s3"), (fs_root.to_str().unwrap(), "none")] {
            let out = dir.path().join("out.json");
            let mut args = smoke_args(out.to_str().unwrap());
            args.extend(
                ["--store", store, "--latency", latency, "--run-id", "smoke"].map(String::from),
            );
            args.extend(["--slo".to_string(), slo_path.to_str().unwrap().to_string()]);
            let refs: Vec<&str> = args.iter().map(String::as_str).collect();
            assert_eq!(run(&cli(&refs)), Ok(true), "store {store}");

            let report: Value =
                serde_json::from_str(&std::fs::read_to_string(&out).unwrap()).unwrap();
            assert_eq!(report["group_commit"]["batches"], 3);
            assert!(report["cold_lookup"]["rows"].as_u64().unwrap() >= 1_000);
            assert!(report["cold_lookup"]["db_bytes"].as_u64().unwrap() >= 900_000);
            assert!(report["fanout"]["qps"].as_f64().unwrap() > 0.0);
            assert_eq!(report["failover"]["lease_wait_ms"], 1_200);
            assert!(report["hotpath"]["tier1_reads_per_query"].as_f64().unwrap() > 1.0);
            assert_eq!(report["slo"].as_array().unwrap().len(), 5);
            let injected = report["injected_latency_ms"].as_f64().unwrap();
            assert_eq!(injected > 0.0, latency != "none");
        }
    }

    #[test]
    fn a_failed_threshold_or_missing_metric_fails_the_run() {
        let report = serde_json::json!({"group_commit": {"tps": 50.0}});
        let slo: SloFile = serde_json::from_str(
            r#"{"thresholds": {
                "group_commit.tps": {"min": 100},
                "fanout.qps": {"min": 1},
                "group_commit.tps ": {"max": 10}
            }}"#,
        )
        .unwrap();
        let checks = check_slo(&report, &slo);
        assert!(checks.iter().all(|c| !c.passed));
        let value = |m: &str| checks.iter().find(|c| c.metric == m).unwrap().value;
        assert_eq!(value("group_commit.tps"), Some(50.0));
        assert_eq!(value("fanout.qps"), None);

        let ok: SloFile =
            serde_json::from_str(r#"{"thresholds": {"group_commit.tps": {"min": 10, "max": 60}}}"#)
                .unwrap();
        assert!(check_slo(&report, &ok)[0].passed);
        assert!(serde_json::from_str::<SloFile>(r#"{"thresholds": {"a": {"mn": 1}}}"#).is_err());

        let dir = tempfile::tempdir().unwrap();
        let slo_path = dir.path().join("slo.json");
        std::fs::write(
            &slo_path,
            r#"{"thresholds": {"hotpath.rows": {"max": 10}}}"#,
        )
        .unwrap();
        let out = dir.path().join("out.json");
        let c = cli(&[
            "--scenarios",
            "hotpath",
            "--hotpath-queries",
            "2",
            "--slo",
            slo_path.to_str().unwrap(),
            "--out",
            out.to_str().unwrap(),
        ]);
        assert_eq!(run(&c), Ok(false));
    }

    #[test]
    fn latency_profiles_delay_requests() {
        let store = LatencyStore::new(Arc::new(MemObjectStore::new()), Profile::Gcs, 9);
        let t = Instant::now();
        store
            .put_conditional("k", vec![0; 10], PutCondition::Unconditional, 0)
            .unwrap();
        store.head("k").unwrap();
        assert!(t.elapsed() >= Duration::from_millis(30));
        store.set_enabled(false);
        let before = store.injected_micros.load(Ordering::Relaxed);
        store.get_with_meta("k").unwrap();
        assert_eq!(store.injected_micros.load(Ordering::Relaxed), before);
        assert_eq!(
            quantile_ms(&[Duration::from_millis(3), Duration::from_millis(1)], 0.5),
            1.0
        );
        assert_eq!(quantile_ms(&[], 0.5), 0.0);
    }

    /// Serves `/v1/query` from one database on a memory store, one connection
    /// at a time, and records the trace and min-txid headers it receives.
    fn serve(listener: TcpListener, headers: Arc<Mutex<Vec<(String, String)>>>) {
        let store = MemObjectStore::new();
        let cfg = NodeConfig {
            node_id: "test-node".to_string(),
            db_id: "remote".to_string(),
            ..NodeConfig::default()
        };
        let mut db = LtxDatabase::new_sans_io("bench-remote.db", cfg, NOW_MS);
        for stream in listener.incoming() {
            let mut stream = stream.unwrap();
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut line = String::new();
            reader.read_line(&mut line).unwrap();
            if line.starts_with("QUIT") {
                return;
            }
            assert!(line.starts_with(&format!("POST {QUERY_PATH} ")), "{line}");
            let mut len = 0;
            let mut trace = String::new();
            let mut min_txid = String::new();
            loop {
                let mut h = String::new();
                reader.read_line(&mut h).unwrap();
                let h = h.trim_end();
                if h.is_empty() {
                    break;
                }
                let (name, value) = h.split_once(':').unwrap();
                match name.to_ascii_lowercase().as_str() {
                    "content-length" => len = value.trim().parse().unwrap(),
                    TRACEPARENT_HEADER => trace = value.trim().to_string(),
                    MIN_TXID_HEADER => min_txid = value.trim().to_string(),
                    _ => {}
                }
            }
            headers.lock().unwrap().push((trace, min_txid.clone()));
            let mut body = vec![0; len];
            reader.read_exact(&mut body).unwrap();
            let req: QueryRequest = serde_json::from_slice(&body).unwrap();
            let min = min_txid.parse::<u64>().ok().filter(|v| *v > 0);
            let result = poll_immediate(db.execute_async(
                &SyncAsAsyncStore(&store),
                Some(req.branch()),
                min,
                &req.sql,
                NOW_MS,
            ));
            let (status, txid, json) = match result {
                Ok(r) => (
                    200,
                    r.tip_txid,
                    serde_json::to_string(&QueryResponse::from(r)).unwrap(),
                ),
                Err(e) => (
                    400,
                    0,
                    serde_json::to_string(&ErrorResponse {
                        code: ErrorCode::BadRequest,
                        message: e.to_string(),
                    })
                    .unwrap(),
                ),
            };
            write!(
                stream,
                "HTTP/1.1 {status} X\r\ncontent-type: application/json\r\n{TXID_HEADER}: {txid}\r\n\
                 content-length: {}\r\nconnection: close\r\n\r\n{json}",
                json.len()
            )
            .unwrap();
        }
    }

    #[test]
    fn remote_mode_speaks_the_query_protocol() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let headers = Arc::new(Mutex::new(Vec::new()));
        let server = {
            let headers = headers.clone();
            std::thread::spawn(move || serve(listener, headers))
        };
        let dir = tempfile::tempdir().unwrap();
        let out = dir.path().join("out.json");
        let endpoint = format!("http://{addr}");
        let c = cli(&[
            "--endpoint",
            &endpoint,
            "--txs",
            "5",
            "--remote-rows",
            "50",
            "--cold-samples",
            "5",
            "--readers",
            "2",
            "--reads-per-reader",
            "3",
            "--run-id",
            "r-1",
            "--out",
            out.to_str().unwrap(),
        ]);
        let result = run(&c);
        std::net::TcpStream::connect(addr)
            .unwrap()
            .write_all(b"QUIT\r\n")
            .unwrap();
        server.join().unwrap();
        assert_eq!(result, Ok(true));

        let report: Value = serde_json::from_str(&std::fs::read_to_string(&out).unwrap()).unwrap();
        assert_eq!(report["remote_write"]["count"], 5);
        assert_eq!(report["remote_lookup"]["count"], 5);
        assert_eq!(report["remote_fanout"]["count"], 6);
        assert_eq!(
            report["remote_skipped"],
            "failover, hotpath need the store, not an endpoint"
        );

        let headers = headers.lock().unwrap();
        assert_eq!(headers.len(), 1 + 5 + 1 + 5 + 6);
        let traces: Vec<_> = headers.iter().map(|(t, _)| t.clone()).collect();
        assert!(traces
            .iter()
            .all(|t| ltx_vfs::protocol::TraceContext::parse(t).is_some()));
        let min_txids: Vec<u64> = headers.iter().map(|(_, m)| m.parse().unwrap()).collect();
        assert_eq!(min_txids[0], 0);
        assert!(min_txids.windows(2).all(|w| w[0] <= w[1]));
        assert!(*min_txids.last().unwrap() > 0);
    }
}
