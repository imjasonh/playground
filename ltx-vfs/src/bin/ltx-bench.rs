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
use serde_json::json;
use serde_json::Map;
use serde_json::Value;
use std::collections::BTreeMap;
use std::error::Error;
use std::io::Write;
use std::path::Path;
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

type BoxError = Box<dyn Error + Send + Sync>;

#[derive(Parser)]
#[command(
    name = "ltx-bench",
    about = "Benchmark ltx-vfs group commit, cold and warm reads, and leader failover"
)]
struct Cli {
    /// Store URI: `memory://`, a directory, `gs://bucket[/prefix]`, or
    /// `s3://bucket[/prefix]`.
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
    /// Prefix of the database IDs to write. Defaults to `bench-<start time>`.
    #[arg(long)]
    run_id: Option<String>,
    /// Write transactions in `tps`.
    #[arg(long, default_value_t = 2_000, value_parser = at_least_one)]
    txs: usize,
    /// Transactions per group commit in `tps`.
    #[arg(long, default_value_t = 50, value_parser = at_least_one)]
    batch_size: usize,
    /// Database size in `cold`, in MB.
    #[arg(long, default_value_t = 100)]
    db_mb: u64,
    /// Compact the `cold` database before the lookups.
    #[arg(long)]
    compact: bool,
    /// Lookups in `cold`, each on a new node.
    #[arg(long, default_value_t = 50, value_parser = at_least_one)]
    cold_samples: usize,
    /// Reader threads in `fanout`.
    #[arg(long, default_value_t = 4, value_parser = at_least_one)]
    readers: usize,
    /// Lookups per reader in `fanout`.
    #[arg(long, default_value_t = 200, value_parser = at_least_one)]
    reads_per_reader: usize,
    /// Writer lease TTL in `failover`.
    #[arg(long, default_value_t = 3_000, value_parser = clap::value_parser!(i64).range(1..))]
    lease_ttl_ms: i64,
    /// How often the standby retries the lease in `failover`.
    #[arg(long, default_value_t = 250, value_parser = clap::value_parser!(i64).range(1..))]
    failover_poll_ms: i64,
    /// Queries per round in `hotpath`.
    #[arg(long, default_value_t = 200, value_parser = at_least_one)]
    hotpath_queries: usize,
    /// Base URL of a node to send `tps`, `cold`, and `fanout` to over
    /// `/v1/query`, in place of `--store`.
    #[arg(long)]
    endpoint: Option<String>,
    /// File for the JSON results. Defaults to standard output.
    #[arg(long)]
    out: Option<PathBuf>,
    /// JSON file of SLO thresholds. The exit status is 1 when one fails.
    #[arg(long)]
    slo: Option<PathBuf>,
}

fn at_least_one(s: &str) -> Result<usize, String> {
    match s.parse() {
        Ok(0) => Err("must be at least 1".to_string()),
        Ok(n) => Ok(n),
        Err(e) => Err(e.to_string()),
    }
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
        let (get_ms, head_ms, put_ms, delete_ms, list_ms, mb_per_sec) = match self {
            Self::None => return None,
            Self::Gcs => (30.0, 20.0, 60.0, 30.0, 40.0, 100.0),
            Self::S3 => (20.0, 15.0, 35.0, 20.0, 30.0, 90.0),
            Self::R2 => (35.0, 25.0, 60.0, 35.0, 50.0, 80.0),
        };
        Some(LatencyProfile {
            get_ms,
            head_ms,
            put_ms,
            delete_ms,
            list_ms,
            mb_per_sec,
        })
    }
}

const SEED: u64 = 1;
const NOW_MS: i64 = 1_000_000;
const PAYLOAD_SQL: &str = "printf('%0900d', x)";
const CREATE_KV: &str = "CREATE TABLE kv (k INTEGER PRIMARY KEY, v TEXT NOT NULL)";
const REMOTE_ROWS: usize = 1_000;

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
    fn new(inner: Arc<dyn SyncObjectStore>, profile: Profile) -> Self {
        Self {
            inner,
            profile: profile.latency(),
            enabled: AtomicBool::new(true),
            rng: Mutex::new(SpanIds::new(SEED)),
            injected_micros: AtomicU64::new(0),
        }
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
        self.delay(|p| p.get_ms, out.as_ref().map_or(0, |o| o.0.len()));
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
}

impl Harness {
    fn new(base: Arc<dyn SyncObjectStore>, profile: Profile, run_id: String) -> Self {
        let requests = Arc::new(Mutex::new(EngineMetrics::default()));
        let telemetry = Telemetry {
            sink: Some(requests.clone()),
            clock: Some(Arc::new(WallClock(Instant::now()))),
        };
        let latency = Arc::new(LatencyStore::new(base, profile));
        Self {
            store: Arc::new(InstrumentedStore::new(latency, telemetry)),
            requests,
            run_id,
        }
    }

    fn cfg(&self, scenario: &str, node: &str) -> NodeConfig {
        NodeConfig {
            node_id: node.to_string(),
            db_id: format!("{}-{scenario}", self.run_id),
            ..NodeConfig::default()
        }
    }

    fn open(&self, scenario: &str, node: &str) -> LtxDatabase {
        LtxDatabase::new_sans_io(format!("bench-{node}.db"), self.cfg(scenario, node), NOW_MS)
    }

    fn exec(&self, db: &mut LtxDatabase, sql: &str) -> Result<QueryResult, EngineError> {
        exec(db, &*self.store, sql, NOW_MS)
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

    /// Runs `f` with no injected latency, for setup that isn't measured.
    fn without_latency<T>(&self, f: impl FnOnce() -> T) -> T {
        self.latency().enabled.store(false, Ordering::Relaxed);
        let out = f();
        self.latency().enabled.store(true, Ordering::Relaxed);
        out
    }
}

fn ms(d: Duration) -> f64 {
    d.as_secs_f64() * 1_000.0
}

fn round3(v: f64) -> f64 {
    (v * 1_000.0).round() / 1_000.0
}

/// Returns the nearest-rank `q` quantile of `samples`, or the default value
/// when there are none.
fn quantile<T: Copy + Ord + Default>(samples: &[T], q: f64) -> T {
    if samples.is_empty() {
        return T::default();
    }
    let mut sorted = samples.to_vec();
    sorted.sort();
    let rank = ((q * sorted.len() as f64).ceil() as usize).clamp(1, sorted.len());
    sorted[rank - 1]
}

fn quantile_ms(samples: &[Duration], q: f64) -> f64 {
    round3(ms(quantile(samples, q)))
}

fn per(n: u64, count: usize) -> f64 {
    round3(n as f64 / count as f64)
}

fn random_key(ids: &mut SpanIds, rows: u64) -> u64 {
    u64::from_be_bytes(ids.span_id()) % rows + 1
}

/// Returns `uri` without the user and password that a URL can carry, so
/// that they stay out of the report and error messages.
fn redact(uri: &str) -> String {
    let Ok(mut url) = url::Url::parse(uri) else {
        return uri.to_string();
    };
    if url.username().is_empty() && url.password().is_none() {
        return uri.to_string();
    }
    url.set_username("").expect("a URL with a user has a host");
    url.set_password(None)
        .expect("a URL with a user has a host");
    url.to_string()
}

fn json(v: &impl Serialize) -> Value {
    serde_json::to_value(v).expect("results serialize to JSON")
}

fn exec<S: SyncObjectStore + ?Sized>(
    db: &mut LtxDatabase,
    store: &S,
    sql: &str,
    now_ms: i64,
) -> Result<QueryResult, EngineError> {
    poll_immediate(db.execute_async(&SyncAsAsyncStore(store), Some("main"), None, sql, now_ms))
}

fn first_integer(r: &QueryResult) -> Option<i64> {
    match r.rows.first()?.first()? {
        SqlValue::Integer(n) => Some(*n),
        _ => None,
    }
}

/// Times each of `n` calls to `f`.
fn time_each(
    n: usize,
    mut f: impl FnMut(usize) -> Result<(), BoxError>,
) -> Result<Vec<Duration>, BoxError> {
    let mut times = Vec::with_capacity(n);
    for i in 0..n {
        let t = Instant::now();
        f(i)?;
        times.push(t.elapsed());
    }
    Ok(times)
}

/// Runs `f` on one thread for each state, and returns every thread's samples
/// and the seconds until the last one finished.
fn in_parallel<T: Send>(
    states: Vec<T>,
    f: impl Fn(usize, T) -> Result<Vec<Duration>, BoxError> + Sync,
) -> Result<(Vec<Duration>, f64), BoxError> {
    let started = Instant::now();
    let results: Vec<_> = std::thread::scope(|scope| {
        let handles: Vec<_> = states
            .into_iter()
            .enumerate()
            .map(|(i, state)| {
                let f = &f;
                scope.spawn(move || f(i, state))
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("reader thread"))
            .collect()
    });
    let seconds = started.elapsed().as_secs_f64();
    let mut times = Vec::new();
    for r in results {
        times.extend(r?);
    }
    Ok((times, seconds))
}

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

fn run_tps(h: &Harness, txs: usize, batch_size: usize) -> Result<GroupCommit, BoxError> {
    let mut db = h.open("tps", "tps-leader");
    h.exec(&mut db, CREATE_KV)?;
    let keys: Vec<usize> = (1..=txs).collect();
    let batches: Vec<Vec<String>> = keys
        .chunks(batch_size)
        .map(|chunk| {
            chunk
                .iter()
                .map(|k| format!("INSERT INTO kv VALUES ({k}, 'payload-{k:08}')"))
                .collect()
        })
        .collect();
    let before = h.counts();
    let started = Instant::now();
    let batch_times = time_each(batches.len(), |b| {
        poll_immediate(db.execute_group_commit_async(
            &SyncAsAsyncStore(&*h.store),
            "main",
            &batches[b],
            DEFAULT_GROUP_COMMIT_MAX_BYTES,
            NOW_MS,
        ))?;
        Ok(())
    })?;
    let seconds = started.elapsed().as_secs_f64();
    let after = h.counts();
    let batches = batch_times.len();
    Ok(GroupCommit {
        txs,
        batch_size,
        batches,
        seconds: round3(seconds),
        tps: round3(txs as f64 / seconds),
        batch_p50_ms: quantile_ms(&batch_times, 0.5),
        batch_p99_ms: quantile_ms(&batch_times, 0.99),
        store_requests_per_batch: per(after.total() - before.total(), batches),
        puts_per_batch: per(
            after.by_op(StoreOp::Put) - before.by_op(StoreOp::Put),
            batches,
        ),
    })
}

/// Writes about `mb` MB of 900-byte rows into `kv` with no injected latency,
/// and compacts them when `compact` is set. Returns the row count, the
/// seconds it took, and the writer's L0 segment count afterward.
fn populate(
    h: &Harness,
    scenario: &str,
    mb: u64,
    compact: bool,
) -> Result<(u64, f64, u64), BoxError> {
    const CHUNK: u64 = 4_000;
    let started = Instant::now();
    let mut db = h.open(scenario, &format!("{scenario}-writer"));
    let rows = (mb * 1_000).max(100);
    h.without_latency(|| -> Result<(), BoxError> {
        h.exec(&mut db, CREATE_KV)?;
        for start in (1..=rows).step_by(CHUNK as usize) {
            let end = (start + CHUNK - 1).min(rows);
            let sql = format!(
                "WITH RECURSIVE c(x) AS (SELECT {start} UNION ALL SELECT x + 1 FROM c \
                 WHERE x < {end}) INSERT INTO kv SELECT x, {PAYLOAD_SQL} FROM c"
            );
            h.exec(&mut db, &sql)?;
        }
        for _ in 0..if compact { 8 } else { 0 } {
            let adapter = SyncAsAsyncStore(&*h.store);
            if !poll_immediate(db.compact_branch_async(&adapter, "main", true, NOW_MS))? {
                break;
            }
        }
        Ok(())
    })?;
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

fn run_cold(h: &Harness, mb: u64, compact: bool, samples: usize) -> Result<ColdLookup, BoxError> {
    let (rows, populate_seconds, l0_segments) = populate(h, "cold", mb, compact)?;
    let mut ids = SpanIds::new(SEED);
    let mut times = Vec::new();
    let mut requests = Vec::new();
    let mut ranges = 0;
    let mut db_bytes = 0;
    for i in 0..samples {
        let key = random_key(&mut ids, rows);
        let mut db = h.open("cold", &format!("cold-reader-{i}"));
        let sql = format!("SELECT length(v) FROM kv WHERE k = {key}");
        let before = h.counts();
        let t = Instant::now();
        let r = h.exec(&mut db, &sql)?;
        times.push(t.elapsed());
        let after = h.counts();
        if r.rows.len() != 1 {
            return Err(format!("cold lookup of key {key} returned {} rows", r.rows.len()).into());
        }
        requests.push(after.total() - before.total());
        ranges += after.by_op(StoreOp::GetRange) - before.by_op(StoreOp::GetRange);
        if i == 0 {
            let sql = "SELECT page_count * page_size FROM pragma_page_count, pragma_page_size";
            let size = h.without_latency(|| h.exec(&mut db, sql))?;
            db_bytes = first_integer(&size).unwrap_or_default() as u64;
        }
    }
    let total_ms: f64 = times.iter().copied().map(ms).sum();
    Ok(ColdLookup {
        rows,
        db_bytes,
        populate_seconds: round3(populate_seconds),
        compacted: compact,
        l0_segments,
        samples: times.len(),
        p50_ms: quantile_ms(&times, 0.5),
        p99_ms: quantile_ms(&times, 0.99),
        mean_ms: round3(total_ms / times.len() as f64),
        store_requests_p50: quantile(&requests, 0.5) as f64,
        store_requests_max: quantile(&requests, 1.0),
        get_range_per_lookup: per(ranges, times.len()),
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

fn run_fanout(h: &Harness, readers: usize, reads: usize) -> Result<Fanout, BoxError> {
    let (rows, _, _) = populate(h, "fanout", 2, false)?;
    let mut warm = Vec::new();
    for r in 0..readers {
        let mut db = h.open("fanout", &format!("fanout-reader-{r}"));
        h.without_latency(|| h.exec(&mut db, "SELECT count(length(v)) FROM kv"))?;
        warm.push(db);
    }
    let before = h.counts();
    let (times, seconds) = in_parallel(warm, |r, mut db| {
        let mut ids = SpanIds::new(SEED.wrapping_add(r as u64 + 1));
        time_each(reads, |_| {
            let key = random_key(&mut ids, rows);
            let sql = format!("SELECT length(v) FROM kv WHERE k = {key}");
            h.exec(&mut db, &sql)?;
            Ok(())
        })
    })?;
    let after = h.counts();
    Ok(Fanout {
        readers,
        reads_per_reader: reads,
        seconds: round3(seconds),
        qps: round3(times.len() as f64 / seconds),
        p50_ms: quantile_ms(&times, 0.5),
        p99_ms: quantile_ms(&times, 0.99),
        store_requests_per_read: per(after.total() - before.total(), times.len()),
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
fn run_failover(h: &Harness, lease_ttl_ms: i64, poll_ms: i64) -> Result<Failover, BoxError> {
    let cfg = |node: &str| NodeConfig {
        lease_ttl_ms,
        ..h.cfg("failover", node)
    };
    let crash_ms = NOW_MS;
    let mut leader = LtxDatabase::new_sans_io("bench-failover-a.db", cfg("leader"), crash_ms);
    exec(
        &mut leader,
        &*h.store,
        "CREATE TABLE kv (k INTEGER PRIMARY KEY, v TEXT); INSERT INTO kv VALUES (1, 'a')",
        crash_ms,
    )?;
    drop(leader);
    let mut standby = LtxDatabase::new_sans_io("bench-failover-b.db", cfg("standby"), crash_ms);
    let mut attempts = 0;
    let mut now = crash_ms;
    let takeover = loop {
        now += poll_ms;
        attempts += 1;
        let t = Instant::now();
        match exec(
            &mut standby,
            &*h.store,
            "INSERT INTO kv VALUES (2, 'b')",
            now,
        ) {
            Ok(_) => break t.elapsed(),
            Err(EngineError::Sequencer(SequencerError::LeaseHeldByOther { .. })) => {}
            Err(e) => return Err(format!("standby write failed: {e}").into()),
        }
        if now - crash_ms > lease_ttl_ms * 10 {
            return Err("standby never acquired the lease".into());
        }
    };
    let count = exec(&mut standby, &*h.store, "SELECT count(*) FROM kv", now)?;
    let lease_wait_ms = now - crash_ms;
    Ok(Failover {
        lease_ttl_ms,
        poll_ms,
        attempts,
        lease_wait_ms,
        takeover_ms: round3(ms(takeover)),
        recovery_ms: round3(lease_wait_ms as f64 + ms(takeover)),
        rows_visible: first_integer(&count).unwrap_or(-1),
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
fn run_hotpath(queries: usize) -> Result<Hotpath, BoxError> {
    const ROWS: usize = 2_000;
    const ROUNDS: usize = 5;
    const EVENTS: u64 = 5_000_000;
    let store = MemObjectStore::new();
    let cfg = |node: &str| NodeConfig {
        node_id: node.to_string(),
        db_id: "hotpath".to_string(),
        ..NodeConfig::default()
    };
    let counting_sink = || Telemetry::with_sink(Arc::new(Mutex::new(EngineMetrics::default())));
    let mut writer = LtxDatabase::new_sans_io("bench-hot-w.db", cfg("w"), NOW_MS);
    exec(
        &mut writer,
        &store,
        &format!(
            "CREATE TABLE kv (k INTEGER PRIMARY KEY, v TEXT NOT NULL); WITH RECURSIVE \
             c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c WHERE x < {ROWS}) \
             INSERT INTO kv SELECT x, printf('%0100d', x) FROM c"
        ),
        NOW_MS,
    )?;
    let mut plain = LtxDatabase::new_sans_io("bench-hot-a.db", cfg("plain"), NOW_MS);
    let mut counted = LtxDatabase::new_sans_io("bench-hot-b.db", cfg("counted"), NOW_MS);
    counted.set_telemetry(counting_sink());
    let run = |db: &mut LtxDatabase, n: usize| -> Result<Duration, BoxError> {
        let t = Instant::now();
        for _ in 0..n {
            exec(db, &store, "SELECT sum(length(v)) FROM kv", NOW_MS)?;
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
    let per_query = |rounds: &[Duration]| ms(quantile(rounds, 0.5)) * 1_000.0 / queries as f64;
    let plain_us = per_query(&plain_rounds);
    let counted_us = per_query(&counted_rounds);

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
    Ok(Hotpath {
        rows: ROWS,
        queries_per_round: queries,
        rounds: ROUNDS,
        tier1_reads_per_query: per(reads, queries * ROUNDS),
        no_sink_us_per_query: round3(plain_us),
        counting_sink_us_per_query: round3(counted_us),
        sink_overhead_pct: round3((counted_us / plain_us - 1.0) * 100.0),
        add_ns_no_sink: round3(time_adds(&mut NodeMetrics::default())),
        add_ns_counting_sink: round3(time_adds(&mut NodeMetrics::new(counting_sink()))),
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
    fn new(endpoint: &str) -> Self {
        Self {
            agent: ureq::AgentBuilder::new()
                .timeout(Duration::from_secs(30))
                .build(),
            url: format!("{}{QUERY_PATH}", endpoint.trim_end_matches('/')),
            min_txid: AtomicU64::new(0),
            ids: Mutex::new(SpanIds::new(SEED)),
        }
    }

    /// Sends `sql`, retrying up to 4 times with backoff when the node says
    /// the error is retryable or the request didn't reach it.
    fn query(&self, sql: &str) -> Result<QueryResponse, BoxError> {
        let body = serde_json::to_string(&QueryRequest {
            sql: sql.to_string(),
            branch: None,
        })?;
        let mut last = String::new();
        for attempt in 0..5 {
            if attempt > 0 {
                std::thread::sleep(Duration::from_millis(10 << attempt));
            }
            let trace = self.ids.lock().expect("ids mutex").root();
            let min_txid = self.min_txid.load(Ordering::Relaxed);
            let resp = self
                .agent
                .post(&self.url)
                .set("content-type", "application/json")
                .set(TRACEPARENT_HEADER, &trace.to_string())
                .set(MIN_TXID_HEADER, &min_txid.to_string())
                .send_string(&body);
            match resp {
                Ok(r) => {
                    let txid = r.header(TXID_HEADER).and_then(|v| v.parse().ok());
                    let out: QueryResponse = serde_json::from_str(&r.into_string()?)?;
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
                Err(ureq::Error::Transport(t)) => {
                    last = t.to_string();
                    if let Some(url) = t.url() {
                        last = last.replace(url.as_str(), &redact(url.as_str()));
                    }
                }
            }
        }
        Err(last.into())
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
            p50_ms: quantile_ms(times, 0.5),
            p99_ms: quantile_ms(times, 0.99),
        }
    }

    fn measure(n: usize, f: impl FnMut(usize) -> Result<(), BoxError>) -> Result<Self, BoxError> {
        let started = Instant::now();
        let times = time_each(n, f)?;
        Ok(Self::new(&times, started.elapsed().as_secs_f64()))
    }
}

fn run_remote(
    cli: &Cli,
    endpoint: &str,
    run_id: &str,
    report: &mut Map<String, Value>,
) -> Result<(), BoxError> {
    let remote = Remote::new(endpoint);
    let table = format!(
        "bench_{}",
        run_id.replace(|c: char| !c.is_ascii_alphanumeric(), "_")
    );
    remote.query(&format!(
        "CREATE TABLE IF NOT EXISTS {table} (k INTEGER PRIMARY KEY, v TEXT NOT NULL)"
    ))?;
    if cli.scenarios.contains(&Scenario::Cold) || cli.scenarios.contains(&Scenario::Fanout) {
        remote.query(&format!(
            "WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c WHERE x < \
             {REMOTE_ROWS}) INSERT OR REPLACE INTO {table} SELECT x, {PAYLOAD_SQL} FROM c"
        ))?;
    }
    let lookup = |key: usize| -> Result<(), BoxError> {
        let r = remote.query(&format!("SELECT length(v) FROM {table} WHERE k = {key}"))?;
        if r.rows.len() != 1 {
            return Err(format!("lookup of key {key} returned {} rows", r.rows.len()).into());
        }
        Ok(())
    };
    let mut skipped = Vec::new();
    for scenario in &cli.scenarios {
        let (key, value) = match scenario {
            Scenario::Tps => {
                let writes = Timed::measure(cli.txs, |i| {
                    let k = REMOTE_ROWS + 1 + i;
                    remote.query(&format!(
                        "INSERT OR REPLACE INTO {table} VALUES ({k}, 'w-{i}')"
                    ))?;
                    Ok(())
                })?;
                ("remote_write", json(&writes))
            }
            Scenario::Cold => {
                let mut ids = SpanIds::new(SEED);
                let lookups = Timed::measure(cli.cold_samples, |_| {
                    lookup(random_key(&mut ids, REMOTE_ROWS as u64) as usize)
                })?;
                ("remote_lookup", json(&lookups))
            }
            Scenario::Fanout => {
                let readers = (0..cli.readers).collect();
                let (times, seconds) = in_parallel(readers, |r, _| {
                    time_each(cli.reads_per_reader, |i| {
                        lookup((r * 7919 + i) % REMOTE_ROWS + 1)
                    })
                })?;
                ("remote_fanout", json(&Timed::new(&times, seconds)))
            }
            Scenario::Failover | Scenario::Hotpath => {
                skipped.push(
                    scenario
                        .to_possible_value()
                        .expect("every scenario has a name")
                        .get_name()
                        .to_string(),
                );
                continue;
            }
        };
        report.insert(key.to_string(), value);
    }
    if !skipped.is_empty() {
        report.insert(
            "remote_skipped".to_string(),
            Value::from(format!(
                "{} need the store, not an endpoint",
                skipped.join(", ")
            )),
        );
    }
    Ok(())
}

fn run_local(cli: &Cli, run_id: &str, report: &mut Map<String, Value>) -> Result<(), BoxError> {
    let h = Harness::new(
        open_store_from_uri(&cli.store)?,
        cli.latency,
        run_id.to_string(),
    );
    for scenario in &cli.scenarios {
        let (key, value) = match scenario {
            Scenario::Tps => ("group_commit", json(&run_tps(&h, cli.txs, cli.batch_size)?)),
            Scenario::Cold => (
                "cold_lookup",
                json(&run_cold(&h, cli.db_mb, cli.compact, cli.cold_samples)?),
            ),
            Scenario::Fanout => (
                "fanout",
                json(&run_fanout(&h, cli.readers, cli.reads_per_reader)?),
            ),
            Scenario::Failover => (
                "failover",
                json(&run_failover(&h, cli.lease_ttl_ms, cli.failover_poll_ms)?),
            ),
            Scenario::Hotpath => ("hotpath", json(&run_hotpath(cli.hotpath_queries)?)),
        };
        report.insert(key.to_string(), value);
    }
    let injected_micros = h.latency().injected_micros.load(Ordering::Relaxed);
    report.insert(
        "injected_latency_ms".to_string(),
        Value::from(round3(injected_micros as f64 / 1_000.0)),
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

impl SloFile {
    fn read(path: &Path) -> Result<Self, BoxError> {
        let text = std::fs::read_to_string(path)
            .map_err(|e| format!("reading {}: {e}", path.display()))?;
        Ok(serde_json::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))?)
    }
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

/// Runs the benchmark, writes the report to `--out` or `stdout`, and returns
/// whether every SLO passed.
fn run(cli: &Cli, stdout: &mut dyn Write) -> Result<bool, BoxError> {
    let run_id = cli.run_id.clone().unwrap_or_else(|| {
        let ms = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock is after 1970")
            .as_millis();
        format!("bench-{ms}")
    });
    let slo = cli.slo.as_deref().map(SloFile::read).transpose()?;

    let mut report = Map::new();
    match &cli.endpoint {
        Some(endpoint) => {
            report.insert(
                "config".to_string(),
                json!({"run_id": run_id, "endpoint": redact(endpoint)}),
            );
            run_remote(cli, endpoint, &run_id, &mut report)?;
        }
        None => {
            report.insert(
                "config".to_string(),
                json!({"run_id": run_id, "store": redact(&cli.store), "latency": cli.latency}),
            );
            run_local(cli, &run_id, &mut report)?;
        }
    }

    let mut passed = true;
    if let Some(slo) = &slo {
        let checks = check_slo(&Value::Object(report.clone()), slo);
        for c in checks.iter().filter(|c| !c.passed) {
            passed = false;
            eprintln!(
                "SLO failed: {} = {:?} (min {:?}, max {:?})",
                c.metric, c.value, c.min, c.max
            );
        }
        report.insert("slo".to_string(), json(&checks));
    }

    let text = serde_json::to_string_pretty(&report)? + "\n";
    match &cli.out {
        Some(path) => {
            std::fs::write(path, text).map_err(|e| format!("writing {}: {e}", path.display()))?
        }
        None => stdout.write_all(text.as_bytes())?,
    }
    Ok(passed)
}

fn main() -> ExitCode {
    let (cli, _ping) = whbiab::parse::<Cli>(env!("CARGO_PKG_VERSION"));
    match run(&cli, &mut std::io::stdout().lock()) {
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
    use std::net::TcpListener;

    fn cli(args: &[&str]) -> Cli {
        Cli::try_parse_from(std::iter::once("ltx-bench").chain(args.iter().copied()))
            .expect("valid flags")
    }

    fn run_ok(c: &Cli) -> bool {
        run(c, &mut std::io::sink()).unwrap()
    }

    fn read_report(path: &Path) -> Value {
        serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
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
        let out = dir.path().join("out.json");
        let fs_root = dir.path().join("bucket");
        for (store, latency) in [("memory://", "s3"), (fs_root.to_str().unwrap(), "none")] {
            let c = cli(&[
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
                "--store",
                store,
                "--latency",
                latency,
                "--run-id",
                "smoke",
                "--slo",
                slo_path.to_str().unwrap(),
                "--out",
                out.to_str().unwrap(),
            ]);
            assert!(run_ok(&c), "store {store}");

            let report = read_report(&out);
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
        let mut stdout = Vec::new();
        let c = cli(&[
            "--scenarios",
            "hotpath",
            "--hotpath-queries",
            "2",
            "--slo",
            slo_path.to_str().unwrap(),
        ]);
        assert!(!run(&c, &mut stdout).unwrap());
        let report: Value = serde_json::from_slice(&stdout).unwrap();
        assert_eq!(report["slo"][0]["passed"], false);
    }

    #[test]
    fn endpoint_credentials_stay_out_of_the_report_and_errors() {
        assert_eq!(redact("http://u:p@host:8080/x"), "http://host:8080/x");
        assert_eq!(redact("https://token@host"), "https://host/");
        assert_eq!(redact("http://host:8080"), "http://host:8080");
        assert_eq!(redact("memory://"), "memory://");
        assert_eq!(redact("/tmp/bucket"), "/tmp/bucket");

        let closed = TcpListener::bind("127.0.0.1:0")
            .unwrap()
            .local_addr()
            .unwrap();
        let err = Remote::new(&format!("http://bench:secret@{closed}"))
            .query("SELECT 1")
            .unwrap_err()
            .to_string();
        assert!(err.contains(&closed.to_string()), "{err}");
        assert!(!err.contains("secret"), "{err}");
    }

    #[test]
    fn zero_counts_are_rejected() {
        for flag in [
            "--txs",
            "--batch-size",
            "--cold-samples",
            "--readers",
            "--reads-per-reader",
            "--hotpath-queries",
            "--lease-ttl-ms",
            "--failover-poll-ms",
        ] {
            let err = Cli::try_parse_from(["ltx-bench", flag, "0"])
                .err()
                .unwrap_or_else(|| panic!("{flag} 0 parsed"));
            assert_eq!(
                err.kind(),
                clap::error::ErrorKind::ValueValidation,
                "{flag}"
            );
        }
        assert_eq!(cli(&["--readers", "1"]).readers, 1);
    }

    #[test]
    fn latency_profiles_delay_requests() {
        let store = LatencyStore::new(Arc::new(MemObjectStore::new()), Profile::Gcs);
        let t = Instant::now();
        store
            .put_conditional("k", vec![0; 10], PutCondition::Unconditional, 0)
            .unwrap();
        store.head("k").unwrap();
        assert!(t.elapsed() >= Duration::from_millis(30));
        store.enabled.store(false, Ordering::Relaxed);
        let before = store.injected_micros.load(Ordering::Relaxed);
        store.get_with_meta("k").unwrap();
        assert_eq!(store.injected_micros.load(Ordering::Relaxed), before);
    }

    #[test]
    fn quantiles_use_the_nearest_rank() {
        assert_eq!(quantile(&[3, 1], 0.5), 1);
        assert_eq!(quantile(&[3, 1, 2, 4], 0.5), 2);
        assert_eq!(quantile(&[3, 1, 2, 4], 0.99), 4);
        assert_eq!(quantile::<u64>(&[], 0.5), 0);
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
        let endpoint = format!("http://bench:secret@{addr}");
        let c = cli(&[
            "--endpoint",
            &endpoint,
            "--txs",
            "5",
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
        let result = run(&c, &mut std::io::sink());
        let fanout_out = dir.path().join("fanout.json");
        let fanout_only = cli(&[
            "--endpoint",
            &endpoint,
            "--scenarios",
            "fanout",
            "--readers",
            "1",
            "--reads-per-reader",
            "2",
            "--run-id",
            "r-2",
            "--out",
            fanout_out.to_str().unwrap(),
        ]);
        let fanout_result = run(&fanout_only, &mut std::io::sink());
        std::net::TcpStream::connect(addr)
            .unwrap()
            .write_all(b"QUIT\r\n")
            .unwrap();
        server.join().unwrap();
        assert!(result.unwrap());
        assert!(fanout_result.unwrap());
        assert_eq!(read_report(&fanout_out)["remote_fanout"]["count"], 2);

        let report = read_report(&out);
        assert_eq!(report["config"]["endpoint"], format!("http://{addr}/"));
        assert_eq!(report["remote_write"]["count"], 5);
        assert_eq!(report["remote_lookup"]["count"], 5);
        assert_eq!(report["remote_fanout"]["count"], 6);
        assert_eq!(
            report["remote_skipped"],
            "failover, hotpath need the store, not an endpoint"
        );

        let headers = headers.lock().unwrap();
        let first_run = 1 + 1 + 5 + 5 + 6;
        assert_eq!(headers.len(), first_run + 1 + 1 + 2);
        assert!(headers
            .iter()
            .all(|(t, _)| ltx_vfs::protocol::TraceContext::parse(t).is_some()));
        let min_txids: Vec<u64> = headers[..first_run]
            .iter()
            .map(|(_, m)| m.parse().unwrap())
            .collect();
        assert_eq!(min_txids[0], 0);
        assert!(min_txids.windows(2).all(|w| w[0] <= w[1]));
        assert!(*min_txids.last().unwrap() > 0);
    }
}
