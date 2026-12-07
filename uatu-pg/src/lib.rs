//! Deterministic, SQLite-backed PostgreSQL wire-protocol v3 simulator (`PgSim`)
//! listening on [`uatu::net::VirtualNet`] for running unmodified PostgreSQL-backed
//! services inside [`uatu::cluster::Cluster`].

#![allow(dead_code)]

use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicI64, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

use rusqlite::types::{Value, ValueRef};
use rusqlite::{Connection, OpenFlags};
use uatu::cluster::SharedState;
use uatu::net::ERR_AGAIN;

// PostgreSQL type OIDs.
const OID_BOOL: i32 = 16;
const OID_BYTEA: i32 = 17;
const OID_INT8: i32 = 20;
const OID_INT2: i32 = 21;
const OID_INT4: i32 = 23;
const OID_TEXT: i32 = 25;
const OID_FLOAT8: i32 = 701;
const OID_TIMESTAMP: i32 = 1114;
const OID_TIMESTAMPTZ: i32 = 1184;

// Microseconds between Unix epoch (1970-01-01) and Postgres epoch (2000-01-01).
const PG_EPOCH_UNIX_MICROS: i64 = 946_684_800_000_000;

static NEXT_DB_ID: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Debug)]
struct PreparedStmt {
    orig_sql: String,
    translated: TranslatedSql,
    param_oids: Vec<i32>,
}

#[derive(Clone, Debug)]
struct Portal {
    stmt: PreparedStmt,
    params: Vec<Value>,
    result_formats: Vec<i16>,
}

#[derive(Clone, Debug)]
enum TranslatedSql {
    Noop(&'static str),
    FixedRow {
        tag: &'static str,
        cols: Vec<(&'static str, i32)>,
        rows: Vec<Vec<Option<Value>>>,
    },
    Sql(String),
}

struct ClientConn {
    cid: i32,
    startup_done: bool,
    rx_buf: Vec<u8>,
    tx_buf: Vec<u8>,
    db: Connection,
    in_tx: bool,
    tx_xid: i64,
    stmts: HashMap<String, PreparedStmt>,
    portals: HashMap<String, Portal>,
}

/// Deterministic in-memory PostgreSQL v3 wire-protocol server attached to a
/// [`uatu::cluster::Cluster`]'s [`uatu::net::VirtualNet`].
pub struct PgSim {
    owner: String,
    schema: String,
    db_uri: String,
    listener_id: i32,
    /// Anchor connection keeping the shared-cache in-memory SQLite DB alive.
    _anchor: Connection,
    conns: BTreeMap<i32, ClientConn>,
    boot_ns: u64,
    now_ns: Arc<AtomicU64>,
    next_xid: Arc<AtomicU64>,
    xmin_pin: Arc<AtomicU64>,
    xact_locks: Arc<Mutex<HashMap<i64, i32>>>,
    session_locks: Arc<Mutex<HashMap<i64, i32>>>,
    fault_pct: u32,
    xmin_stall_pct: u32,
    xmin_stall_until_ns: u64,
    last_observed_xid: u64,
    pub queries_executed: u64,
    pub faults_injected: u64,
    pub xmin_stalls_injected: u64,
    pub last_errors: Vec<String>,
    pub recent_queries: Vec<String>,
}

impl PgSim {
    /// Creates a new `PgSim` listening on `addr` (e.g. `"10.96.0.3:5432"`)
    /// owned by `"pgsim"` in `shared`'s `VirtualNet`, using `"public"` as the
    /// default schema.
    pub fn new(shared: &Arc<Mutex<SharedState>>, addr: &str) -> Result<Self, String> {
        Self::with_schema(shared, addr, "public")
    }

    /// Creates a new `PgSim` listening on `addr` with a custom default schema
    /// name (e.g. `"myschema"`).
    pub fn with_schema(
        shared: &Arc<Mutex<SharedState>>,
        addr: &str,
        schema: &str,
    ) -> Result<Self, String> {
        let owner = "pgsim".to_string();
        let schema = schema.to_string();
        let listener_id = {
            let mut sh = shared.lock().unwrap();
            let lid = sh.net.listen(&owner, addr);
            if lid < 0 {
                return Err(format!("pgsim listen {addr} failed: {lid}"));
            }
            lid
        };
        let db_id = NEXT_DB_ID.fetch_add(1, Ordering::Relaxed);
        let db_uri = format!("file:uatu_pgsim_{db_id}?mode=memory&cache=shared");
        let boot_ns = shared.lock().unwrap().now_ns;
        let now_ns = Arc::new(AtomicU64::new(boot_ns));
        let next_xid = Arc::new(AtomicU64::new(100));
        let xmin_pin = Arc::new(AtomicU64::new(0));
        let xact_locks = Arc::new(Mutex::new(HashMap::new()));
        let session_locks = Arc::new(Mutex::new(HashMap::new()));

        let anchor = open_sqlite_conn(
            &db_uri,
            0,
            &schema,
            boot_ns,
            &now_ns,
            &next_xid,
            &xmin_pin,
            &xact_locks,
            &session_locks,
        )?;
        init_pg_catalog(&anchor, &schema)?;

        Ok(Self {
            owner,
            schema,
            db_uri,
            listener_id,
            _anchor: anchor,
            conns: BTreeMap::new(),
            boot_ns,
            now_ns,
            next_xid,
            xmin_pin,
            xact_locks,
            session_locks,
            fault_pct: 0,
            xmin_stall_pct: 0,
            xmin_stall_until_ns: 0,
            last_observed_xid: 100,
            queries_executed: 0,
            faults_injected: 0,
            xmin_stalls_injected: 0,
            last_errors: Vec::new(),
            recent_queries: Vec::new(),
        })
    }

    pub fn set_fault_pct(&mut self, pct: u32) {
        self.fault_pct = pct;
    }

    /// Enables generic Postgres MVCC snapshot-horizon (`pg_snapshot_xmin`) stalls:
    /// whenever a transaction advances `next_xid`, with probability `pct%` a
    /// simulated concurrent transaction holds `pg_snapshot_xmin` at that xid for
    /// 60..240ms of virtual time before committing.
    #[allow(dead_code)]
    pub fn set_xmin_stall_pct(&mut self, pct: u32) {
        self.xmin_stall_pct = pct;
    }

    /// Simulates a concurrent in-flight Postgres transaction holding
    /// `pg_snapshot_xmin(pg_current_snapshot())` at `xid` (while `xid > 0`).
    #[allow(dead_code)]
    pub fn pin_xmin(&self, xid: u64) {
        self.xmin_pin.store(xid, Ordering::Relaxed);
    }

    /// Releases any simulated concurrent transaction pinning `pg_snapshot_xmin`.
    #[allow(dead_code)]
    pub fn unpin_xmin(&self) {
        self.xmin_pin.store(0, Ordering::Relaxed);
    }

    /// Returns the next transaction ID to be allocated.
    #[allow(dead_code)]
    pub fn current_xid(&self) -> u64 {
        self.next_xid.load(Ordering::Relaxed)
    }

    /// Executes a read-only SQL query returning a single `i64` against the
    /// underlying SQLite database (useful for asserting persisted rows in tests).
    pub fn query_i64(&self, sql: &str) -> Result<i64, String> {
        self._anchor
            .query_row(sql, [], |r| r.get(0))
            .map_err(|e| format!("pgsim query_i64({sql:?}): {e}"))
    }

    /// Drives one non-blocking poll of `PgSim` against `shared`'s `VirtualNet`
    /// and virtual clock. Call this inside `Cluster::run_until`.
    pub fn poll(&mut self, shared: &Arc<Mutex<SharedState>>) {
        // Sync virtual clock.
        let cur_now = shared.lock().unwrap().now_ns;
        self.now_ns.store(cur_now, Ordering::Relaxed);

        // Generic MVCC xmin-stall fault model: release expired stalls and
        // probabilistically start a new concurrent-tx xmin hold whenever a
        // transaction advances next_xid.
        if self.xmin_stall_pct > 0 {
            if self.xmin_stall_until_ns > 0 && cur_now >= self.xmin_stall_until_ns {
                self.xmin_pin.store(0, Ordering::Relaxed);
                self.xmin_stall_until_ns = 0;
            }
            let cur_xid = self.next_xid.load(Ordering::Relaxed);
            if cur_xid > self.last_observed_xid {
                self.last_observed_xid = cur_xid;
                if self.xmin_stall_until_ns == 0 {
                    let mut sh = shared.lock().unwrap();
                    if (sh.choices.gen_range(100) as u32) < self.xmin_stall_pct {
                        let dur_ms = (60 + sh.choices.gen_range(180)) as u64;
                        self.xmin_pin.store(cur_xid, Ordering::Relaxed);
                        self.xmin_stall_until_ns = cur_now + dur_ms * 1_000_000;
                        self.xmin_stalls_injected += 1;
                    }
                }
            }
        }

        // Accept any pending client connections.
        loop {
            let cid = shared
                .lock()
                .unwrap()
                .net
                .accept(&self.owner, self.listener_id);
            if cid < 0 {
                break;
            }
            if let Ok(db) = open_sqlite_conn(
                &self.db_uri,
                cid,
                &self.schema,
                self.boot_ns,
                &self.now_ns,
                &self.next_xid,
                &self.xmin_pin,
                &self.xact_locks,
                &self.session_locks,
            ) {
                self.conns.insert(
                    cid,
                    ClientConn {
                        cid,
                        startup_done: false,
                        rx_buf: Vec::new(),
                        tx_buf: Vec::new(),
                        db,
                        in_tx: false,
                        tx_xid: 0,
                        stmts: HashMap::new(),
                        portals: HashMap::new(),
                    },
                );
            }
        }

        // Service each connection.
        let cids: Vec<i32> = self.conns.keys().copied().collect();
        let mut to_close = Vec::new();
        let mut buf = [0u8; 64 * 1024];

        for cid in cids {
            // Read available bytes from VirtualNet.
            let mut closed = false;
            loop {
                let n = shared.lock().unwrap().net.read(&self.owner, cid, &mut buf);
                if n > 0 {
                    if let Some(c) = self.conns.get_mut(&cid) {
                        c.rx_buf.extend_from_slice(&buf[..n as usize]);
                    }
                } else if n == ERR_AGAIN {
                    break;
                } else {
                    closed = true;
                    break;
                }
            }

            // Process complete Postgres wire messages.
            let other_in_tx = self.conns.iter().any(|(&k, v)| k != cid && v.in_tx);
            if let Some(c) = self.conns.get_mut(&cid) {
                let inject_fault = self.fault_pct > 0
                    && (shared.lock().unwrap().choices.gen_range(100) as u32) < self.fault_pct;
                let terminate = process_conn_messages(
                    c,
                    &self.schema,
                    &self.next_xid,
                    &self.xact_locks,
                    inject_fault,
                    other_in_tx,
                    &mut self.queries_executed,
                    &mut self.faults_injected,
                    &mut self.last_errors,
                    &mut self.recent_queries,
                );
                if terminate {
                    closed = true;
                }
                // Flush tx_buf to VirtualNet.
                while !c.tx_buf.is_empty() {
                    let n = shared
                        .lock()
                        .unwrap()
                        .net
                        .write(&self.owner, cid, &c.tx_buf);
                    if n > 0 {
                        c.tx_buf.drain(..n as usize);
                    } else {
                        break;
                    }
                }
            }

            if closed {
                to_close.push(cid);
            }
        }

        for cid in to_close {
            if let Some(c) = self.conns.remove(&cid) {
                if c.in_tx {
                    let _ = c.db.execute_batch("ROLLBACK");
                }
                release_advisory_locks(&self.xact_locks, cid);
                release_advisory_locks(&self.session_locks, cid);
            }
            shared.lock().unwrap().net.close(&self.owner, cid);
        }
    }
}

fn init_pg_catalog(db: &Connection, schema: &str) -> Result<(), String> {
    let escaped = schema.replace('\'', "''");
    let sql = format!(
        "CREATE TABLE IF NOT EXISTS pg_namespace (oid INTEGER PRIMARY KEY, nspname TEXT NOT NULL);
         INSERT OR IGNORE INTO pg_namespace (oid, nspname) VALUES (1, 'public'), (2, '{escaped}'), (3, 'pg_catalog');
         CREATE TABLE IF NOT EXISTS pg_class (oid INTEGER PRIMARY KEY, relname TEXT NOT NULL, relnamespace INTEGER NOT NULL);
         CREATE TABLE IF NOT EXISTS pg_inherits (inhrelid INTEGER NOT NULL, inhparent INTEGER NOT NULL);
         CREATE VIEW IF NOT EXISTS pg_tables AS
             SELECT '{escaped}' AS schemaname, name AS tablename
             FROM sqlite_master
             WHERE type = 'table' AND name NOT LIKE 'sqlite_%' AND name NOT LIKE 'pg_%' AND name NOT LIKE 'pgsim_%';
         CREATE VIEW IF NOT EXISTS pgsim_information_schema_tables AS
             SELECT '{escaped}' AS table_schema, name AS table_name, 'BASE TABLE' AS table_type
             FROM sqlite_master
             WHERE type = 'table' AND name NOT LIKE 'sqlite_%' AND name NOT LIKE 'pg_%' AND name NOT LIKE 'pgsim_%';"
    );
    db.execute_batch(&sql)
        .map_err(|e| format!("init pg catalog: {e}"))
}

#[allow(clippy::too_many_arguments)]
fn open_sqlite_conn(
    uri: &str,
    cid: i32,
    schema: &str,
    boot_ns: u64,
    now_ns: &Arc<AtomicU64>,
    next_xid: &Arc<AtomicU64>,
    xmin_pin: &Arc<AtomicU64>,
    xact_locks: &Arc<Mutex<HashMap<i64, i32>>>,
    session_locks: &Arc<Mutex<HashMap<i64, i32>>>,
) -> Result<Connection, String> {
    let flags = OpenFlags::SQLITE_OPEN_READ_WRITE
        | OpenFlags::SQLITE_OPEN_CREATE
        | OpenFlags::SQLITE_OPEN_URI
        | OpenFlags::SQLITE_OPEN_SHARED_CACHE;
    let db = Connection::open_with_flags(uri, flags).map_err(|e| format!("open sqlite: {e}"))?;
    db.execute_batch("PRAGMA foreign_keys = ON; PRAGMA busy_timeout = 50;")
        .map_err(|e| format!("sqlite pragma: {e}"))?;

    let now_for_ts = Arc::clone(now_ns);
    db.create_scalar_function(
        "clock_timestamp",
        0,
        rusqlite::functions::FunctionFlags::empty(),
        move |_| Ok(format_rfc3339_ns(now_for_ts.load(Ordering::Relaxed))),
    )
    .map_err(|e| format!("register clock_timestamp: {e}"))?;

    let now_for_now = Arc::clone(now_ns);
    db.create_scalar_function(
        "now",
        0,
        rusqlite::functions::FunctionFlags::empty(),
        move |_| Ok(format_rfc3339_ns(now_for_now.load(Ordering::Relaxed))),
    )
    .map_err(|e| format!("register now: {e}"))?;

    db.create_scalar_function(
        "pg_add_secs",
        2,
        rusqlite::functions::FunctionFlags::SQLITE_DETERMINISTIC,
        |ctx| {
            let ts: String = ctx.get(0)?;
            let secs: f64 = match ctx.get_raw(1) {
                ValueRef::Integer(i) => i as f64,
                ValueRef::Real(f) => f,
                ValueRef::Text(b) => std::str::from_utf8(b)
                    .ok()
                    .and_then(|s| s.parse::<f64>().ok())
                    .unwrap_or(0.0),
                _ => 0.0,
            };
            let base_ns = parse_rfc3339_ns(&ts).unwrap_or(0);
            let delta_ns = (secs * 1_000_000_000.0) as i128;
            let res_ns = (base_ns as i128 + delta_ns).max(0) as u64;
            Ok(format_rfc3339_ns(res_ns))
        },
    )
    .map_err(|e| format!("register pg_add_secs: {e}"))?;

    let cur_xid = Arc::new(AtomicI64::new(0));
    let xid_gen = Arc::clone(next_xid);
    let xid_cur = Arc::clone(&cur_xid);
    db.create_scalar_function(
        "pg_current_xact_id",
        0,
        rusqlite::functions::FunctionFlags::empty(),
        move |_| {
            let v = xid_cur.load(Ordering::Relaxed);
            if v > 0 {
                Ok(v)
            } else {
                Ok(xid_gen.fetch_add(1, Ordering::Relaxed) as i64)
            }
        },
    )
    .map_err(|e| format!("register pg_current_xact_id: {e}"))?;

    let xid_for_snap = Arc::clone(next_xid);
    let pin_for_snap = Arc::clone(xmin_pin);
    db.create_scalar_function(
        "pg_current_snapshot",
        0,
        rusqlite::functions::FunctionFlags::empty(),
        move |_| {
            let next = xid_for_snap.load(Ordering::Relaxed);
            let pin = pin_for_snap.load(Ordering::Relaxed);
            let xmin = if pin > 0 && pin < next { pin } else { next };
            Ok(xmin.to_string())
        },
    )
    .map_err(|e| format!("register pg_current_snapshot: {e}"))?;

    db.create_scalar_function(
        "pg_snapshot_xmin",
        1,
        rusqlite::functions::FunctionFlags::SQLITE_DETERMINISTIC,
        |ctx| {
            let s: String = ctx.get(0)?;
            Ok(s.parse::<i64>().unwrap_or(100))
        },
    )
    .map_err(|e| format!("register pg_snapshot_xmin: {e}"))?;

    db.create_scalar_function(
        "hashtext",
        1,
        rusqlite::functions::FunctionFlags::SQLITE_DETERMINISTIC,
        |ctx| {
            let s: String = ctx.get(0)?;
            Ok(fnv1a_64(s.as_bytes(), 0) as i32 as i64)
        },
    )
    .map_err(|e| format!("register hashtext: {e}"))?;

    db.create_scalar_function(
        "hashtextextended",
        2,
        rusqlite::functions::FunctionFlags::SQLITE_DETERMINISTIC,
        |ctx| {
            let s: String = ctx.get(0)?;
            let seed = get_arg_i64(ctx, 1);
            Ok(fnv1a_64(s.as_bytes(), seed as u64) as i64)
        },
    )
    .map_err(|e| format!("register hashtextextended: {e}"))?;

    let schema_for_db = schema.to_string();
    db.create_scalar_function(
        "current_database",
        0,
        rusqlite::functions::FunctionFlags::SQLITE_DETERMINISTIC,
        move |_| Ok(schema_for_db.clone()),
    )
    .map_err(|e| format!("register current_database: {e}"))?;

    let schema_for_schema = schema.to_string();
    db.create_scalar_function(
        "current_schema",
        0,
        rusqlite::functions::FunctionFlags::SQLITE_DETERMINISTIC,
        move |_| Ok(schema_for_schema.clone()),
    )
    .map_err(|e| format!("register current_schema: {e}"))?;

    let schema_for_user = schema.to_string();
    db.create_scalar_function(
        "current_user",
        0,
        rusqlite::functions::FunctionFlags::SQLITE_DETERMINISTIC,
        move |_| Ok(schema_for_user.clone()),
    )
    .map_err(|e| format!("register current_user: {e}"))?;

    let locks_for_lock = Arc::clone(xact_locks);
    db.create_scalar_function(
        "pg_advisory_xact_lock",
        1,
        rusqlite::functions::FunctionFlags::empty(),
        move |ctx| {
            let key = get_arg_i64(ctx, 0);
            locks_for_lock.lock().unwrap().insert(key, cid);
            Ok("".to_string())
        },
    )
    .map_err(|e| format!("register pg_advisory_xact_lock: {e}"))?;

    let locks_for_try = Arc::clone(xact_locks);
    db.create_scalar_function(
        "pg_try_advisory_xact_lock",
        1,
        rusqlite::functions::FunctionFlags::empty(),
        move |ctx| {
            let key = get_arg_i64(ctx, 0);
            let mut m = locks_for_try.lock().unwrap();
            match m.get(&key) {
                Some(&owner) if owner != cid => Ok(0i64),
                _ => {
                    m.insert(key, cid);
                    Ok(1i64)
                }
            }
        },
    )
    .map_err(|e| format!("register pg_try_advisory_xact_lock: {e}"))?;

    let sess_for_lock = Arc::clone(session_locks);
    db.create_scalar_function(
        "pg_advisory_lock",
        1,
        rusqlite::functions::FunctionFlags::empty(),
        move |ctx| {
            let key = get_arg_i64(ctx, 0);
            sess_for_lock.lock().unwrap().insert(key, cid);
            Ok("".to_string())
        },
    )
    .map_err(|e| format!("register pg_advisory_lock: {e}"))?;

    let sess_for_try = Arc::clone(session_locks);
    db.create_scalar_function(
        "pg_try_advisory_lock",
        1,
        rusqlite::functions::FunctionFlags::empty(),
        move |ctx| {
            let key = get_arg_i64(ctx, 0);
            let mut m = sess_for_try.lock().unwrap();
            match m.get(&key) {
                Some(&owner) if owner != cid => Ok(0i64),
                _ => {
                    m.insert(key, cid);
                    Ok(1i64)
                }
            }
        },
    )
    .map_err(|e| format!("register pg_try_advisory_lock: {e}"))?;

    let sess_for_unlock = Arc::clone(session_locks);
    db.create_scalar_function(
        "pg_advisory_unlock",
        1,
        rusqlite::functions::FunctionFlags::empty(),
        move |ctx| {
            let key = get_arg_i64(ctx, 0);
            let mut m = sess_for_unlock.lock().unwrap();
            if m.get(&key) == Some(&cid) {
                m.remove(&key);
                Ok(1i64)
            } else {
                Ok(0i64)
            }
        },
    )
    .map_err(|e| format!("register pg_advisory_unlock: {e}"))?;

    let sess_for_unlock_all = Arc::clone(session_locks);
    db.create_scalar_function(
        "pg_advisory_unlock_all",
        0,
        rusqlite::functions::FunctionFlags::empty(),
        move |_| {
            release_advisory_locks(&sess_for_unlock_all, cid);
            Ok("".to_string())
        },
    )
    .map_err(|e| format!("register pg_advisory_unlock_all: {e}"))?;

    let schema_for_setting = schema.to_string();
    db.create_scalar_function(
        "current_setting",
        1,
        rusqlite::functions::FunctionFlags::SQLITE_DETERMINISTIC,
        move |ctx| {
            let name: String = ctx.get(0)?;
            let val = match name.as_str() {
                "server_version_num" => "160000",
                "search_path" => schema_for_setting.as_str(),
                "TimeZone" | "timezone" => "UTC",
                _ => "",
            };
            Ok(val.to_string())
        },
    )
    .map_err(|e| format!("register current_setting: {e}"))?;

    let boot_str = format_rfc3339_ns(boot_ns);
    db.create_scalar_function(
        "pg_postmaster_start_time",
        0,
        rusqlite::functions::FunctionFlags::SQLITE_DETERMINISTIC,
        move |_| Ok(boot_str.clone()),
    )
    .map_err(|e| format!("register pg_postmaster_start_time: {e}"))?;

    db.create_scalar_function(
        "has_table_privilege",
        3,
        rusqlite::functions::FunctionFlags::SQLITE_DETERMINISTIC,
        |_| Ok(1i64),
    )
    .map_err(|e| format!("register has_table_privilege: {e}"))?;

    db.create_scalar_function(
        "GREATEST",
        -1,
        rusqlite::functions::FunctionFlags::SQLITE_DETERMINISTIC,
        |ctx| eval_greatest_or_least(ctx, true),
    )
    .map_err(|e| format!("register GREATEST: {e}"))?;

    db.create_scalar_function(
        "LEAST",
        -1,
        rusqlite::functions::FunctionFlags::SQLITE_DETERMINISTIC,
        |ctx| eval_greatest_or_least(ctx, false),
    )
    .map_err(|e| format!("register LEAST: {e}"))?;

    Ok(db)
}

fn release_advisory_locks(locks: &Arc<Mutex<HashMap<i64, i32>>>, cid: i32) {
    locks.lock().unwrap().retain(|_, &mut owner| owner != cid);
}

fn get_arg_i64(ctx: &rusqlite::functions::Context<'_>, idx: usize) -> i64 {
    match ctx.get_raw(idx) {
        ValueRef::Integer(i) => i,
        ValueRef::Real(f) => f as i64,
        ValueRef::Text(b) => std::str::from_utf8(b)
            .ok()
            .and_then(|s| s.trim().parse::<i64>().ok())
            .unwrap_or(0),
        _ => 0,
    }
}

fn eval_greatest_or_least(
    ctx: &rusqlite::functions::Context<'_>,
    greatest: bool,
) -> rusqlite::Result<Value> {
    let mut ints: Vec<i64> = Vec::new();
    let mut texts: Vec<String> = Vec::new();
    let mut all_int = true;
    for i in 0..ctx.len() {
        match ctx.get_raw(i) {
            ValueRef::Null => {}
            ValueRef::Integer(n) => {
                ints.push(n);
                texts.push(n.to_string());
            }
            ValueRef::Text(b) => {
                let s = String::from_utf8_lossy(b).into_owned();
                if let Ok(n) = s.trim().parse::<i64>() {
                    ints.push(n);
                } else {
                    all_int = false;
                }
                texts.push(s);
            }
            ValueRef::Real(f) => {
                all_int = false;
                texts.push(f.to_string());
            }
            ValueRef::Blob(_) => {
                all_int = false;
            }
        }
    }
    if all_int && !ints.is_empty() {
        let v = if greatest {
            *ints.iter().max().unwrap()
        } else {
            *ints.iter().min().unwrap()
        };
        Ok(Value::Integer(v))
    } else if !texts.is_empty() {
        let v = if greatest {
            texts.into_iter().max().unwrap()
        } else {
            texts.into_iter().min().unwrap()
        };
        Ok(Value::Text(v))
    } else {
        Ok(Value::Null)
    }
}

fn fnv1a_64(bytes: &[u8], seed: u64) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64 ^ seed;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

// --- RFC3339 UTC timestamp formatting/parsing (deterministic, no external chrono dep) ---

fn format_rfc3339_ns(ns: u64) -> String {
    let secs = (ns / 1_000_000_000) as i64;
    let micros = (ns % 1_000_000_000) / 1_000;
    let (y, m, d, hh, mm, ss) = unix_secs_to_ymd_hms(secs);
    format!("{y:04}-{m:02}-{d:02}T{hh:02}:{mm:02}:{ss:02}.{micros:06}Z")
}

fn parse_rfc3339_ns(s: &str) -> Option<u64> {
    // Accepts "YYYY-MM-DDTHH:MM:SS(.ffffff)Z" or "YYYY-MM-DD HH:MM:SS..."
    let b = s.as_bytes();
    if b.len() < 19 {
        return None;
    }
    let y: i64 = s.get(0..4)?.parse().ok()?;
    let m: i64 = s.get(5..7)?.parse().ok()?;
    let d: i64 = s.get(8..10)?.parse().ok()?;
    let hh: i64 = s.get(11..13)?.parse().ok()?;
    let mm: i64 = s.get(14..16)?.parse().ok()?;
    let ss: i64 = s.get(17..19)?.parse().ok()?;
    let mut micros: u64 = 0;
    if b.get(19) == Some(&b'.') {
        let rest = &s[20..];
        let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
        if !digits.is_empty() {
            let mut padded = digits;
            while padded.len() < 6 {
                padded.push('0');
            }
            padded.truncate(6);
            micros = padded.parse().unwrap_or(0);
        }
    }
    let days = days_from_civil(y, m, d);
    let secs = days * 86_400 + hh * 3600 + mm * 60 + ss;
    if secs < 0 {
        return None;
    }
    Some((secs as u64) * 1_000_000_000 + micros * 1_000)
}

fn unix_secs_to_ymd_hms(secs: i64) -> (i64, u32, u32, u32, u32, u32) {
    let days = secs.div_euclid(86_400);
    let sod = secs.rem_euclid(86_400) as u32;
    let hh = sod / 3600;
    let mm = (sod % 3600) / 60;
    let ss = sod % 60;
    // Howard Hinnant civil_from_days algorithm.
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097) as u64;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146_096) / 365;
    let y = yoe as i64 + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = (doy - (153 * mp + 2) / 5 + 1) as u32;
    let m = (if mp < 10 { mp + 3 } else { mp - 9 }) as u32;
    let y = y + if m <= 2 { 1 } else { 0 };
    (y, m, d, hh, mm, ss)
}

fn days_from_civil(y: i64, m: i64, d: i64) -> i64 {
    let y = y - if m <= 2 { 1 } else { 0 };
    let era = y.div_euclid(400);
    let yoe = y.rem_euclid(400) as u64;
    let mp = if m > 2 { m - 3 } else { m + 9 } as u64;
    let doy = (153 * mp + 2) / 5 + d as u64 - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + doe as i64 - 719_468
}

// --- Postgres Wire Protocol v3 Framing & Execution ---

#[allow(clippy::too_many_arguments)]
fn process_conn_messages(
    c: &mut ClientConn,
    schema: &str,
    next_xid: &Arc<AtomicU64>,
    advisory_locks: &Arc<Mutex<HashMap<i64, i32>>>,
    mut inject_fault: bool,
    other_in_tx: bool,
    queries_executed: &mut u64,
    faults_injected: &mut u64,
    last_errors: &mut Vec<String>,
    recent_queries: &mut Vec<String>,
) -> bool {
    loop {
        if !c.startup_done {
            if c.rx_buf.len() < 8 {
                return false;
            }
            let len = u32::from_be_bytes(c.rx_buf[0..4].try_into().unwrap()) as usize;
            if c.rx_buf.len() < len {
                return false;
            }
            let code = u32::from_be_bytes(c.rx_buf[4..8].try_into().unwrap());
            c.rx_buf.drain(..len);
            if code == 80_877_103 {
                // SSLRequest -> decline SSL.
                c.tx_buf.push(b'N');
                continue;
            }
            // StartupMessage (v3.0 = 196608).
            c.startup_done = true;
            write_auth_ok(&mut c.tx_buf);
            for (k, v) in [
                ("server_version", "16.0"),
                ("server_encoding", "UTF8"),
                ("client_encoding", "UTF8"),
                ("DateStyle", "ISO, MDY"),
                ("TimeZone", "UTC"),
                ("standard_conforming_strings", "on"),
                ("integer_datetimes", "on"),
            ] {
                write_param_status(&mut c.tx_buf, k, v);
            }
            write_backend_key_data(&mut c.tx_buf, c.cid, 12345);
            write_ready_for_query(&mut c.tx_buf, b'I');
            continue;
        }

        if c.rx_buf.len() < 5 {
            return false;
        }
        let tag = c.rx_buf[0];
        let len = u32::from_be_bytes(c.rx_buf[1..5].try_into().unwrap()) as usize;
        if len < 4 || c.rx_buf.len() < 1 + len {
            return false;
        }
        // In SQLite shared-cache mode, only one connection can hold a write
        // transaction at a time. Defer executing queries/transactions on other
        // connections until the active transaction commits or rolls back,
        // matching PostgreSQL's blocking lock semantics instead of returning
        // spurious SQLITE_LOCKED errors.
        if other_in_tx && !c.in_tx && matches!(tag, b'Q' | b'E') {
            return false;
        }
        let body: Vec<u8> = c.rx_buf.drain(..1 + len).skip(5).collect();

        match tag {
            b'Q' => {
                // Simple Query.
                let sql = read_cstr(&body, 0).0;
                let stmts = split_sql_statements(&sql);
                if stmts.is_empty() {
                    write_empty_query(&mut c.tx_buf);
                } else {
                    for s in stmts {
                        let translated = translate_pg_to_sqlite(&s, schema);
                        if recent_queries.len() < 80 {
                            recent_queries.push(format!("Q: {}", s.replace('\n', " ")));
                        }
                        if let Err((code, msg)) = execute_translated(
                            c,
                            &s,
                            &translated,
                            &[],
                            &[],
                            true,
                            next_xid,
                            advisory_locks,
                            queries_executed,
                        ) {
                            if last_errors.len() < 20 {
                                last_errors.push(format!("[{code}] {msg}"));
                            }
                            write_error(&mut c.tx_buf, code, &msg);
                            break;
                        }
                    }
                }
                write_ready_for_query(&mut c.tx_buf, tx_status_byte(c.in_tx));
            }
            b'P' => {
                // Parse: stmt_name\0 query\0 int16 num_oids [int32 oid]...
                let (stmt_name, pos) = read_cstr(&body, 0);
                let (sql, pos) = read_cstr(&body, pos);
                let mut param_oids = Vec::new();
                if pos + 2 <= body.len() {
                    let n = i16::from_be_bytes(body[pos..pos + 2].try_into().unwrap()) as usize;
                    let mut p = pos + 2;
                    for _ in 0..n {
                        if p + 4 <= body.len() {
                            param_oids.push(i32::from_be_bytes(body[p..p + 4].try_into().unwrap()));
                            p += 4;
                        }
                    }
                }
                let translated = translate_pg_to_sqlite(&sql, schema);
                c.stmts.insert(
                    stmt_name,
                    PreparedStmt {
                        orig_sql: sql,
                        translated,
                        param_oids,
                    },
                );
                write_simple_msg(&mut c.tx_buf, b'1'); // ParseComplete
            }
            b'B' => {
                // Bind: portal\0 stmt\0 int16 nfmt [int16]... int16 nval [int32 len, bytes]... int16 nrfmt [int16]...
                let (portal_name, pos) = read_cstr(&body, 0);
                let (stmt_name, mut pos) = read_cstr(&body, pos);
                let Some(stmt) = c.stmts.get(&stmt_name).cloned() else {
                    write_error(
                        &mut c.tx_buf,
                        "26000",
                        &format!("prepared statement {stmt_name:?} does not exist"),
                    );
                    continue;
                };
                let nfmt = i16::from_be_bytes(body[pos..pos + 2].try_into().unwrap()) as usize;
                pos += 2;
                let mut param_fmts = Vec::with_capacity(nfmt);
                for _ in 0..nfmt {
                    param_fmts.push(i16::from_be_bytes(body[pos..pos + 2].try_into().unwrap()));
                    pos += 2;
                }
                let nval = i16::from_be_bytes(body[pos..pos + 2].try_into().unwrap()) as usize;
                pos += 2;
                let mut params = Vec::with_capacity(nval);
                for i in 0..nval {
                    let vlen = i32::from_be_bytes(body[pos..pos + 4].try_into().unwrap());
                    pos += 4;
                    if vlen < 0 {
                        params.push(Value::Null);
                    } else {
                        let vlen = vlen as usize;
                        let raw = &body[pos..pos + vlen];
                        pos += vlen;
                        let fmt = if param_fmts.is_empty() {
                            0
                        } else if param_fmts.len() == 1 {
                            param_fmts[0]
                        } else {
                            param_fmts.get(i).copied().unwrap_or(0)
                        };
                        let oid = stmt.param_oids.get(i).copied().unwrap_or(0);
                        params.push(decode_pg_param(raw, fmt, oid));
                    }
                }
                let nrfmt = i16::from_be_bytes(body[pos..pos + 2].try_into().unwrap()) as usize;
                pos += 2;
                let mut result_formats = Vec::with_capacity(nrfmt);
                for _ in 0..nrfmt {
                    result_formats.push(i16::from_be_bytes(body[pos..pos + 2].try_into().unwrap()));
                    pos += 2;
                }
                c.portals.insert(
                    portal_name,
                    Portal {
                        stmt,
                        params,
                        result_formats,
                    },
                );
                write_simple_msg(&mut c.tx_buf, b'2'); // BindComplete
            }
            b'D' => {
                // Describe: 'S' (statement) or 'P' (portal), name\0
                let kind = body[0];
                let (name, _) = read_cstr(&body, 1);
                match kind {
                    b'S' => {
                        if let Some(stmt) = c.stmts.get(&name).cloned() {
                            let nparams = count_params(&stmt.translated, stmt.param_oids.len());
                            let mut oids = stmt.param_oids.clone();
                            oids.resize(nparams, 0);
                            write_param_desc(&mut c.tx_buf, &oids);
                            describe_columns(&c.db, &stmt.translated, &[], &mut c.tx_buf);
                        } else {
                            write_error(&mut c.tx_buf, "26000", "statement not found");
                        }
                    }
                    b'P' => {
                        if let Some(portal) = c.portals.get(&name).cloned() {
                            describe_columns(
                                &c.db,
                                &portal.stmt.translated,
                                &portal.result_formats,
                                &mut c.tx_buf,
                            );
                        } else {
                            write_error(&mut c.tx_buf, "34000", "portal not found");
                        }
                    }
                    _ => {}
                }
            }
            b'E' => {
                // Execute: portal\0 int32 max_rows
                let (portal_name, _) = read_cstr(&body, 0);
                let Some(portal) = c.portals.get(&portal_name).cloned() else {
                    write_error(&mut c.tx_buf, "34000", "portal not found");
                    continue;
                };
                if !portal.stmt.orig_sql.contains("worker_outbox") && recent_queries.len() < 80 {
                    recent_queries.push(format!(
                        "E(p={},rf={:?}): {}",
                        portal.params.len(),
                        portal.result_formats,
                        portal.stmt.orig_sql.replace('\n', " ")
                    ));
                }
                if inject_fault {
                    inject_fault = false;
                    *queries_executed += 1;
                    *faults_injected += 1;
                    if c.in_tx {
                        let _ = c.db.execute_batch("ROLLBACK");
                        c.in_tx = false;
                        c.tx_xid = 0;
                        release_advisory_locks(advisory_locks, c.cid);
                    }
                    write_error(
                        &mut c.tx_buf,
                        "40001",
                        "pgsim injected serialization failure",
                    );
                    continue;
                }
                if let Err((code, msg)) = execute_translated(
                    c,
                    &portal.stmt.orig_sql,
                    &portal.stmt.translated,
                    &portal.params,
                    &portal.result_formats,
                    false,
                    next_xid,
                    advisory_locks,
                    queries_executed,
                ) {
                    if last_errors.len() < 20 {
                        last_errors.push(format!("[{code}] {msg}"));
                    }
                    write_error(&mut c.tx_buf, code, &msg);
                }
            }
            b'C' => {
                let kind = body[0];
                let (name, _) = read_cstr(&body, 1);
                if kind == b'S' {
                    c.stmts.remove(&name);
                } else if kind == b'P' {
                    c.portals.remove(&name);
                }
                write_simple_msg(&mut c.tx_buf, b'3'); // CloseComplete
            }
            b'H' => {
                // Flush: tx_buf is flushed after loop.
            }
            b'S' => {
                // Sync.
                write_ready_for_query(&mut c.tx_buf, tx_status_byte(c.in_tx));
            }
            b'X' => {
                // Terminate.
                return true;
            }
            _ => {}
        }
    }
}

fn tx_status_byte(in_tx: bool) -> u8 {
    if in_tx {
        b'T'
    } else {
        b'I'
    }
}

fn count_params(translated: &TranslatedSql, explicit: usize) -> usize {
    let mut max_idx = explicit;
    if let TranslatedSql::Sql(s) = translated {
        let bytes = s.as_bytes();
        let mut i = 0;
        let mut in_str = false;
        while i < bytes.len() {
            if bytes[i] == b'\'' {
                in_str = !in_str;
            } else if !in_str && bytes[i] == b'?' {
                let start = i + 1;
                let mut end = start;
                while end < bytes.len() && bytes[end].is_ascii_digit() {
                    end += 1;
                }
                if end > start {
                    if let Ok(n) = s[start..end].parse::<usize>() {
                        max_idx = max_idx.max(n);
                    }
                    i = end;
                    continue;
                }
            }
            i += 1;
        }
    }
    max_idx
}

fn describe_columns(
    db: &Connection,
    translated: &TranslatedSql,
    result_formats: &[i16],
    tx_buf: &mut Vec<u8>,
) {
    match translated {
        TranslatedSql::Noop(_) => write_simple_msg(tx_buf, b'n'), // NoData
        TranslatedSql::FixedRow { cols, .. } => {
            let desc: Vec<(String, i32, i16)> = cols
                .iter()
                .enumerate()
                .map(|(i, (name, oid))| ((*name).to_string(), *oid, res_fmt(result_formats, i)))
                .collect();
            write_row_desc(tx_buf, &desc);
        }
        TranslatedSql::Sql(sql) => {
            let upper = sql.trim_start().to_ascii_uppercase();
            if upper.starts_with("BEGIN")
                || upper.starts_with("COMMIT")
                || upper.starts_with("ROLLBACK")
                || upper.starts_with("CREATE ")
                || upper.starts_with("DROP ")
                || upper.starts_with("ALTER ")
            {
                write_simple_msg(tx_buf, b'n');
                return;
            }
            match db.prepare(sql) {
                Ok(stmt) => {
                    let ncols = stmt.column_count();
                    if ncols == 0 {
                        write_simple_msg(tx_buf, b'n');
                    } else {
                        let mut desc = Vec::with_capacity(ncols);
                        for i in 0..ncols {
                            let name = stmt.column_name(i).unwrap_or("?column?").to_string();
                            let oid = infer_col_oid(&name);
                            desc.push((name, oid, res_fmt(result_formats, i)));
                        }
                        write_row_desc(tx_buf, &desc);
                    }
                }
                Err(_) => write_simple_msg(tx_buf, b'n'),
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn execute_translated(
    c: &mut ClientConn,
    orig_sql: &str,
    translated: &TranslatedSql,
    params: &[Value],
    result_formats: &[i16],
    send_row_desc: bool,
    next_xid: &Arc<AtomicU64>,
    advisory_locks: &Arc<Mutex<HashMap<i64, i32>>>,
    queries_executed: &mut u64,
) -> Result<(), (&'static str, String)> {
    *queries_executed += 1;
    match translated {
        TranslatedSql::Noop(tag) => {
            write_command_complete(&mut c.tx_buf, tag);
            Ok(())
        }
        TranslatedSql::FixedRow { tag, cols, rows } => {
            if send_row_desc {
                let desc: Vec<(String, i32, i16)> = cols
                    .iter()
                    .enumerate()
                    .map(|(i, (name, oid))| ((*name).to_string(), *oid, res_fmt(result_formats, i)))
                    .collect();
                write_row_desc(&mut c.tx_buf, &desc);
            }
            for row in rows {
                let encoded: Vec<Option<Vec<u8>>> = row
                    .iter()
                    .enumerate()
                    .map(|(i, v)| {
                        v.as_ref()
                            .map(|val| encode_pg_value(val, cols[i].1, res_fmt(result_formats, i)))
                    })
                    .collect();
                write_data_row(&mut c.tx_buf, &encoded);
            }
            write_command_complete(&mut c.tx_buf, tag);
            Ok(())
        }
        TranslatedSql::Sql(sql) => {
            let trimmed = sql.trim();
            let upper = trimmed.to_ascii_uppercase();
            if upper.starts_with("BEGIN") || upper == "START TRANSACTION" {
                if !c.in_tx {
                    c.db.execute_batch("BEGIN IMMEDIATE")
                        .map_err(map_sqlite_err)?;
                    c.in_tx = true;
                    c.tx_xid = next_xid.fetch_add(1, Ordering::Relaxed) as i64;
                }
                write_command_complete(&mut c.tx_buf, "BEGIN");
                return Ok(());
            }
            if upper.starts_with("COMMIT") || upper == "END" {
                if c.in_tx {
                    c.db.execute_batch("COMMIT").map_err(map_sqlite_err)?;
                    c.in_tx = false;
                    c.tx_xid = 0;
                    release_advisory_locks(advisory_locks, c.cid);
                }
                write_command_complete(&mut c.tx_buf, "COMMIT");
                return Ok(());
            }
            if upper.starts_with("ROLLBACK") {
                if c.in_tx {
                    let _ = c.db.execute_batch("ROLLBACK");
                    c.in_tx = false;
                    c.tx_xid = 0;
                    release_advisory_locks(advisory_locks, c.cid);
                }
                write_command_complete(&mut c.tx_buf, "ROLLBACK");
                return Ok(());
            }

            let mut stmt = c.db.prepare(trimmed).map_err(|e| {
                (
                    "42601",
                    format!("sqlite prepare error ({e}) for sql={trimmed:?} orig={orig_sql:?}"),
                )
            })?;
            let ncols = stmt.column_count();
            let bound = rusqlite::params_from_iter(params.iter());
            if ncols == 0 {
                let changed = stmt.execute(bound).map_err(map_sqlite_err)?;
                let tag = command_tag(&upper, changed);
                write_command_complete(&mut c.tx_buf, &tag);
            } else {
                let col_info: Vec<(String, i32, i16)> = (0..ncols)
                    .map(|i| {
                        let name = stmt.column_name(i).unwrap_or("?column?").to_string();
                        let oid = infer_col_oid(&name);
                        (name, oid, res_fmt(result_formats, i))
                    })
                    .collect();
                if send_row_desc {
                    write_row_desc(&mut c.tx_buf, &col_info);
                }
                let mut rows = stmt.query(bound).map_err(map_sqlite_err)?;
                let mut count = 0usize;
                while let Some(row) = rows.next().map_err(map_sqlite_err)? {
                    count += 1;
                    let mut encoded = Vec::with_capacity(ncols);
                    for (i, (_, oid, fmt)) in col_info.iter().enumerate() {
                        let val: Value = row.get(i).map_err(map_sqlite_err)?;
                        if matches!(val, Value::Null) {
                            encoded.push(None);
                        } else {
                            encoded.push(Some(encode_pg_value(&val, *oid, *fmt)));
                        }
                    }
                    write_data_row(&mut c.tx_buf, &encoded);
                }
                let tag = command_tag(&upper, count);
                write_command_complete(&mut c.tx_buf, &tag);
            }
            Ok(())
        }
    }
}

fn map_sqlite_err(e: rusqlite::Error) -> (&'static str, String) {
    let msg = e.to_string();
    if msg.contains("UNIQUE constraint failed") || msg.contains("PRIMARY KEY constraint failed") {
        ("23505", msg)
    } else if msg.contains("FOREIGN KEY constraint failed") {
        ("23503", msg)
    } else if msg.contains("NOT NULL constraint failed") {
        ("23502", msg)
    } else if msg.contains("CHECK constraint failed") {
        ("23514", msg)
    } else if msg.contains("database is locked") || msg.contains("database table is locked") {
        ("40001", msg)
    } else {
        ("XX000", msg)
    }
}

fn command_tag(upper: &str, count: usize) -> String {
    if upper.starts_with("SELECT") || upper.starts_with("WITH") {
        format!("SELECT {count}")
    } else if upper.starts_with("INSERT") {
        format!("INSERT 0 {count}")
    } else if upper.starts_with("UPDATE") {
        format!("UPDATE {count}")
    } else if upper.starts_with("DELETE") {
        format!("DELETE {count}")
    } else if upper.starts_with("CREATE ") {
        "CREATE TABLE".to_string()
    } else if upper.starts_with("DROP ") {
        "DROP TABLE".to_string()
    } else {
        "OK".to_string()
    }
}

fn infer_col_oid(name: &str) -> i32 {
    let lower = name.to_ascii_lowercase();
    if matches!(
        lower.as_str(),
        "proto"
            | "payload"
            | "condition_context"
            | "type_definition"
            | "serialized_protobuf"
            | "assertions"
    ) {
        OID_BYTEA
    } else if lower.contains("pg_try_advisory_xact_lock")
        || lower.contains("pg_try_advisory_lock")
        || lower.contains("pg_advisory_unlock")
        || lower.contains("has_table_privilege")
        || lower.contains("is not null")
        || lower.contains("exists(")
        || lower.contains("exists (")
        || lower == "exists"
        || lower == "is_applied"
    {
        OID_BOOL
    } else if lower.contains("server_version_num") {
        OID_INT4
    } else if matches!(lower.as_str(), "version" | "version_id" | "operation")
        || lower.contains("hashtext")
    {
        OID_INT8
    } else if lower.contains("pg_postmaster_start_time") {
        OID_TEXT
    } else if lower.contains("clock_timestamp")
        || lower.ends_with("_at")
        || lower == "tstamp"
        || lower == "now"
    {
        OID_TIMESTAMPTZ
    } else {
        OID_TEXT
    }
}

fn res_fmt(result_formats: &[i16], idx: usize) -> i16 {
    if result_formats.is_empty() {
        0
    } else if result_formats.len() == 1 {
        result_formats[0]
    } else {
        result_formats.get(idx).copied().unwrap_or(0)
    }
}

fn decode_pg_param(raw: &[u8], fmt: i16, oid: i32) -> Value {
    if fmt == 1 {
        match oid {
            OID_BYTEA => Value::Blob(raw.to_vec()),
            OID_INT8 if raw.len() == 8 => {
                Value::Integer(i64::from_be_bytes(raw.try_into().unwrap()))
            }
            OID_INT4 if raw.len() == 4 => {
                Value::Integer(i32::from_be_bytes(raw.try_into().unwrap()) as i64)
            }
            OID_INT2 if raw.len() == 2 => {
                Value::Integer(i16::from_be_bytes(raw.try_into().unwrap()) as i64)
            }
            OID_BOOL if raw.len() == 1 => Value::Integer(if raw[0] != 0 { 1 } else { 0 }),
            OID_FLOAT8 if raw.len() == 8 => {
                Value::Real(f64::from_be_bytes(raw.try_into().unwrap()))
            }
            OID_TIMESTAMPTZ | OID_TIMESTAMP if raw.len() == 8 => {
                let pg_us = i64::from_be_bytes(raw.try_into().unwrap());
                let unix_us = pg_us.saturating_add(PG_EPOCH_UNIX_MICROS);
                let ns = (unix_us.max(0) as u64).saturating_mul(1_000);
                Value::Text(format_rfc3339_ns(ns))
            }
            _ => match std::str::from_utf8(raw) {
                Ok(s) => Value::Text(s.to_string()),
                Err(_) => Value::Blob(raw.to_vec()),
            },
        }
    } else {
        let s = String::from_utf8_lossy(raw).into_owned();
        if let Some(hex) = s.strip_prefix("\\x") {
            if let Some(bytes) = decode_hex(hex) {
                return Value::Blob(bytes);
            }
        }
        if oid == OID_BYTEA {
            return Value::Blob(raw.to_vec());
        }
        if oid == OID_BOOL {
            return Value::Integer(if s == "t" || s == "true" || s == "1" {
                1
            } else {
                0
            });
        }
        if matches!(oid, OID_INT2 | OID_INT4 | OID_INT8) {
            if let Ok(i) = s.parse::<i64>() {
                return Value::Integer(i);
            }
        }
        Value::Text(s)
    }
}

fn encode_pg_value(val: &Value, oid: i32, fmt: i16) -> Vec<u8> {
    if fmt == 1 {
        match (val, oid) {
            (Value::Blob(b), _) => b.clone(),
            (Value::Integer(i), OID_BOOL) => vec![if *i != 0 { 1 } else { 0 }],
            (Value::Integer(i), OID_INT4) => (*i as i32).to_be_bytes().to_vec(),
            (Value::Integer(i), OID_INT2) => (*i as i16).to_be_bytes().to_vec(),
            (Value::Integer(i), OID_TEXT) => i.to_string().into_bytes(),
            (Value::Integer(i), _) => i.to_be_bytes().to_vec(),
            (Value::Real(f), _) => f.to_be_bytes().to_vec(),
            (Value::Text(s), OID_BYTEA) => {
                if let Some(hex) = s.strip_prefix("\\x") {
                    if let Some(bytes) = decode_hex(hex) {
                        return bytes;
                    }
                }
                s.as_bytes().to_vec()
            }
            (Value::Text(s), OID_TIMESTAMPTZ | OID_TIMESTAMP) => {
                let ns = parse_rfc3339_ns(s).unwrap_or(0);
                let unix_us = (ns / 1_000) as i64;
                let pg_us = unix_us.saturating_sub(PG_EPOCH_UNIX_MICROS);
                pg_us.to_be_bytes().to_vec()
            }
            (Value::Text(s), OID_INT8) => s.parse::<i64>().unwrap_or(0).to_be_bytes().to_vec(),
            (Value::Text(s), OID_INT4) => s.parse::<i32>().unwrap_or(0).to_be_bytes().to_vec(),
            (Value::Text(s), OID_BOOL) => {
                vec![if s == "1" || s == "t" || s == "true" {
                    1
                } else {
                    0
                }]
            }
            (Value::Text(s), _) => s.as_bytes().to_vec(),
            (Value::Null, _) => Vec::new(),
        }
    } else {
        match (val, oid) {
            (Value::Blob(b), _) => encode_hex_bytea(b),
            (Value::Text(s), OID_BYTEA) => {
                if s.starts_with("\\x") {
                    s.as_bytes().to_vec()
                } else {
                    encode_hex_bytea(s.as_bytes())
                }
            }
            (Value::Integer(i), OID_BOOL) => (if *i != 0 { "t" } else { "f" }).as_bytes().to_vec(),
            (Value::Integer(i), _) => i.to_string().into_bytes(),
            (Value::Real(f), _) => f.to_string().into_bytes(),
            (Value::Text(s), OID_BOOL) => (if s == "1" || s == "t" || s == "true" {
                "t"
            } else {
                "f"
            })
            .as_bytes()
            .to_vec(),
            (Value::Text(s), _) => s.as_bytes().to_vec(),
            (Value::Null, _) => Vec::new(),
        }
    }
}

fn encode_hex_bytea(b: &[u8]) -> Vec<u8> {
    let mut out = String::with_capacity(2 + b.len() * 2);
    out.push_str("\\x");
    for byte in b {
        out.push_str(&format!("{byte:02x}"));
    }
    out.into_bytes()
}

fn decode_hex(s: &str) -> Option<Vec<u8>> {
    if !s.len().is_multiple_of(2) {
        return None;
    }
    let mut out = Vec::with_capacity(s.len() / 2);
    let b = s.as_bytes();
    for i in (0..b.len()).step_by(2) {
        let hi = (b[i] as char).to_digit(16)?;
        let lo = (b[i + 1] as char).to_digit(16)?;
        out.push(((hi << 4) | lo) as u8);
    }
    Some(out)
}

// --- Postgres-to-SQLite SQL Translator ---

fn translate_pg_to_sqlite(raw: &str, schema: &str) -> TranslatedSql {
    let cleaned = strip_sql_comments(raw);
    let trimmed = cleaned.trim().trim_end_matches(';').trim();
    if trimmed.is_empty() {
        return TranslatedSql::Noop("OK");
    }
    let upper = trimmed.to_ascii_uppercase();

    // Session / privilege / partition no-ops.
    if upper.starts_with("SET ")
        || upper.starts_with("RESET ")
        || upper.starts_with("CREATE SCHEMA")
        || upper.starts_with("GRANT ")
        || upper.starts_with("REVOKE ")
        || upper.starts_with("ALTER DEFAULT PRIVILEGES")
        || upper.starts_with("LOCK TABLE ")
        || (upper.starts_with("ALTER TABLE ") && upper.contains(" OWNER TO "))
        || (upper.starts_with("CREATE UNLOGGED TABLE ") && upper.contains(" PARTITION OF "))
        || (upper.starts_with("CREATE TABLE ") && upper.contains(" PARTITION OF "))
    {
        return TranslatedSql::Noop("OK");
    }
    if upper == "SHOW SERVER_VERSION_NUM" {
        return TranslatedSql::FixedRow {
            tag: "SHOW",
            cols: vec![("server_version_num", OID_TEXT)],
            rows: vec![vec![Some(Value::Text("160000".to_string()))]],
        };
    }
    if upper.starts_with("TRUNCATE ") {
        // Rewrite `TRUNCATE [TABLE] foo` -> `DELETE FROM foo`.
        let rest = trimmed["TRUNCATE".len()..].trim();
        let rest = rest
            .strip_prefix("TABLE ")
            .or_else(|| rest.strip_prefix("table "))
            .unwrap_or(rest)
            .trim();
        let table = rest.split_whitespace().next().unwrap_or(rest);
        return TranslatedSql::Sql(format!(
            "DELETE FROM {}",
            strip_schema_prefix(table, schema)
        ));
    }

    // Rewrite Postgres-specific syntax to SQLite.
    let mut s = trimmed.to_string();
    // Strip `PARTITION BY RANGE (...)` in CREATE TABLE.
    s = strip_partition_by(&s);
    // Strip `WITH (autovacuum_enabled = off)` etc.
    s = strip_with_options(&s);
    // Strip `COLLATE "C"` / `COLLATE 'C'`.
    s = replace_ci(&s, "COLLATE \"C\"", "");
    // Strip row-level locking clauses.
    for clause in [
        "FOR NO KEY UPDATE",
        "FOR UPDATE SKIP LOCKED",
        "FOR UPDATE NOWAIT",
        "FOR UPDATE",
        "FOR SHARE",
    ] {
        s = replace_ci(&s, clause, "");
    }
    // Rewrite `information_schema.tables` to our SQLite view.
    s = replace_ci(
        &s,
        "information_schema.tables",
        "pgsim_information_schema_tables",
    );
    // Rewrite `to_regclass(expr)` to a `sqlite_master` lookup.
    s = rewrite_to_regclass(&s);
    // Rewrite Postgres identity / serial columns to SQLite INTEGER (word-bounded so
    // identifiers like `serialized_protobuf` are untouched).
    s = replace_ci(&s, "GENERATED BY DEFAULT AS IDENTITY", "");
    s = replace_ci(&s, "GENERATED ALWAYS AS IDENTITY", "");
    s = replace_ci(&s, " BIGSERIAL ", " INTEGER ");
    s = replace_ci(&s, " BIGSERIAL,", " INTEGER,");
    s = replace_ci(&s, " SERIAL ", " INTEGER ");
    s = replace_ci(&s, " SERIAL,", " INTEGER,");
    // Rewrite `clock_timestamp() + make_interval(secs => $N)` -> `pg_add_secs(clock_timestamp(), ?N)`.
    s = rewrite_make_interval(&s);
    // Strip schema qualifier `"<schema>".` / `<schema>.` (and `"public".` / `public.`).
    let quoted_schema = format!("\"{schema}\".");
    let bare_schema = format!("{schema}.");
    s = s.replace(&quoted_schema, "");
    s = s.replace(&bare_schema, "");
    if schema != "public" {
        s = s.replace("\"public\".", "");
        s = s.replace("public.", "");
    }
    // SQLite requires parentheses around function-call DEFAULT expressions.
    s = replace_ci(
        &s,
        "DEFAULT pg_current_xact_id()",
        "DEFAULT (pg_current_xact_id())",
    );
    s = replace_ci(
        &s,
        "DEFAULT clock_timestamp()",
        "DEFAULT (clock_timestamp())",
    );
    s = replace_ci(&s, "DEFAULT now()", "DEFAULT (now())");
    // Map `DEFAULT true CHECK (id)` -> `DEFAULT 1 CHECK (id)` and `WHERE id = true` -> `WHERE id = 1`.
    s = replace_ci(&s, "DEFAULT true", "DEFAULT 1");
    s = replace_ci(&s, "= true", "= 1");
    s = replace_ci(&s, "= false", "= 0");
    // Strip Postgres `::type` casts outside string literals.
    s = strip_pg_casts(&s);
    // SQLite rejects table-alias prefixes inside RETURNING (e.g. `DELETE FROM t AS a ... RETURNING a.col`).
    s = strip_returning_table_alias(&s);
    // Replace `$1`, `$2`, ... with `?1`, `?2`, ... outside string literals.
    s = replace_dollar_params(&s);

    TranslatedSql::Sql(s)
}

/// SQLite's `RETURNING` clause on `DELETE`/`UPDATE` does not accept a table alias
/// qualifier (`RETURNING t.proto` -> `RETURNING proto`).
fn strip_returning_table_alias(s: &str) -> String {
    let upper = s.to_ascii_uppercase();
    if !(upper.starts_with("DELETE ") || upper.starts_with("UPDATE ")) {
        return s.to_string();
    }
    let Some(ret_pos) = upper.rfind("RETURNING ") else {
        return s.to_string();
    };
    let (head, tail) = s.split_at(ret_pos + "RETURNING ".len());
    let mut out = String::with_capacity(s.len());
    out.push_str(head);
    let bytes = tail.as_bytes();
    let mut i = 0;
    let mut in_single = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_single {
            out.push(b as char);
            if b == b'\'' {
                if i + 1 < bytes.len() && bytes[i + 1] == b'\'' {
                    out.push('\'');
                    i += 2;
                    continue;
                }
                in_single = false;
            }
            i += 1;
            continue;
        }
        if b == b'\'' {
            in_single = true;
            out.push('\'');
            i += 1;
            continue;
        }
        // Check for `<ident>.` where the char before `<ident>` is not ident/dot.
        if (b.is_ascii_alphabetic() || b == b'_')
            && (i == 0
                || !(bytes[i - 1].is_ascii_alphanumeric()
                    || bytes[i - 1] == b'_'
                    || bytes[i - 1] == b'.'))
        {
            let mut j = i + 1;
            while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'.' {
                // Skip `<alias>.`
                i = j + 1;
                continue;
            }
        }
        out.push(b as char);
        i += 1;
    }
    out
}

fn strip_schema_prefix<'a>(ident: &'a str, schema: &str) -> &'a str {
    let quoted = format!("\"{schema}\".");
    let bare = format!("{schema}.");
    ident
        .strip_prefix(quoted.as_str())
        .or_else(|| ident.strip_prefix(bare.as_str()))
        .or_else(|| ident.strip_prefix("\"public\"."))
        .or_else(|| ident.strip_prefix("public."))
        .unwrap_or(ident)
}

fn strip_sql_comments(sql: &str) -> String {
    let mut out = String::with_capacity(sql.len());
    for line in sql.lines() {
        let mut in_str = false;
        let bytes = line.as_bytes();
        let mut i = 0;
        let mut cut = bytes.len();
        while i < bytes.len() {
            if bytes[i] == b'\'' {
                in_str = !in_str;
            } else if !in_str && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
                cut = i;
                break;
            }
            i += 1;
        }
        out.push_str(&line[..cut]);
        out.push('\n');
    }
    out
}

fn split_sql_statements(sql: &str) -> Vec<String> {
    let cleaned = strip_sql_comments(sql);
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut in_str = false;
    for ch in cleaned.chars() {
        if ch == '\'' {
            in_str = !in_str;
            cur.push(ch);
        } else if !in_str && ch == ';' {
            let t = cur.trim();
            if !t.is_empty() {
                out.push(t.to_string());
            }
            cur.clear();
        } else {
            cur.push(ch);
        }
    }
    let t = cur.trim();
    if !t.is_empty() {
        out.push(t.to_string());
    }
    out
}

fn replace_ci(haystack: &str, needle: &str, replacement: &str) -> String {
    let upper_h = haystack.to_ascii_uppercase();
    let upper_n = needle.to_ascii_uppercase();
    let mut out = String::with_capacity(haystack.len());
    let mut pos = 0;
    while let Some(idx) = upper_h[pos..].find(&upper_n) {
        out.push_str(&haystack[pos..pos + idx]);
        out.push_str(replacement);
        pos += idx + needle.len();
    }
    out.push_str(&haystack[pos..]);
    out
}

fn strip_partition_by(s: &str) -> String {
    let upper = s.to_ascii_uppercase();
    let Some(idx) = upper.find("PARTITION BY ") else {
        return s.to_string();
    };
    let mut end = idx + "PARTITION BY ".len();
    let bytes = s.as_bytes();
    let mut depth = 0i32;
    let mut saw_paren = false;
    while end < bytes.len() {
        if bytes[end] == b'(' {
            depth += 1;
            saw_paren = true;
        } else if bytes[end] == b')' {
            depth -= 1;
            if saw_paren && depth == 0 {
                end += 1;
                break;
            }
        }
        end += 1;
    }
    format!("{}{}", &s[..idx], &s[end..])
}

fn strip_with_options(s: &str) -> String {
    let upper = s.to_ascii_uppercase();
    let Some(idx) = upper.find("WITH (") else {
        return s.to_string();
    };
    // Only strip trailing storage-parameter WITH (...), not CTE `WITH foo AS (...)`.
    if upper.trim_start().starts_with("WITH ") {
        return s.to_string();
    }
    let mut end = idx + "WITH (".len();
    let bytes = s.as_bytes();
    let mut depth = 1i32;
    while end < bytes.len() && depth > 0 {
        if bytes[end] == b'(' {
            depth += 1;
        } else if bytes[end] == b')' {
            depth -= 1;
        }
        end += 1;
    }
    format!("{}{}", &s[..idx], &s[end..])
}

fn rewrite_make_interval(s: &str) -> String {
    let needle = "clock_timestamp() + make_interval(secs => ";
    let lower = s.to_ascii_lowercase();
    let mut out = String::with_capacity(s.len());
    let mut pos = 0;
    while let Some(idx) = lower[pos..].find(needle) {
        out.push_str(&s[pos..pos + idx]);
        let arg_start = pos + idx + needle.len();
        if let Some(close) = s[arg_start..].find(')') {
            let arg = s[arg_start..arg_start + close].trim();
            out.push_str("pg_add_secs(clock_timestamp(), ");
            out.push_str(arg);
            out.push(')');
            pos = arg_start + close + 1;
        } else {
            out.push_str(&s[pos + idx..]);
            return out;
        }
    }
    out.push_str(&s[pos..]);
    out
}

fn rewrite_to_regclass(s: &str) -> String {
    let needle = "to_regclass(";
    let lower = s.to_ascii_lowercase();
    let mut out = String::with_capacity(s.len());
    let mut pos = 0;
    while let Some(idx) = lower[pos..].find(needle) {
        out.push_str(&s[pos..pos + idx]);
        let arg_start = pos + idx + needle.len();
        if let Some(close) = s[arg_start..].find(')') {
            let arg = s[arg_start..arg_start + close].trim();
            out.push_str("(SELECT name FROM sqlite_master WHERE type = 'table' AND name = ");
            out.push_str(arg);
            out.push(')');
            pos = arg_start + close + 1;
        } else {
            out.push_str(&s[pos + idx..]);
            return out;
        }
    }
    out.push_str(&s[pos..]);
    out
}

fn strip_pg_casts(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    let mut in_str = false;
    while i < bytes.len() {
        if bytes[i] == b'\'' {
            in_str = !in_str;
            out.push('\'');
            i += 1;
        } else if !in_str
            && bytes[i] == b'$'
            && i + 1 < bytes.len()
            && bytes[i + 1].is_ascii_digit()
        {
            let param_start = i;
            i += 1;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            let param = &s[param_start..i];
            if i + 1 < bytes.len() && bytes[i] == b':' && bytes[i + 1] == b':' {
                let type_start = i + 2;
                let mut type_end = type_start;
                while type_end < bytes.len()
                    && (bytes[type_end].is_ascii_alphanumeric()
                        || bytes[type_end] == b'_'
                        || bytes[type_end] == b'"'
                        || bytes[type_end] == b'['
                        || bytes[type_end] == b']')
                {
                    type_end += 1;
                }
                let ty = s[type_start..type_end].to_ascii_lowercase();
                if matches!(
                    ty.as_str(),
                    "bigint" | "int" | "integer" | "int4" | "int8" | "xid8" | "smallint" | "int2"
                ) {
                    out.push_str("CAST(");
                    out.push_str(param);
                    out.push_str(" AS INTEGER)");
                } else {
                    out.push_str(param);
                }
                i = type_end;
            } else {
                out.push_str(param);
            }
        } else if !in_str && i + 1 < bytes.len() && bytes[i] == b':' && bytes[i + 1] == b':' {
            i += 2;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric()
                    || bytes[i] == b'_'
                    || bytes[i] == b'"'
                    || bytes[i] == b'['
                    || bytes[i] == b']')
            {
                i += 1;
            }
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

fn replace_dollar_params(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    let mut in_str = false;
    while i < bytes.len() {
        if bytes[i] == b'\'' {
            in_str = !in_str;
            out.push('\'');
            i += 1;
        } else if !in_str
            && bytes[i] == b'$'
            && i + 1 < bytes.len()
            && bytes[i + 1].is_ascii_digit()
        {
            out.push('?');
            i += 1;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                out.push(bytes[i] as char);
                i += 1;
            }
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

// --- Wire Protocol Encoding Helpers ---

fn read_cstr(buf: &[u8], start: usize) -> (String, usize) {
    let mut end = start;
    while end < buf.len() && buf[end] != 0 {
        end += 1;
    }
    let s = String::from_utf8_lossy(&buf[start..end]).into_owned();
    (s, (end + 1).min(buf.len()))
}

fn write_simple_msg(out: &mut Vec<u8>, tag: u8) {
    out.push(tag);
    out.extend_from_slice(&4u32.to_be_bytes());
}

fn write_auth_ok(out: &mut Vec<u8>) {
    out.push(b'R');
    out.extend_from_slice(&8u32.to_be_bytes());
    out.extend_from_slice(&0u32.to_be_bytes());
}

fn write_param_status(out: &mut Vec<u8>, k: &str, v: &str) {
    let len = 4 + k.len() + 1 + v.len() + 1;
    out.push(b'S');
    out.extend_from_slice(&(len as u32).to_be_bytes());
    out.extend_from_slice(k.as_bytes());
    out.push(0);
    out.extend_from_slice(v.as_bytes());
    out.push(0);
}

fn write_backend_key_data(out: &mut Vec<u8>, pid: i32, secret: i32) {
    out.push(b'K');
    out.extend_from_slice(&12u32.to_be_bytes());
    out.extend_from_slice(&pid.to_be_bytes());
    out.extend_from_slice(&secret.to_be_bytes());
}

fn write_ready_for_query(out: &mut Vec<u8>, status: u8) {
    out.push(b'Z');
    out.extend_from_slice(&5u32.to_be_bytes());
    out.push(status);
}

fn write_empty_query(out: &mut Vec<u8>) {
    write_simple_msg(out, b'I');
}

fn write_command_complete(out: &mut Vec<u8>, tag: &str) {
    let len = 4 + tag.len() + 1;
    out.push(b'C');
    out.extend_from_slice(&(len as u32).to_be_bytes());
    out.extend_from_slice(tag.as_bytes());
    out.push(0);
}

fn write_param_desc(out: &mut Vec<u8>, oids: &[i32]) {
    let len = 4 + 2 + oids.len() * 4;
    out.push(b't');
    out.extend_from_slice(&(len as u32).to_be_bytes());
    out.extend_from_slice(&(oids.len() as i16).to_be_bytes());
    for &oid in oids {
        out.extend_from_slice(&oid.to_be_bytes());
    }
}

fn write_row_desc(out: &mut Vec<u8>, cols: &[(String, i32, i16)]) {
    let mut payload = Vec::new();
    payload.extend_from_slice(&(cols.len() as i16).to_be_bytes());
    for (name, oid, fmt) in cols {
        payload.extend_from_slice(name.as_bytes());
        payload.push(0);
        payload.extend_from_slice(&0i32.to_be_bytes()); // table OID
        payload.extend_from_slice(&0i16.to_be_bytes()); // attr num
        payload.extend_from_slice(&oid.to_be_bytes()); // type OID
        payload.extend_from_slice(&(-1i16).to_be_bytes()); // type size
        payload.extend_from_slice(&(-1i32).to_be_bytes()); // type mod
        payload.extend_from_slice(&fmt.to_be_bytes()); // format code
    }
    out.push(b'T');
    out.extend_from_slice(&((4 + payload.len()) as u32).to_be_bytes());
    out.extend_from_slice(&payload);
}

fn write_data_row(out: &mut Vec<u8>, cols: &[Option<Vec<u8>>]) {
    let mut payload = Vec::new();
    payload.extend_from_slice(&(cols.len() as i16).to_be_bytes());
    for col in cols {
        match col {
            None => payload.extend_from_slice(&(-1i32).to_be_bytes()),
            Some(bytes) => {
                payload.extend_from_slice(&(bytes.len() as i32).to_be_bytes());
                payload.extend_from_slice(bytes);
            }
        }
    }
    out.push(b'D');
    out.extend_from_slice(&((4 + payload.len()) as u32).to_be_bytes());
    out.extend_from_slice(&payload);
}

fn write_error(out: &mut Vec<u8>, sqlstate: &str, message: &str) {
    let mut payload = Vec::new();
    payload.push(b'S');
    payload.extend_from_slice(b"ERROR\0");
    payload.push(b'C');
    payload.extend_from_slice(sqlstate.as_bytes());
    payload.push(0);
    payload.push(b'M');
    payload.extend_from_slice(message.as_bytes());
    payload.push(0);
    payload.push(0);
    out.push(b'E');
    out.extend_from_slice(&((4 + payload.len()) as u32).to_be_bytes());
    out.extend_from_slice(&payload);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pgsim_sql_translation_catalog_and_virtual_clock() {
        let boot_ns = 1_798_761_600_000_000_000u64;
        let now_ns = Arc::new(AtomicU64::new(boot_ns));
        let next_xid = Arc::new(AtomicU64::new(100));
        let xmin_pin = Arc::new(AtomicU64::new(0));
        let xact_locks = Arc::new(Mutex::new(HashMap::new()));
        let session_locks = Arc::new(Mutex::new(HashMap::new()));
        let uri = "file:pgsim_unit_test?mode=memory&cache=shared";
        let schema = "myschema";
        let db = open_sqlite_conn(
            uri,
            1,
            schema,
            boot_ns,
            &now_ns,
            &next_xid,
            &xmin_pin,
            &xact_locks,
            &session_locks,
        )
        .unwrap();
        init_pg_catalog(&db, schema).unwrap();

        let ns_exists: i64 = db
            .query_row(
                "SELECT EXISTS (SELECT 1 FROM pg_namespace WHERE nspname = ?1)",
                rusqlite::params![schema],
                |r| r.get(0),
            )
            .unwrap();
        assert_eq!(ns_exists, 1);

        let cur_schema: String = db
            .query_row("SELECT current_schema()", [], |r| r.get(0))
            .unwrap();
        assert_eq!(cur_schema, schema);

        let greatest_val: i64 = db
            .query_row("SELECT GREATEST(5, '12', 3)", [], |r| r.get(0))
            .unwrap();
        assert_eq!(greatest_val, 12);

        // Ensure `SERIAL` type rewrite does not corrupt `serialized_protobuf`.
        let translated = match translate_pg_to_sqlite(
            "SELECT serialized_protobuf FROM \"myschema\".items WHERE store = $1",
            schema,
        ) {
            TranslatedSql::Sql(s) => s,
            other => panic!("unexpected {other:?}"),
        };
        assert!(
            translated.contains("serialized_protobuf"),
            "serialized_protobuf was corrupted: {translated}"
        );
        assert!(
            !translated.contains("myschema."),
            "schema qualifier was not stripped: {translated}"
        );

        // Exercise DDL + make_interval + pg_current_xact_id + pin_xmin.
        let ddl = "
            CREATE TABLE \"myschema\".leases (
                key TEXT PRIMARY KEY,
                token TEXT NOT NULL,
                expires_at TIMESTAMPTZ NOT NULL
            );
            CREATE TABLE \"myschema\".outbox (
                id BIGSERIAL PRIMARY KEY,
                xid xid8 NOT NULL DEFAULT pg_current_xact_id(),
                payload BYTEA NOT NULL
            );
        ";
        for stmt in split_sql_statements(ddl) {
            if let TranslatedSql::Sql(s) = translate_pg_to_sqlite(&stmt, schema) {
                db.execute_batch(&s).unwrap();
            }
        }
        let lease_sql = match translate_pg_to_sqlite(
            "INSERT INTO \"myschema\".leases (key, token, expires_at) VALUES ($1, $2, clock_timestamp() + make_interval(secs => $3)) ON CONFLICT (key) DO UPDATE SET token = $2",
            schema,
        ) {
            TranslatedSql::Sql(s) => s,
            other => panic!("unexpected {other:?}"),
        };
        db.execute(&lease_sql, rusqlite::params!["k1", "tok1", 30i64])
            .unwrap();
        let exp: String = db
            .query_row("SELECT expires_at FROM leases WHERE key = 'k1'", [], |r| {
                r.get(0)
            })
            .unwrap();
        assert_eq!(exp, "2027-01-01T00:00:30.000000Z");

        db.execute(
            "INSERT INTO outbox (payload) VALUES (?1)",
            rusqlite::params![vec![9u8, 8, 7]],
        )
        .unwrap();
        let xid: i64 = db
            .query_row("SELECT xid FROM outbox LIMIT 1", [], |r| r.get(0))
            .unwrap();
        assert!(xid >= 100);

        xmin_pin.store(100, Ordering::Relaxed);
        let snap: i64 = db
            .query_row("SELECT pg_snapshot_xmin(pg_current_snapshot())", [], |r| {
                r.get(0)
            })
            .unwrap();
        assert_eq!(snap, 100);
    }

    #[test]
    fn pgsim_wire_protocol_roundtrip_over_virtual_net() {
        let engine = uatu::cluster::Cluster::new_engine().unwrap();
        let cluster = uatu::cluster::Cluster::new(engine, 1);
        let shared = cluster.shared();
        let mut pg = PgSim::new(&shared, "10.96.0.3:5432").unwrap();

        let cid = shared
            .lock()
            .unwrap()
            .net
            .connect("client", "10.96.0.3:5432");
        assert!(cid >= 0);

        // StartupMessage (protocol 3.0, user=postgres, database=postgres).
        let mut startup = Vec::new();
        let mut body = Vec::new();
        body.extend_from_slice(&196_608u32.to_be_bytes());
        body.extend_from_slice(b"user\0postgres\0database\0postgres\0\0");
        startup.extend_from_slice(&((4 + body.len()) as u32).to_be_bytes());
        startup.extend_from_slice(&body);
        assert!(shared.lock().unwrap().net.write("client", cid, &startup) > 0);
        pg.poll(&shared);

        let mut buf = [0u8; 4096];
        let n = shared.lock().unwrap().net.read("client", cid, &mut buf);
        assert!(n > 0);
        // Should end with ReadyForQuery ('Z', len=5, 'I').
        let resp = &buf[..n as usize];
        assert!(resp.ends_with(&[b'Z', 0, 0, 0, 5, b'I']));

        // Simple query: SELECT 42;
        let sql = b"SELECT 42\0";
        let mut q = vec![b'Q'];
        q.extend_from_slice(&((4 + sql.len()) as u32).to_be_bytes());
        q.extend_from_slice(sql);
        assert!(shared.lock().unwrap().net.write("client", cid, &q) > 0);
        pg.poll(&shared);

        let n = shared.lock().unwrap().net.read("client", cid, &mut buf);
        assert!(n > 0);
        let resp = &buf[..n as usize];
        assert!(resp.windows(2).any(|w| w == b"42"));
        assert!(resp.ends_with(&[b'Z', 0, 0, 0, 5, b'I']));
        assert_eq!(pg.queries_executed, 1);
    }
}
