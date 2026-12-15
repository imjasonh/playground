//! High-level Sans-I/O and synchronous SQLite database driver (`LtxDatabase`),
//! group-committed write batcher, CoW/`schema_only` branching, and 4-phase
//! online shadow-table Deploy Request state machine.

use crate::cache::EngineMetrics;
use crate::cache::FrameKey;
use crate::metrics::Telemetry;
use crate::pagemap::encode_metadata;
use crate::pagemap::validate_branch_name;
use crate::pagemap::BranchRef;
use crate::pagemap::RefState;
use crate::pagemap::SegmentMeta;
use crate::schema_diff::plan_3way_schema_deploy;
use crate::schema_diff::quote_ident;
use crate::schema_diff::DeployDiffRow;
use crate::schema_diff::DeployPlan;
use crate::schema_diff::SchemaObject;
use crate::sequencer::read_metadata;
use crate::sequencer::BranchState;
use crate::sequencer::GcReport;
use crate::sequencer::NodeConfig;
use crate::sequencer::NodeEngine;
use crate::sequencer::PreDeployPin;
use crate::sequencer::SequencerError;
use crate::store::poll_immediate;
use crate::store::AsyncObjectStore;
use crate::store::CasWriteOutcome;
use crate::store::PutCondition;
use crate::store::SyncAsAsyncStore;
use crate::store::SyncObjectStore;
use crate::vfs::refresh_cached_branch_in_ctx;
use crate::vfs::register_context;
use crate::vfs::register_ltx_vfs;
use crate::vfs::unregister_context;
use crate::vfs::SharedVfsContext;
use libsqlite3_sys as ffi;
use serde::Deserialize;
use serde::Serialize;
use std::ffi::c_char;
use std::ffi::c_int;
use std::ffi::CStr;
use std::ffi::CString;
use std::fmt;
use std::ptr;
use std::sync::Arc;
use std::sync::Mutex;

pub const DEFAULT_GROUP_COMMIT_MAX_BYTES: usize = 256 * 1024;
pub const DEFAULT_SHADOW_BACKFILL_CHUNK: usize = 1_000;

/// How many times branch creation tries to mark the ref of a fork that failed
/// its GC check as abandoned.
const FORK_UNDO_ATTEMPTS: usize = 3;

/// How long a copy-on-write fork has to check its segments and make its ref a
/// branch. After that, a GC sweep or another fork with the same name replaces
/// the ref.
const FORK_PENDING_MS: i64 = 60_000;

/// Hydration rounds in a row that may stage no new page before a statement
/// gives up on its cold misses. Each round fetches the pages one run of the
/// statement missed, so a scan over pages in many segments takes as many
/// rounds as segments. A round that stages a page makes progress, and a
/// statement touches finitely many pages, so only rounds without progress
/// need a bound.
const MAX_IDLE_HYDRATION_ROUNDS: usize = 8;

/// Writes `new_ref`, the first ref of a branch or of a fork in progress, at
/// `ref_key` and returns the ref's ETag.
///
/// The write needs the name to be free, or held by a ref that a failed or
/// crashed fork left behind.
async fn claim_branch_ref<S: AsyncObjectStore + ?Sized>(
    store: &S,
    ref_key: &str,
    new_ref: &BranchRef,
    now_ms: i64,
) -> Result<String, EngineError> {
    let exists =
        || EngineError::Sequencer(SequencerError::BranchAlreadyExists(new_ref.branch.clone()));
    let created = store
        .put_conditional(
            ref_key,
            encode_metadata(new_ref),
            PutCondition::IfNoneMatchStar,
            now_ms,
        )
        .await
        .map_err(SequencerError::from)?;
    if let CasWriteOutcome::Committed(meta) = created {
        return Ok(meta.etag);
    }
    let Some((left_behind, meta)) = read_metadata::<BranchRef, S>(store, ref_key).await? else {
        return Err(exists());
    };
    if !left_behind.is_replaceable(now_ms) {
        return Err(exists());
    }
    let replaced = store
        .put_conditional(
            ref_key,
            encode_metadata(new_ref),
            PutCondition::IfMatch(meta.etag),
            now_ms,
        )
        .await
        .map_err(SequencerError::from)?;
    match replaced {
        CasWriteOutcome::Committed(meta) => Ok(meta.etag),
        CasWriteOutcome::PreconditionFailed { .. } => Err(exists()),
    }
}

/// SQL cell value returned by [`LtxDatabase::query_async`] and [`LtxDatabase::query_sync`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum SqlValue {
    Null,
    Integer(i64),
    Real(f64),
    Text(String),
    Blob(Vec<u8>),
}

impl fmt::Display for SqlValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Null => write!(f, "NULL"),
            Self::Integer(v) => write!(f, "{v}"),
            Self::Real(v) => write!(f, "{v}"),
            Self::Text(s) => write!(f, "{s}"),
            Self::Blob(b) => write!(f, "<blob {}B>", b.len()),
        }
    }
}

/// Structured result of executing one or more SQL statements.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct QueryResult {
    pub columns: Vec<String>,
    pub rows: Vec<Vec<SqlValue>>,
    pub changes: u64,
    pub tip_txid: u64,
    pub active_branch: String,
}

/// The connection pragmas that [`SessionState`] reports, with the value each has when a
/// connection opens. Each one changes how later statements behave, so a request that sets one
/// would change the next request's results.
const SESSION_PRAGMA_DEFAULTS: [(&str, i64); 7] = [
    ("foreign_keys", 1),
    ("recursive_triggers", 0),
    ("ignore_check_constraints", 0),
    ("query_only", 0),
    ("writable_schema", 0),
    ("defer_foreign_keys", 0),
    ("read_uncommitted", 0),
];

/// What a connection carries from one request to the next. See
/// [`LtxDatabase::session_state`].
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SessionState {
    /// A transaction or savepoint is open.
    pub in_transaction: bool,
    /// The schema names of attached databases, other than `main` and `temp`.
    pub attached: Vec<String>,
    /// Tables, indexes, views, and triggers in the `temp` schema.
    pub temp_objects: u64,
    /// The value of each pragma in `SESSION_PRAGMA_DEFAULTS`.
    pub pragmas: Vec<(String, i64)>,
}

/// Outcome of a group-committed batch of write transactions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GroupCommitResult {
    pub committed_txs: usize,
    pub tip_txid: u64,
    pub batches_flushed: u64,
    pub unique_pages_written: u64,
    pub dirty_pages_coalesced: u64,
}

/// Branch creation mode for `ltx_create_branch`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BranchMode {
    /// `O(1)` manifest pointer copy sharing parent LTX segments.
    Cow,
    /// Fresh `txid = 1` segment containing only the parent's `sqlite_schema` DDL.
    SchemaOnly,
}

impl BranchMode {
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "" | "cow" | "full" => Ok(Self::Cow),
            "schema_only" | "schema-only" => Ok(Self::SchemaOnly),
            other => Err(format!(
                "unsupported branch mode '{other}' (expected 'cow' or 'schema_only')"
            )),
        }
    }
}

/// Summary returned by `ltx_deploy_branch`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeployOutcome {
    pub source_branch: String,
    pub target_branch: String,
    pub applied_changes: usize,
    pub shadow_tables_copied: usize,
    pub backfill_batches: usize,
    pub new_tip_txid: u64,
    pub pre_deploy_manifest: String,
}

/// Unified error type for SQL execution, VFS hydration, CAS fencing, and schema promotion.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EngineError {
    Sqlite {
        code: i32,
        message: String,
    },
    Sequencer(SequencerError),
    SchemaConflict(String),
    StaleRead {
        required_txid: u64,
        actual_txid: u64,
    },
    InvalidArgument(String),
}

impl fmt::Display for EngineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Sqlite { code, message } => write!(f, "SQLite error ({code}): {message}"),
            Self::Sequencer(e) => write!(f, "{e}"),
            Self::SchemaConflict(msg) => write!(f, "deploy schema conflict: {msg}"),
            Self::StaleRead {
                required_txid,
                actual_txid,
            } => write!(
                f,
                "cannot satisfy min_txid {required_txid} (branch tip is {actual_txid})"
            ),
            Self::InvalidArgument(msg) => write!(f, "{msg}"),
        }
    }
}

impl std::error::Error for EngineError {}

impl From<SequencerError> for EngineError {
    fn from(e: SequencerError) -> Self {
        Self::Sequencer(e)
    }
}

/// How long a branch remembers an idempotency key: 24 hours. A retry with the key after
/// that runs the request again.
pub const IDEMPOTENCY_KEY_TTL_MS: i64 = 24 * 60 * 60 * 1000;

/// The reserved table that records each idempotency key with the result of its request.
/// Schema extraction, schema-only branches, and deploys leave out `_ltx_` names.
const IDEMPOTENCY_TABLE: &str = "_ltx_idempotency";

/// The most expired idempotency keys that one recording write prunes.
const IDEMPOTENCY_PRUNE_BATCH: usize = 64;

/// Checks that an idempotency key is 1 to 128 characters from `[A-Za-z0-9._:-]`, such as a
/// UUID.
pub fn validate_idempotency_key(key: &str) -> Result<(), String> {
    if key.is_empty() || key.len() > 128 {
        return Err(format!(
            "idempotency key must be 1..=128 characters, got length {}",
            key.len()
        ));
    }
    if !key
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b':' | b'-'))
    {
        return Err("idempotency key contains characters outside [A-Za-z0-9._:-]".to_string());
    }
    Ok(())
}

/// Puts the VFS in group commit mode, so that every transaction a request commits joins one
/// batch per branch, until it drops.
struct GroupCommitScope(Arc<Mutex<SharedVfsContext>>);

impl GroupCommitScope {
    fn start(ctx: &Arc<Mutex<SharedVfsContext>>) -> Self {
        let mut g = ctx.lock().expect("SharedVfsContext mutex");
        g.group_commit_mode = true;
        g.group_batches.clear();
        drop(g);
        Self(Arc::clone(ctx))
    }
}

impl Drop for GroupCommitScope {
    fn drop(&mut self) {
        self.0
            .lock()
            .expect("SharedVfsContext mutex")
            .group_commit_mode = false;
    }
}

struct RawSqliteConn {
    db: *mut ffi::sqlite3,
}

// SAFETY: Every `LtxDatabase` accesses its `sqlite3*` handle sequentially under exclusive `&mut self`.
unsafe impl Send for RawSqliteConn {}

impl Drop for RawSqliteConn {
    fn drop(&mut self) {
        if !self.db.is_null() {
            // SAFETY: Valid `sqlite3*` opened via `sqlite3_open_v2`.
            unsafe {
                ffi::sqlite3_close(self.db);
            }
            self.db = ptr::null_mut();
        }
    }
}

fn sqlite_errmsg(db: *mut ffi::sqlite3) -> String {
    if db.is_null() {
        return "null sqlite3 handle".to_string();
    }
    // SAFETY: `db` is a live `sqlite3*`.
    let ptr = unsafe { ffi::sqlite3_errmsg(db) };
    if ptr.is_null() {
        "unknown SQLite error".to_string()
    } else {
        // SAFETY: `sqlite3_errmsg` returns a NUL-terminated string.
        unsafe { CStr::from_ptr(ptr) }
            .to_string_lossy()
            .into_owned()
    }
}

/// Starts the message of the error that `_ltx_deploy_assert` raises.
const DEPLOY_ASSERT_PREFIX: &str = "deploy cutover";

/// SQL function `_ltx_deploy_assert(ok, message)`, which fails the statement
/// with `message` when `ok` is false.
unsafe extern "C" fn deploy_assert(
    ctx: *mut ffi::sqlite3_context,
    _argc: c_int,
    argv: *mut *mut ffi::sqlite3_value,
) {
    // SAFETY: SQLite passes the two arguments the function is registered with.
    unsafe {
        if ffi::sqlite3_value_int64(*argv) != 0 {
            ffi::sqlite3_result_null(ctx);
            return;
        }
        let message = ffi::sqlite3_value_text(*argv.add(1));
        if message.is_null() {
            ffi::sqlite3_result_error(ctx, c"deploy cutover check failed".as_ptr(), -1);
        } else {
            ffi::sqlite3_result_error(ctx, message as *const c_char, -1);
        }
    }
}

fn register_deploy_assert(db: *mut ffi::sqlite3) -> Result<(), EngineError> {
    // SAFETY: `db` is an open connection, and the function keeps no user data.
    let rc = unsafe {
        ffi::sqlite3_create_function_v2(
            db,
            c"_ltx_deploy_assert".as_ptr(),
            2,
            ffi::SQLITE_UTF8,
            ptr::null_mut(),
            Some(deploy_assert),
            None,
            None,
            None,
        )
    };
    if rc != ffi::SQLITE_OK {
        return Err(EngineError::Sqlite {
            code: rc,
            message: "failed to register _ltx_deploy_assert".to_string(),
        });
    }
    Ok(())
}

/// SQL that drops the shadow tables and sync triggers of `plan`.
fn shadow_cleanup_sql(plan: &DeployPlan) -> String {
    let mut cleanup = String::from("BEGIN IMMEDIATE;");
    for st in &plan.shadow_tables {
        cleanup.push_str(&format!(
            " DROP TRIGGER IF EXISTS {}; DROP TRIGGER IF EXISTS {}; DROP TRIGGER IF EXISTS {}; DROP TABLE IF EXISTS {};",
            quote_ident(&format!("_ltx_trg_ins_{}", st.table_name)),
            quote_ident(&format!("_ltx_trg_upd_{}", st.table_name)),
            quote_ident(&format!("_ltx_trg_del_{}", st.table_name)),
            quote_ident(&st.shadow_name),
        ));
    }
    cleanup.push_str(" COMMIT;");
    cleanup
}

fn exec_raw_step_multi(db: *mut ffi::sqlite3, sql: &str) -> Result<QueryResult, (i32, String)> {
    exec_raw_step_multi_outcome(db, sql).map(|outcome| outcome.result)
}

/// The result of running SQL, and whether every statement in it was read-only.
struct ExecOutcome {
    result: QueryResult,
    /// True when SQLite reports that no statement writes the database file, so
    /// running the SQL again changes nothing.
    read_only: bool,
}

fn exec_raw_step_multi_outcome(
    db: *mut ffi::sqlite3,
    sql: &str,
) -> Result<ExecOutcome, (i32, String)> {
    let c_sql = CString::new(sql).map_err(|_| {
        (
            ffi::SQLITE_MISUSE,
            "SQL string contains interior NUL byte".to_string(),
        )
    })?;
    let mut columns = Vec::new();
    let mut rows = Vec::new();
    let mut total_changes = 0u64;
    let mut read_only = true;

    let mut z_sql = c_sql.as_ptr();
    loop {
        // Skip leading whitespace before preparing next statement.
        // SAFETY: `z_sql` points inside `c_sql`'s NUL-terminated buffer.
        unsafe {
            while (*z_sql as u8).is_ascii_whitespace() {
                z_sql = z_sql.add(1);
            }
            if *z_sql == 0 {
                break;
            }
        }

        let mut stmt: *mut ffi::sqlite3_stmt = ptr::null_mut();
        let mut z_tail: *const c_char = ptr::null();
        // SAFETY: Preparing one statement from NUL-terminated `z_sql`.
        let rc = unsafe { ffi::sqlite3_prepare_v2(db, z_sql, -1, &mut stmt, &mut z_tail) };
        if rc != ffi::SQLITE_OK {
            return Err((rc, sqlite_errmsg(db)));
        }
        if stmt.is_null() {
            if z_tail.is_null() || z_tail == z_sql {
                break;
            }
            z_sql = z_tail;
            continue;
        }

        // SAFETY: `stmt` is non-null until finalized below.
        read_only &= unsafe { ffi::sqlite3_stmt_readonly(stmt) } != 0;
        // SAFETY: `stmt` is non-null until finalized below.
        let col_count = unsafe { ffi::sqlite3_column_count(stmt) } as usize;
        let mut stmt_cols = Vec::with_capacity(col_count);
        for c in 0..col_count {
            // SAFETY: `c < col_count`.
            let cname_ptr = unsafe { ffi::sqlite3_column_name(stmt, c as c_int) };
            let cname = if cname_ptr.is_null() {
                format!("col_{c}")
            } else {
                // SAFETY: NUL-terminated column name owned by `stmt`.
                unsafe { CStr::from_ptr(cname_ptr) }
                    .to_string_lossy()
                    .into_owned()
            };
            stmt_cols.push(cname);
        }
        if !stmt_cols.is_empty() {
            columns = stmt_cols;
            rows.clear();
        }

        // SAFETY: Total changes prior to stepping this statement.
        let before_changes = unsafe { ffi::sqlite3_total_changes64(db) };
        let mut step_err: Option<(i32, String)> = None;
        loop {
            // SAFETY: Stepping valid prepared statement.
            let step_rc = unsafe { ffi::sqlite3_step(stmt) };
            if step_rc == ffi::SQLITE_ROW {
                let mut row = Vec::with_capacity(col_count);
                for c in 0..col_count {
                    let ci = c as c_int;
                    // SAFETY: Reading column `ci` on a valid `SQLITE_ROW`.
                    let val = unsafe {
                        match ffi::sqlite3_column_type(stmt, ci) {
                            ffi::SQLITE_NULL => SqlValue::Null,
                            ffi::SQLITE_INTEGER => {
                                SqlValue::Integer(ffi::sqlite3_column_int64(stmt, ci))
                            }
                            ffi::SQLITE_FLOAT => {
                                SqlValue::Real(ffi::sqlite3_column_double(stmt, ci))
                            }
                            ffi::SQLITE_TEXT => {
                                let p = ffi::sqlite3_column_text(stmt, ci);
                                let n = ffi::sqlite3_column_bytes(stmt, ci) as usize;
                                if p.is_null() || n == 0 {
                                    SqlValue::Text(String::new())
                                } else {
                                    let bytes = std::slice::from_raw_parts(p, n);
                                    SqlValue::Text(String::from_utf8_lossy(bytes).into_owned())
                                }
                            }
                            _ => {
                                let p = ffi::sqlite3_column_blob(stmt, ci) as *const u8;
                                let n = ffi::sqlite3_column_bytes(stmt, ci) as usize;
                                if p.is_null() || n == 0 {
                                    SqlValue::Blob(Vec::new())
                                } else {
                                    SqlValue::Blob(std::slice::from_raw_parts(p, n).to_vec())
                                }
                            }
                        }
                    };
                    row.push(val);
                }
                rows.push(row);
            } else if step_rc == ffi::SQLITE_DONE {
                break;
            } else {
                step_err = Some((step_rc, sqlite_errmsg(db)));
                break;
            }
        }
        // SAFETY: Always finalize statement to release all `xFetch` pins before inspecting errors.
        unsafe {
            ffi::sqlite3_finalize(stmt);
        }
        if let Some(err) = step_err {
            return Err(err);
        }
        // SAFETY: Computing delta changes for this statement.
        let after_changes = unsafe { ffi::sqlite3_total_changes64(db) };
        if after_changes >= before_changes {
            total_changes += (after_changes - before_changes) as u64;
        }

        if z_tail.is_null() || z_tail == z_sql {
            break;
        }
        z_sql = z_tail;
    }

    Ok(ExecOutcome {
        result: QueryResult {
            columns,
            rows,
            changes: total_changes,
            tip_txid: 0,
            active_branch: String::new(),
        },
        read_only,
    })
}

fn sqlite_in_autocommit(db: *mut ffi::sqlite3) -> bool {
    // SAFETY: `db` is a valid open connection.
    unsafe { ffi::sqlite3_get_autocommit(db) != 0 }
}

fn open_raw_connection(
    db_filename: &str,
    ctx_id: u64,
    branch: &str,
    snapshot_txid: Option<u64>,
    page_size: u32,
    read_only: bool,
) -> Result<RawSqliteConn, EngineError> {
    register_ltx_vfs(false).map_err(|code| EngineError::Sqlite {
        code,
        message: "failed to register ltx VFS".to_string(),
    })?;

    let mut uri = format!("file:{db_filename}?vfs=ltx&ctx={ctx_id}&branch={branch}");
    if let Some(txid) = snapshot_txid {
        uri.push_str(&format!("&txid={txid}"));
    }
    let c_uri = CString::new(uri).map_err(|_| {
        EngineError::InvalidArgument("database URI contains interior NUL".to_string())
    })?;
    let mut flags = ffi::SQLITE_OPEN_URI | ffi::SQLITE_OPEN_NOMUTEX;
    if read_only || snapshot_txid.is_some() {
        flags |= ffi::SQLITE_OPEN_READONLY;
    } else {
        flags |= ffi::SQLITE_OPEN_READWRITE | ffi::SQLITE_OPEN_CREATE;
    }

    let mut raw_db: *mut ffi::sqlite3 = ptr::null_mut();
    // SAFETY: Opening SQLite connection with `"ltx"` VFS and valid URI string.
    let rc = unsafe { ffi::sqlite3_open_v2(c_uri.as_ptr(), &mut raw_db, flags, ptr::null()) };
    if rc != ffi::SQLITE_OK {
        let msg = sqlite_errmsg(raw_db);
        if !raw_db.is_null() {
            // SAFETY: Close partially initialized handle on error.
            unsafe {
                ffi::sqlite3_close(raw_db);
            }
        }
        return Err(EngineError::Sqlite {
            code: rc,
            message: msg,
        });
    }
    let conn = RawSqliteConn { db: raw_db };

    let init_pragmas = format!(
        "PRAGMA page_size = {page_size}; PRAGMA journal_mode = MEMORY; PRAGMA temp_store = MEMORY; PRAGMA synchronous = FULL; PRAGMA foreign_keys = ON; PRAGMA mmap_size = 268435456;"
    );
    exec_raw_step_multi(conn.db, &init_pragmas)
        .map_err(|(code, message)| EngineError::Sqlite { code, message })?;
    // SAFETY: `conn.db` was just opened above by `sqlite3_open_v2`.
    unsafe {
        crate::sql_ext::register_ltx_sql_functions(conn.db, Some(ctx_id))?;
    }

    Ok(conn)
}

/// Stateless-compute SQLite engine backed by object storage via the `"ltx"` VFS.
pub struct LtxDatabase {
    ctx_id: u64,
    db_filename: String,
    ctx: Arc<Mutex<SharedVfsContext>>,
    conn: Option<RawSqliteConn>,
    synced_manifest: Option<(String, Option<String>)>,
}

impl Drop for LtxDatabase {
    fn drop(&mut self) {
        // Close SQLite connection first so all VFS files release `Arc<SharedVfsContext>`.
        self.conn.take();
        unregister_context(self.ctx_id);
    }
}

impl LtxDatabase {
    /// Creates an async Sans-I/O database instance (used by Wasm poll guests and DST).
    pub fn new_sans_io(db_filename: impl Into<String>, cfg: NodeConfig, now_ms: i64) -> Self {
        let _ = register_ltx_vfs(false);
        let name = db_filename.into();
        let node = NodeEngine::new(cfg);
        let (ctx_id, ctx) = register_context(name.clone(), node, None, now_ms);
        Self {
            ctx_id,
            db_filename: name,
            ctx,
            conn: None,
            synced_manifest: None,
        }
    }

    /// Creates a synchronous database instance backed by a [`SyncObjectStore`]
    /// (used by native callers, tests, and the `ltx-vfs` CLI).
    pub fn open_sync(
        db_filename: impl Into<String>,
        cfg: NodeConfig,
        store: Arc<dyn SyncObjectStore>,
        initial_branch: &str,
        now_ms: i64,
    ) -> Result<Self, EngineError> {
        let _ = register_ltx_vfs(false);
        let name = db_filename.into();
        let page_size = cfg.page_size;
        let node = NodeEngine::new(cfg);
        let (ctx_id, ctx) = register_context(name.clone(), node, Some(store), now_ms);
        let conn = open_raw_connection(&name, ctx_id, initial_branch, None, page_size, false)?;
        Ok(Self {
            ctx_id,
            db_filename: name,
            ctx,
            conn: Some(conn),
            synced_manifest: None,
        })
    }

    pub fn ctx_id(&self) -> u64 {
        self.ctx_id
    }

    pub fn set_now_ms(&self, now_ms: i64) {
        self.ctx.lock().expect("SharedVfsContext mutex").now_ms = now_ms;
    }

    fn unique_tag(&self, prefix: &str, now_ms: i64) -> String {
        self.ctx
            .lock()
            .expect("SharedVfsContext mutex")
            .node
            .unique_tag(prefix, now_ms)
    }

    pub fn metrics(&self) -> EngineMetrics {
        self.ctx
            .lock()
            .expect("SharedVfsContext mutex")
            .node
            .metrics
            .local()
            .clone()
    }

    /// Replaces the metrics sink and clock of this database's node.
    pub fn set_telemetry(&self, telemetry: Telemetry) {
        let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
        g.node.cfg.telemetry = telemetry.clone();
        g.node.metrics.set_telemetry(telemetry);
    }

    pub fn active_xfetch_borrows(&self) -> usize {
        self.ctx
            .lock()
            .expect("SharedVfsContext mutex")
            .node
            .tier1
            .active_borrows()
    }

    pub fn corrupt_tier2_tail_for_test(&self) -> bool {
        self.ctx
            .lock()
            .expect("SharedVfsContext mutex")
            .node
            .tier2
            .corrupt_tail_entry_for_test()
    }

    fn ensure_conn_opened(
        &mut self,
        initial_branch: &str,
    ) -> Result<*mut ffi::sqlite3, EngineError> {
        if self.conn.is_none() {
            let page_size = self
                .ctx
                .lock()
                .expect("SharedVfsContext mutex")
                .node
                .cfg
                .page_size;
            let c = open_raw_connection(
                &self.db_filename,
                self.ctx_id,
                initial_branch,
                None,
                page_size,
                false,
            )?;
            self.conn = Some(c);
        }
        Ok(self.conn.as_ref().expect("opened").db)
    }

    fn current_conn_branch(&mut self) -> Result<String, EngineError> {
        let Some(conn) = &self.conn else {
            return Ok("main".to_string());
        };
        let res = exec_raw_step_multi(conn.db, "PRAGMA ltx_branch;")
            .map_err(|(code, message)| EngineError::Sqlite { code, message })?;
        if let Some(Some(SqlValue::Text(b))) = res.rows.first().map(|r| r.first()) {
            Ok(b.clone())
        } else {
            Ok("main".to_string())
        }
    }

    /// Reports what a finished request left behind on the connection. Requests don't share a
    /// session, so a connection that is mid-transaction, holds an `ATTACH`ed database or a
    /// temp table, or has a changed pragma would hand that state to whoever sends the next
    /// request.
    pub fn session_state(&mut self) -> Result<SessionState, EngineError> {
        let Some(conn) = &self.conn else {
            return Ok(SessionState::default());
        };
        let db = conn.db;
        let in_transaction = !sqlite_in_autocommit(db);
        let query = |sql: &str| {
            exec_raw_step_multi(db, sql)
                .map(|r| r.rows)
                .map_err(|(code, message)| EngineError::Sqlite { code, message })
        };
        let attached = query("PRAGMA database_list;")?
            .into_iter()
            .filter_map(|row| match row.get(1) {
                Some(SqlValue::Text(name)) if name != "main" && name != "temp" => {
                    Some(name.clone())
                }
                _ => None,
            })
            .collect();
        let temp_objects = match query("SELECT count(*) FROM sqlite_temp_schema;")?
            .first()
            .and_then(|r| r.first())
        {
            Some(SqlValue::Integer(n)) => u64::try_from(*n).unwrap_or(0),
            _ => 0,
        };
        let mut pragmas = Vec::with_capacity(SESSION_PRAGMA_DEFAULTS.len());
        for (name, _) in SESSION_PRAGMA_DEFAULTS {
            let value = match query(&format!("PRAGMA {name};"))?
                .first()
                .and_then(|r| r.first())
            {
                Some(SqlValue::Integer(n)) => *n,
                _ => 0,
            };
            pragmas.push((name.to_string(), value));
        }
        Ok(SessionState {
            in_transaction,
            attached,
            temp_objects,
            pragmas,
        })
    }

    /// Runs [`execute_async`](Self::execute_async) for a request that must stand alone, as
    /// each query of the HTTP protocol does. A request that leaves a transaction open, such
    /// as `BEGIN; INSERT ...` with no `COMMIT`, is rolled back and fails, so that the next
    /// request doesn't run inside it and report writes that no commit has made durable.
    pub async fn execute_standalone_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        target_branch: Option<&str>,
        min_txid: Option<u64>,
        sql: &str,
        now_ms: i64,
    ) -> Result<QueryResult, EngineError> {
        self.execute_standalone_keyed_async(store, target_branch, min_txid, sql, None, now_ms)
            .await
    }

    /// Runs [`execute_standalone_async`](Self::execute_standalone_async) for a request that
    /// may carry a client's idempotency key.
    ///
    /// A request with a key that writes records the key and its result in
    /// `_ltx_idempotency`, in the same commit as its writes. A later request on the branch
    /// with the same key, within [`IDEMPOTENCY_KEY_TTL_MS`], returns that result, with the
    /// commit's transaction ID, and runs nothing. A request that writes nothing records
    /// nothing. A request with a key can't change branches or end inside a transaction.
    pub async fn execute_standalone_keyed_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        target_branch: Option<&str>,
        min_txid: Option<u64>,
        sql: &str,
        idempotency_key: Option<&str>,
        now_ms: i64,
    ) -> Result<QueryResult, EngineError> {
        let result = self
            .execute_keyed_async(store, target_branch, min_txid, sql, idempotency_key, now_ms)
            .await;
        if idempotency_key.is_some() && result.is_err() {
            // SQLite saw the request's earlier transactions commit, so its cache holds pages
            // that no commit made durable.
            let discarded = {
                let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
                !std::mem::take(&mut g.group_batches).is_empty()
            };
            if let (true, Ok(branch)) = (discarded, self.current_conn_branch()) {
                self.reset_connection_after_failed_commit(store, &branch, now_ms)
                    .await;
            }
        }
        let left_transaction_open = self.reset_session();
        match result {
            Err(e) => Err(e),
            Ok(_) if left_transaction_open => Err(EngineError::InvalidArgument(
                "the request ended inside a transaction; end it with COMMIT or ROLLBACK"
                    .to_string(),
            )),
            Ok(r) => Ok(r),
        }
    }

    /// Returns the connection to the state it had when it opened, so that the next request
    /// starts clean: rolls back an open transaction, detaches `ATTACH`ed databases, drops
    /// temp objects, and restores the pragmas a client can change. Returns whether a
    /// transaction was open. A connection that can't be restored is closed, and the next
    /// request opens a new one.
    fn reset_session(&mut self) -> bool {
        let Some(conn) = &self.conn else {
            return false;
        };
        let db = conn.db;
        let was_in_transaction = !sqlite_in_autocommit(db);
        if was_in_transaction {
            let _ = exec_raw_step_multi(db, "ROLLBACK;");
            self.ctx
                .lock()
                .expect("SharedVfsContext mutex")
                .statement_staging
                .clear();
        }
        if self.restore_session_defaults().is_err() {
            self.conn.take();
            self.synced_manifest = None;
        }
        was_in_transaction
    }

    fn restore_session_defaults(&mut self) -> Result<(), EngineError> {
        let state = self.session_state()?;
        let Some(conn) = &self.conn else {
            return Ok(());
        };
        let db = conn.db;
        let run = |sql: &str| {
            exec_raw_step_multi(db, sql)
                .map(|r| r.rows)
                .map_err(|(code, message)| EngineError::Sqlite { code, message })
        };
        for name in &state.attached {
            run(&format!("DETACH DATABASE {};", quote_ident(name)))?;
        }
        // `query_only` makes dropping a temp table fail, so the pragmas go back first.
        if state.pragmas != SESSION_PRAGMA_DEFAULTS.map(|(n, v)| (n.to_string(), v)) {
            for (name, value) in SESSION_PRAGMA_DEFAULTS {
                run(&format!("PRAGMA {name} = {value};"))?;
            }
        }
        if state.temp_objects > 0 {
            for kind in ["view", "trigger", "index", "table"] {
                let names = run(&format!(
                    "SELECT name FROM sqlite_temp_schema WHERE type = '{kind}' AND sql IS NOT NULL;"
                ))?;
                for row in names {
                    if let Some(SqlValue::Text(name)) = row.first() {
                        let _ = run(&format!(
                            "DROP {} IF EXISTS temp.{};",
                            kind.to_ascii_uppercase(),
                            quote_ident(name)
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    /// Executes SQL synchronously against the attached [`SyncObjectStore`].
    pub fn execute_sync(&mut self, sql: &str, now_ms: i64) -> Result<QueryResult, EngineError> {
        let sync_store = {
            let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
            g.now_ms = now_ms;
            g.sync_store.clone().ok_or_else(|| {
                EngineError::InvalidArgument("execute_sync requires a SyncObjectStore".to_string())
            })?
        };
        let adapter = SyncAsAsyncStore(&*sync_store);
        poll_immediate(self.execute_async(&adapter, None, None, sql, now_ms))
    }

    /// Executes SQL asynchronously against an [`AsyncObjectStore`], hydrating cold B-tree
    /// ranges on demand, enforcing `min_txid` Read-Your-Writes consistency, and committing
    /// dirty pages with ETag CAS epoch fencing.
    pub async fn execute_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        target_branch: Option<&str>,
        min_txid: Option<u64>,
        sql: &str,
        now_ms: i64,
    ) -> Result<QueryResult, EngineError> {
        self.execute_keyed_async(store, target_branch, min_txid, sql, None, now_ms)
            .await
    }

    async fn execute_keyed_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        target_branch: Option<&str>,
        min_txid: Option<u64>,
        sql: &str,
        idempotency_key: Option<&str>,
        now_ms: i64,
    ) -> Result<QueryResult, EngineError> {
        if let Some(key) = idempotency_key {
            validate_idempotency_key(key).map_err(EngineError::InvalidArgument)?;
        }
        self.set_now_ms(now_ms);
        let desired_branch = match target_branch {
            Some(b) => {
                validate_branch_name(b).map_err(EngineError::InvalidArgument)?;
                b.to_string()
            }
            None => self.current_conn_branch()?,
        };

        // Refresh branch state from object storage so readers observe latest commits and satisfy `min_txid`.
        let refreshed = self
            .refresh_branch_async(store, &desired_branch, None, now_ms)
            .await?;
        if let Some(req_txid) = min_txid {
            if refreshed.manifest.tip_txid < req_txid {
                return Err(EngineError::StaleRead {
                    required_txid: req_txid,
                    actual_txid: refreshed.manifest.tip_txid,
                });
            }
        }

        let db = self.ensure_conn_opened(&desired_branch)?;
        if let Some(explicit_branch) = target_branch {
            let cur = self.current_conn_branch()?;
            if cur != explicit_branch && sqlite_in_autocommit(db) {
                let switch_sql = format!("PRAGMA ltx_branch = '{}';", explicit_branch);
                exec_raw_step_multi(db, &switch_sql)
                    .map_err(|(code, message)| EngineError::Sqlite { code, message })?;
            }
        }

        // If we are outside an active transaction and the branch or its head manifest changed
        // (for example after `PRAGMA ltx_branch`, `ltx_deploy_branch`, `ltx_revert_deploy`, or
        // an external writer's commit), step a 1-row `sqlite_schema` probe so `OP_Transaction`
        // sees the bumped Page 1 virtual schema cookie and reloads `db->aDb[0].pSchema` BEFORE
        // `sqlite3_prepare_v2` compiles `sql`!
        let target_manifest_id = (
            desired_branch.clone(),
            refreshed
                .branch_ref
                .as_ref()
                .map(|r| r.head_manifest.clone()),
        );
        if sqlite_in_autocommit(db)
            && self.synced_manifest.as_ref() != Some(&target_manifest_id)
            && refreshed.manifest.db_size_pages > 0
        {
            let _ = self
                .run_hydrating_internal_sql(
                    store,
                    db,
                    "SELECT count(*) FROM sqlite_schema;",
                    now_ms,
                )
                .await;
            self.synced_manifest = Some(target_manifest_id);
        }

        // A request with an idempotency key collects every transaction it commits, and then
        // the key's record, in one batch, so that one commit makes them durable together.
        let _keyed_request = match idempotency_key {
            Some(key) => {
                if !sqlite_in_autocommit(db) {
                    return Err(EngineError::InvalidArgument(
                        "a request with an idempotency key can't run inside a transaction"
                            .to_string(),
                    ));
                }
                if let Some(recorded) = self
                    .recorded_result_async(store, db, &desired_branch, key, now_ms)
                    .await?
                {
                    return Ok(recorded);
                }
                Some(GroupCommitScope::start(&self.ctx))
            }
            None => None,
        };

        let is_sync_backed = self
            .ctx
            .lock()
            .expect("SharedVfsContext mutex")
            .sync_store
            .is_some();

        // In pure async Sans-I/O mode, wrap autocommit execution in a temporary savepoint
        // when needed so a cold-page cache miss (`SQLITE_IOERR_READ`) rolls back cleanly,
        // hydrates the coalesced byte range asynchronously, and retries deterministically.
        let started_in_autocommit = sqlite_in_autocommit(db);
        let mut idle_rounds = 0usize;

        let mut query_res = loop {
            {
                let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
                g.pending_misses.clear();
                g.pending_branches.clear();
                g.group_batches.clear();
            }

            let use_savepoint =
                !is_sync_backed && started_in_autocommit && !sql_disallows_outer_savepoint(sql);
            if use_savepoint {
                let _ = exec_raw_step_multi(db, "SAVEPOINT _ltx_hydrate;");
            }

            match exec_raw_step_multi_outcome(db, sql) {
                Ok(outcome) => {
                    // SQLite doesn't fail every statement whose page read failed.
                    // `PRAGMA integrity_check` reports the read error in its rows. A
                    // statement that queued a cold miss ran without those pages, so
                    // hydrate them and run it again when that can't apply a write twice.
                    let (missed, wrote) = {
                        let g = self.ctx.lock().expect("SharedVfsContext mutex");
                        (!g.pending_misses.is_empty(), !g.group_batches.is_empty())
                    };
                    let can_rerun = use_savepoint
                        || (outcome.read_only
                            && !wrote
                            && sqlite_in_autocommit(db) == started_in_autocommit);
                    if missed && can_rerun && idle_rounds < MAX_IDLE_HYDRATION_ROUNDS {
                        if use_savepoint {
                            let _ = exec_raw_step_multi(
                                db,
                                "ROLLBACK TO _ltx_hydrate; RELEASE _ltx_hydrate;",
                            );
                        }
                        idle_rounds = self.next_idle_rounds(store, idle_rounds, now_ms).await?;
                        continue;
                    }
                    if use_savepoint {
                        if let Err((code, message)) =
                            exec_raw_step_multi(db, "RELEASE _ltx_hydrate;")
                        {
                            let _ = exec_raw_step_multi(
                                db,
                                "ROLLBACK TO _ltx_hydrate; RELEASE _ltx_hydrate;",
                            );
                            return Err(EngineError::Sqlite { code, message });
                        }
                    }
                    break outcome.result;
                }
                Err((code, message)) => {
                    if use_savepoint || (!sqlite_in_autocommit(db) && started_in_autocommit) {
                        let _ = exec_raw_step_multi(db, "ROLLBACK;");
                    }

                    let (retryable, last_err) = {
                        let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
                        (
                            !g.pending_misses.is_empty() || !g.pending_branches.is_empty(),
                            g.last_error.take(),
                        )
                    };

                    if retryable && idle_rounds < MAX_IDLE_HYDRATION_ROUNDS {
                        idle_rounds = self.next_idle_rounds(store, idle_rounds, now_ms).await?;
                        continue;
                    }

                    self.ctx
                        .lock()
                        .expect("SharedVfsContext mutex")
                        .statement_staging
                        .clear();
                    let detail = match last_err {
                        Some(extra) => format!("{message} ({extra})"),
                        None => message,
                    };
                    return Err(EngineError::Sqlite {
                        code,
                        message: detail,
                    });
                }
            }
        };

        if let Some(key) = idempotency_key {
            self.record_idempotency_key_async(store, db, &desired_branch, key, &query_res, now_ms)
                .await?;
        }

        // Release statement staging buffer immediately after SQL execution completes.
        let pending_commits: Vec<(String, crate::pagemap::BatchBuffer)> = {
            let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
            g.statement_staging.clear();
            std::mem::take(&mut g.group_batches).into_iter().collect()
        };

        // Verify Zero-Copy Borrow Invariant (`borrow_count == 0` after statement finalization).
        assert_eq!(
            self.active_xfetch_borrows(),
            0,
            "xFetch borrow leak detected after statement finalization"
        );

        // In pure async Sans-I/O mode, flush any parked `BatchBuffer` commits via two-step CAS.
        for (bname, batch) in pending_commits {
            if let Err(err) = self
                .commit_batch_async(store, &bname, &batch, PreDeployPin::Keep, now_ms)
                .await
            {
                // Reset connection so SQLite drops any uncommitted in-pager cached pages!
                self.reset_connection_after_failed_commit(store, &bname, now_ms)
                    .await;
                // A sync-backed VFS commits in xSync and reports a failed commit as
                // SQLITE_BUSY, which servers read as "forward to the leader". A keyed
                // request commits here instead, so it reports the failure the same way.
                if is_sync_backed {
                    return Err(EngineError::Sqlite {
                        code: ffi::SQLITE_BUSY,
                        message: format!("database is locked ({err})"),
                    });
                }
                return Err(err);
            }
        }

        let active_branch = self.current_conn_branch()?;
        let (tip_txid, post_manifest) = {
            let g = self.ctx.lock().expect("SharedVfsContext mutex");
            let entry = g.branches.get(&(active_branch.clone(), None));
            (
                entry.map(|s| s.manifest.tip_txid).unwrap_or(0),
                entry
                    .and_then(|s| s.branch_ref.as_ref())
                    .map(|r| r.head_manifest.clone()),
            )
        };
        if sqlite_in_autocommit(db)
            && self.synced_manifest.as_ref()
                != Some(&(active_branch.clone(), post_manifest.clone()))
        {
            // If `sql` itself switched branches (`PRAGMA ltx_branch`) or ran an inline SQL
            // promotion (`ltx_deploy_branch` / `ltx_revert_deploy`), update `synced_manifest`
            // only after the next `execute_async` probes `sqlite_schema` (leave `None` now!).
            self.synced_manifest = None;
        } else {
            self.synced_manifest = Some((active_branch.clone(), post_manifest));
        }

        query_res.tip_txid = tip_txid;
        query_res.active_branch = active_branch;
        Ok(query_res)
    }

    /// Executes a batch of queued write transactions under leader-elected group commit,
    /// coalescing dirty 4 KB pages across transactions in `BatchBuffer` and flushing when
    /// `max_batch_bytes` is hit or the queue drains (`<= 1 L0 PUT + 1 manifest PUT + 1 ref CAS`).
    pub async fn execute_group_commit_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        branch: &str,
        transactions: &[String],
        max_batch_bytes: usize,
        now_ms: i64,
    ) -> Result<GroupCommitResult, EngineError> {
        validate_branch_name(branch).map_err(EngineError::InvalidArgument)?;
        if transactions.is_empty() {
            let st = self
                .refresh_branch_async(store, branch, None, now_ms)
                .await?;
            return Ok(GroupCommitResult {
                committed_txs: 0,
                tip_txid: st.manifest.tip_txid,
                batches_flushed: 0,
                unique_pages_written: 0,
                dirty_pages_coalesced: 0,
            });
        }

        self.set_now_ms(now_ms);
        let refreshed = self
            .refresh_branch_async(store, branch, None, now_ms)
            .await?;
        let db = self.ensure_conn_opened(branch)?;
        let cur = self.current_conn_branch()?;
        if cur != branch {
            exec_raw_step_multi(db, &format!("PRAGMA ltx_branch = '{branch}';"))
                .map_err(|(code, message)| EngineError::Sqlite { code, message })?;
            self.synced_manifest = None;
        }
        if refreshed.manifest.db_size_pages > 0 {
            let _ = self
                .run_hydrating_internal_sql(
                    store,
                    db,
                    "SELECT count(*) FROM sqlite_schema;",
                    now_ms,
                )
                .await;
        }

        let cap = max_batch_bytes.max(4096);
        let mut committed_txs = 0usize;
        let mut batches_flushed = 0u64;
        let mut unique_pages_written = 0u64;
        let mut dirty_pages_coalesced = 0u64;
        let mut idx = 0usize;

        while idx < transactions.len() {
            // Capture `xWrite`/`xSync` across individual SQLite transactions in `BatchBuffer`.
            {
                let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
                g.group_commit_mode = true;
                g.group_batches.clear();
            }

            let mut chunk_tx_count = 0u64;
            while idx < transactions.len() {
                let tx_sql = format!(
                    "BEGIN IMMEDIATE; {}; COMMIT;",
                    transactions[idx].trim().trim_end_matches(';')
                );
                match self
                    .run_hydrating_internal_sql(store, db, &tx_sql, now_ms)
                    .await
                {
                    Ok(_) => {
                        chunk_tx_count += 1;
                        idx += 1;
                    }
                    Err(err) => {
                        if !sqlite_in_autocommit(db) {
                            let _ = exec_raw_step_multi(db, "ROLLBACK;");
                        }
                        {
                            let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
                            g.group_commit_mode = false;
                            g.group_batches.clear();
                        }
                        self.reset_connection_after_failed_commit(store, branch, now_ms)
                            .await;
                        return Err(err);
                    }
                }

                let approx_dirty = self
                    .ctx
                    .lock()
                    .expect("SharedVfsContext mutex")
                    .group_batches
                    .get(branch)
                    .map(|b| b.dirty_bytes())
                    .unwrap_or(0);
                if approx_dirty >= cap {
                    break;
                }
            }

            let batch_opt = {
                let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
                g.group_commit_mode = false;
                g.group_batches.remove(branch)
            };

            if let Some(mut batch) = batch_opt {
                while batch.tx_count() < chunk_tx_count {
                    batch.record_tx_committed();
                }
                let dirty_in = batch.total_dirty_writes();
                let unique = batch.unique_dirty_pages() as u64;
                match self
                    .commit_batch_async(store, branch, &batch, PreDeployPin::Keep, now_ms)
                    .await
                {
                    Ok(new_st) => {
                        self.synced_manifest = Some((
                            branch.to_string(),
                            new_st.branch_ref.map(|r| r.head_manifest),
                        ));
                        committed_txs += chunk_tx_count as usize;
                        batches_flushed += 1;
                        unique_pages_written += unique;
                        dirty_pages_coalesced += dirty_in.saturating_sub(unique);
                    }
                    Err(err) => {
                        self.reset_connection_after_failed_commit(store, branch, now_ms)
                            .await;
                        return Err(err);
                    }
                }
            } else {
                committed_txs += chunk_tx_count as usize;
            }
        }

        let tip_txid = self
            .ctx
            .lock()
            .expect("SharedVfsContext mutex")
            .branches
            .get(&(branch.to_string(), None))
            .map(|s| s.manifest.tip_txid)
            .unwrap_or(0);

        Ok(GroupCommitResult {
            committed_txs,
            tip_txid,
            batches_flushed,
            unique_pages_written,
            dirty_pages_coalesced,
        })
    }

    async fn run_hydrating_internal_sql<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        db: *mut ffi::sqlite3,
        sql: &str,
        now_ms: i64,
    ) -> Result<QueryResult, EngineError> {
        let started_in_autocommit = sqlite_in_autocommit(db);
        let mut idle_rounds = 0usize;
        while idle_rounds < MAX_IDLE_HYDRATION_ROUNDS {
            {
                let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
                g.pending_misses.clear();
                g.pending_branches.clear();
            }
            match exec_raw_step_multi(db, sql) {
                Ok(res) => {
                    self.ctx
                        .lock()
                        .expect("SharedVfsContext mutex")
                        .statement_staging
                        .clear();
                    return Ok(res);
                }
                Err((code, message)) => {
                    if started_in_autocommit && !sqlite_in_autocommit(db) {
                        let _ = exec_raw_step_multi(db, "ROLLBACK;");
                    }
                    let retryable = {
                        let g = self.ctx.lock().expect("SharedVfsContext mutex");
                        !g.pending_misses.is_empty() || !g.pending_branches.is_empty()
                    };
                    if !retryable {
                        self.ctx
                            .lock()
                            .expect("SharedVfsContext mutex")
                            .statement_staging
                            .clear();
                        return Err(EngineError::Sqlite { code, message });
                    }
                    idle_rounds = self.next_idle_rounds(store, idle_rounds, now_ms).await?;
                }
            }
        }
        Err(EngineError::Sqlite {
            code: ffi::SQLITE_IOERR_READ,
            message: "exceeded maximum cold hydration rounds".to_string(),
        })
    }

    /// Hydrates the pending misses, and returns the count of hydration rounds
    /// in a row, ending with this one, that staged no new page.
    async fn next_idle_rounds<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        idle_rounds: usize,
        now_ms: i64,
    ) -> Result<usize, EngineError> {
        let staged = self.hydrate_pending_async(store, now_ms).await?;
        Ok(if staged > 0 { 0 } else { idle_rounds + 1 })
    }

    /// Loads the branches and fetches the cold pages that the last statement
    /// asked the VFS for, and stages the pages for the statement's next run.
    /// Returns how many of those pages weren't staged before.
    async fn hydrate_pending_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        now_ms: i64,
    ) -> Result<usize, EngineError> {
        let (misses, branch_reqs) = {
            let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
            (
                std::mem::take(&mut g.pending_misses),
                std::mem::take(&mut g.pending_branches),
            )
        };
        for breq in branch_reqs {
            self.refresh_branch_async(store, &breq.branch, breq.snapshot_txid, now_ms)
                .await?;
        }
        let mut staged = 0usize;
        for plan in misses {
            let pages = self.hydrate_plan_async(store, &plan).await?;
            let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
            for (pgno, bytes) in pages {
                let key = FrameKey::new(Arc::clone(&plan.segment_key), pgno);
                if g.statement_staging.insert(key, bytes).is_none() {
                    staged += 1;
                }
            }
        }
        Ok(staged)
    }

    /// Returns the result that an earlier request on `branch` recorded under `key`, unless
    /// that record expired.
    async fn recorded_result_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        db: *mut ffi::sqlite3,
        branch: &str,
        key: &str,
        now_ms: i64,
    ) -> Result<Option<QueryResult>, EngineError> {
        let table = self
            .run_hydrating_internal_sql(
                store,
                db,
                &format!(
                    "SELECT 1 FROM sqlite_schema WHERE type = 'table' AND name = '{IDEMPOTENCY_TABLE}';"
                ),
                now_ms,
            )
            .await?;
        if table.rows.is_empty() {
            return Ok(None);
        }
        let found = self
            .run_hydrating_internal_sql(
                store,
                db,
                &format!(
                    "SELECT response FROM {IDEMPOTENCY_TABLE} \
                     WHERE branch = '{branch}' AND key = '{key}' AND expires_at_ms > {now_ms};"
                ),
                now_ms,
            )
            .await?;
        match found.rows.first().and_then(|row| row.first()) {
            Some(SqlValue::Text(json)) => {
                serde_json::from_str(json)
                    .map(Some)
                    .map_err(|e| EngineError::Sqlite {
                        code: ffi::SQLITE_CORRUPT,
                        message: format!("the result recorded for idempotency key '{key}': {e}"),
                    })
            }
            _ => Ok(None),
        }
    }

    /// Records `key` and `result` on `branch` in the batch of pages that the request's own
    /// transactions wrote, so that the request's commit makes the record durable too. Prunes
    /// up to [`IDEMPOTENCY_PRUNE_BATCH`] expired records in the same transaction. Records
    /// nothing for a request that wrote nothing.
    async fn record_idempotency_key_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        db: *mut ffi::sqlite3,
        branch: &str,
        key: &str,
        result: &QueryResult,
        now_ms: i64,
    ) -> Result<(), EngineError> {
        if !sqlite_in_autocommit(db) {
            return Err(EngineError::InvalidArgument(
                "the request ended inside a transaction; end it with COMMIT or ROLLBACK"
                    .to_string(),
            ));
        }
        let active_branch = self.current_conn_branch()?;
        let (tx_before, tip_txid) = {
            let g = self.ctx.lock().expect("SharedVfsContext mutex");
            if g.group_batches.is_empty() {
                return Ok(());
            }
            if active_branch != branch || g.group_batches.keys().any(|b| b != branch) {
                return Err(EngineError::InvalidArgument(
                    "a request with an idempotency key can't change branches".to_string(),
                ));
            }
            let tx_before = g.group_batches.get(branch).map_or(0, |b| b.tx_count());
            let tip_txid = g
                .branches
                .get(&(branch.to_string(), None))
                .map_or(0, |s| s.manifest.tip_txid);
            (tx_before, tip_txid)
        };
        // The commit takes transaction IDs `tip_txid + 1 ..= tip_txid + tx_count`, and the
        // record is the batch's last transaction.
        let tx_count = tx_before + 1;
        let mut recorded = result.clone();
        recorded.tip_txid = tip_txid + tx_count;
        recorded.active_branch = branch.to_string();
        let response = serde_json::to_string(&recorded)
            .expect("QueryResult serializes")
            .replace('\'', "''");
        let expires_at_ms = now_ms.saturating_add(IDEMPOTENCY_KEY_TTL_MS);
        let sql = format!(
            "BEGIN IMMEDIATE; \
             CREATE TABLE IF NOT EXISTS {IDEMPOTENCY_TABLE} (branch TEXT NOT NULL, key TEXT NOT NULL, \
             expires_at_ms INTEGER NOT NULL, txid INTEGER NOT NULL, response TEXT NOT NULL, \
             PRIMARY KEY (branch, key)) WITHOUT ROWID; \
             CREATE INDEX IF NOT EXISTS {IDEMPOTENCY_TABLE}_expiry ON {IDEMPOTENCY_TABLE} (expires_at_ms); \
             DELETE FROM {IDEMPOTENCY_TABLE} WHERE (branch, key) IN (SELECT branch, key \
             FROM {IDEMPOTENCY_TABLE} WHERE expires_at_ms <= {now_ms} LIMIT {IDEMPOTENCY_PRUNE_BATCH}); \
             INSERT OR REPLACE INTO {IDEMPOTENCY_TABLE} VALUES \
             ('{branch}', '{key}', {expires_at_ms}, {}, '{response}'); \
             COMMIT;",
            recorded.tip_txid
        );
        self.run_hydrating_internal_sql(store, db, &sql, now_ms)
            .await?;
        let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
        let batch = g
            .group_batches
            .get_mut(branch)
            .filter(|b| b.tx_count() <= tx_count)
            .ok_or_else(|| EngineError::Sqlite {
                code: ffi::SQLITE_INTERNAL,
                message: format!(
                    "recording idempotency key '{key}' didn't join the request's batch"
                ),
            })?;
        while batch.tx_count() < tx_count {
            batch.record_tx_committed();
        }
        Ok(())
    }

    async fn reset_connection_after_failed_commit<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        branch: &str,
        now_ms: i64,
    ) {
        // Reopen the SQLite handle so 100% of uncommitted in-memory `PCache` dirty pages
        // are discarded while Tier 1 & Tier 2 immutable caches stay completely warm!
        self.conn.take();
        self.synced_manifest = None;
        let _ = self.refresh_branch_async(store, branch, None, now_ms).await;
        let _ = self.ensure_conn_opened(branch);
    }

    // -----------------------------------------------------------------------
    // Internal async helpers unlocking `SharedVfsContext` cleanly across `.await`
    // -----------------------------------------------------------------------

    pub async fn refresh_branch_async<S: AsyncObjectStore + ?Sized>(
        &self,
        store: &S,
        branch: &str,
        snapshot_txid: Option<u64>,
        now_ms: i64,
    ) -> Result<BranchState, EngineError> {
        let is_sync = self
            .ctx
            .lock()
            .expect("SharedVfsContext mutex")
            .sync_store
            .is_some();
        let mut node = self.take_node();
        let mut res = node
            .resolve_branch(store, branch, snapshot_txid, now_ms)
            .await;
        if !is_sync {
            if let Ok(st) = &res {
                if let Err(e) = warm_page1_if_cold(&mut node, store, &st.pagemap).await {
                    res = Err(e);
                }
            }
        }
        let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
        g.node = node;
        let st = res?;
        g.branches
            .insert((branch.to_string(), snapshot_txid), st.clone());
        Ok(st)
    }

    async fn hydrate_plan_async<S: AsyncObjectStore + ?Sized>(
        &self,
        store: &S,
        plan: &crate::pagemap::PrefetchPlan,
    ) -> Result<Vec<(u32, Vec<u8>)>, EngineError> {
        let mut node = self.take_node();
        let res = node.hydrate_prefetch(store, plan).await;
        self.put_node(node);
        Ok(res?)
    }

    async fn commit_batch_async<S: AsyncObjectStore + ?Sized>(
        &self,
        store: &S,
        branch: &str,
        batch: &crate::pagemap::BatchBuffer,
        pre_deploy: PreDeployPin,
        now_ms: i64,
    ) -> Result<BranchState, EngineError> {
        let cur_state = self
            .refresh_branch_async(store, branch, None, now_ms)
            .await?;
        let mut node = self.take_node();
        let res = node
            .commit_batch(store, &cur_state, batch, pre_deploy, now_ms)
            .await;
        let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
        g.node = node;
        let new_st = res?;
        refresh_cached_branch_in_ctx(&mut g, new_st.clone());
        Ok(new_st)
    }

    async fn verify_fork_segments_async<S: AsyncObjectStore + ?Sized>(
        &self,
        store: &S,
        parent: &str,
        parent_head: &str,
        segments: &[SegmentMeta],
    ) -> Result<(), EngineError> {
        let mut node = self.take_node();
        let res = node
            .verify_fork_segments(store, parent, parent_head, segments)
            .await;
        self.put_node(node);
        Ok(res?)
    }

    fn take_node(&self) -> NodeEngine {
        let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
        let placeholder_cfg = g.node.cfg.clone();
        std::mem::replace(&mut g.node, NodeEngine::new(placeholder_cfg))
    }

    fn put_node(&self, node: NodeEngine) {
        let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
        g.node = node;
    }

    // -----------------------------------------------------------------------
    // PlanetScale-Style Branching, 3-Way Schema Diff, Deploy, and GC
    // -----------------------------------------------------------------------

    /// Creates a new branch (`'cow'` zero-copy pointer or `'schema_only'` DDL-only database)
    /// via `If-None-Match: *` on `refs/<name>.json`.
    pub async fn create_branch_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        name: &str,
        parent: &str,
        mode: BranchMode,
        ttl_ms: Option<i64>,
        now_ms: i64,
    ) -> Result<BranchRef, EngineError> {
        validate_branch_name(name).map_err(EngineError::InvalidArgument)?;
        validate_branch_name(parent).map_err(EngineError::InvalidArgument)?;

        let parent_state = self
            .refresh_branch_async(store, parent, None, now_ms)
            .await?;
        let Some(parent_ref) = &parent_state.branch_ref else {
            return Err(EngineError::Sequencer(SequencerError::BranchNotFound(
                parent.to_string(),
            )));
        };

        let expires_at_ms = ttl_ms.map(|ttl| now_ms.saturating_add(ttl.max(1)));
        let keys = self
            .ctx
            .lock()
            .expect("SharedVfsContext mutex")
            .node
            .keys
            .clone();

        match mode {
            BranchMode::Cow => {
                // Write a dedicated branch manifest inheriting parent's segments so future commits
                // on `name` track `base_txid = parent.tip_txid` and own their own epoch sequence.
                let mut child_manifest = parent_state.manifest.clone();
                child_manifest.branch = name.to_string();
                child_manifest.epoch = 0;
                child_manifest.base_txid = parent_state.manifest.tip_txid;
                child_manifest.pre_deploy_manifest = None;

                let manifest_rel = keys.manifest_rel(
                    name,
                    child_manifest.tip_txid,
                    0,
                    &self.unique_tag("fork-cow", now_ms),
                );
                let manifest_full = keys.full_key(&manifest_rel);
                store
                    .put_conditional(
                        &manifest_full,
                        encode_metadata(&child_manifest),
                        PutCondition::Unconditional,
                        now_ms,
                    )
                    .await
                    .map_err(SequencerError::from)?;

                // The parent can compact while this fork reads its segments, and a GC
                // sweep can then delete the segments that the copied manifest names.
                // So the ref starts as a fork in progress: sweeps pin its segments from
                // now on, and no node reads it as a branch.
                let mut new_ref = BranchRef {
                    branch: name.to_string(),
                    parent_branch: Some(parent.to_string()),
                    fork_txid: parent_state.manifest.tip_txid,
                    fork_manifest: Some(parent_ref.head_manifest.clone()),
                    head_manifest: manifest_rel,
                    lease_key: keys.lease_rel(name),
                    protected: false,
                    created_at_ms: now_ms,
                    expires_at_ms,
                    state: RefState::Forking {
                        until_ms: now_ms.saturating_add(FORK_PENDING_MS),
                    },
                };
                let ref_key = keys.ref_key(name);
                let forking_etag = claim_branch_ref(store, &ref_key, &new_ref, now_ms).await?;

                // A sweep that read the refs before this one existed published its
                // deletion batch first, so this check sees the batch or the deletions.
                if let Err(e) = self
                    .verify_fork_segments_async(
                        store,
                        parent,
                        &parent_ref.head_manifest,
                        &child_manifest.segments,
                    )
                    .await
                {
                    new_ref.state = RefState::Abandoned;
                    for _ in 0..FORK_UNDO_ATTEMPTS {
                        let undo = store.put_conditional(
                            &ref_key,
                            encode_metadata(&new_ref),
                            PutCondition::IfMatch(forking_etag.clone()),
                            now_ms,
                        );
                        if undo.await.is_ok() {
                            break;
                        }
                    }
                    return Err(e);
                }

                new_ref.state = RefState::Live;
                match store
                    .put_conditional(
                        &ref_key,
                        encode_metadata(&new_ref),
                        PutCondition::IfMatch(forking_etag),
                        now_ms,
                    )
                    .await
                    .map_err(SequencerError::from)?
                {
                    CasWriteOutcome::Committed(_) => {
                        let _ = self.refresh_branch_async(store, name, None, now_ms).await;
                        Ok(new_ref)
                    }
                    CasWriteOutcome::PreconditionFailed { .. } => Err(EngineError::Sequencer(
                        SequencerError::CasConflict(format!(
                            "fork of '{name}' passed its deadline, and its ref was replaced"
                        )),
                    )),
                }
            }
            BranchMode::SchemaOnly => {
                let ddl_objects = self
                    .extract_schema_for_manifest_async(store, &parent_ref.head_manifest, now_ms)
                    .await?;

                // Claim initial ref slot via `IfNoneMatchStar` with an empty manifest first,
                // then execute only the parent's `sqlite_schema` DDL statements on `name`.
                let page_size = parent_state.manifest.page_size;
                let init_manifest = crate::pagemap::Manifest::empty(name, page_size);
                let init_rel =
                    keys.manifest_rel(name, 0, 0, &self.unique_tag("fork-schema-init", now_ms));
                store
                    .put_conditional(
                        &keys.full_key(&init_rel),
                        encode_metadata(&init_manifest),
                        PutCondition::Unconditional,
                        now_ms,
                    )
                    .await
                    .map_err(SequencerError::from)?;

                let init_ref = BranchRef {
                    branch: name.to_string(),
                    parent_branch: Some(parent.to_string()),
                    fork_txid: parent_state.manifest.tip_txid,
                    fork_manifest: Some(parent_ref.head_manifest.clone()),
                    head_manifest: init_rel,
                    lease_key: keys.lease_rel(name),
                    protected: false,
                    created_at_ms: now_ms,
                    expires_at_ms,
                    state: RefState::Live,
                };
                claim_branch_ref(store, &keys.ref_key(name), &init_ref, now_ms).await?;

                if !ddl_objects.is_empty() {
                    let mut combined_ddl = String::from("BEGIN IMMEDIATE;");
                    // Apply tables first, then views/indexes/triggers.
                    for kind in ["table", "view", "index", "trigger"] {
                        for obj in &ddl_objects {
                            if obj.object_type.eq_ignore_ascii_case(kind) {
                                combined_ddl.push(' ');
                                combined_ddl.push_str(obj.sql.trim().trim_end_matches(';'));
                                combined_ddl.push(';');
                            }
                        }
                    }
                    combined_ddl.push_str(" COMMIT;");

                    // Execute against a dedicated short-lived connection on `name` so the caller's
                    // active `PRAGMA ltx_branch` is undisturbed.
                    self.refresh_branch_async(store, name, None, now_ms).await?;
                    let scratch = open_raw_connection(
                        &self.db_filename,
                        self.ctx_id,
                        name,
                        None,
                        page_size,
                        false,
                    )?;
                    self.run_hydrating_internal_sql(store, scratch.db, &combined_ddl, now_ms)
                        .await?;
                    drop(scratch);

                    let pending_batch = self
                        .ctx
                        .lock()
                        .expect("SharedVfsContext mutex")
                        .group_batches
                        .remove(name);
                    if let Some(batch) = pending_batch {
                        self.commit_batch_async(store, name, &batch, PreDeployPin::Keep, now_ms)
                            .await?;
                    }
                }

                let final_state = self.refresh_branch_async(store, name, None, now_ms).await?;
                Ok(final_state.branch_ref.expect("created branch ref"))
            }
        }
    }

    /// Deletes a non-protected branch's ref and lease objects, releasing pinned parent segments for GC.
    pub async fn delete_branch_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        name: &str,
        now_ms: i64,
    ) -> Result<(), EngineError> {
        validate_branch_name(name).map_err(EngineError::InvalidArgument)?;
        let state = self.refresh_branch_async(store, name, None, now_ms).await?;
        let Some(bref) = &state.branch_ref else {
            return Err(EngineError::Sequencer(SequencerError::BranchNotFound(
                name.to_string(),
            )));
        };
        if bref.protected {
            return Err(EngineError::Sequencer(SequencerError::ProtectedBranch(
                name.to_string(),
            )));
        }
        let keys = self
            .ctx
            .lock()
            .expect("SharedVfsContext mutex")
            .node
            .keys
            .clone();
        store
            .delete(&keys.ref_key(name))
            .await
            .map_err(SequencerError::from)?;
        store
            .delete(&keys.full_key(&bref.lease_key))
            .await
            .map_err(SequencerError::from)?;

        let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
        g.branches.remove(&(name.to_string(), None));
        g.node.drop_lease(name);
        Ok(())
    }

    /// Extracts normalized `sqlite_schema` entries from any immutable manifest snapshot.
    pub async fn extract_schema_for_manifest_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        manifest_rel: &str,
        now_ms: i64,
    ) -> Result<Vec<SchemaObject>, EngineError> {
        let (manifest, pagemap) = {
            let mut node = self.take_node();
            let m_res = node.load_manifest(store, manifest_rel).await;
            let mut pm_res = match &m_res {
                Ok(_) => {
                    node.build_pagemap_for_manifest(store, manifest_rel, None)
                        .await
                }
                Err(e) => Err(e.clone()),
            };
            if let Ok(pm) = &pm_res {
                if let Err(e) = warm_page1_if_cold(&mut node, store, pm).await {
                    pm_res = Err(e);
                }
            }
            self.put_node(node);
            (m_res?, pm_res?)
        };
        if manifest.db_size_pages == 0 {
            return Ok(Vec::new());
        }

        let synthetic_branch = format!("__snap_{}", crate::ltx::crc64(manifest_rel.as_bytes()));
        let snap_state = BranchState {
            branch: synthetic_branch.clone(),
            branch_ref: None,
            ref_etag: None,
            manifest: manifest.clone(),
            pagemap,
        };
        self.ctx
            .lock()
            .expect("SharedVfsContext mutex")
            .branches
            .insert((synthetic_branch.clone(), None), snap_state);

        let ro_conn = open_raw_connection(
            &self.db_filename,
            self.ctx_id,
            &synthetic_branch,
            None,
            manifest.page_size,
            true,
        )?;
        let sql = "SELECT type, name, tbl_name, sql FROM sqlite_schema WHERE sql IS NOT NULL AND name NOT LIKE 'sqlite\\_%' ESCAPE '\\' AND name NOT LIKE '\\_ltx\\_%' ESCAPE '\\' ORDER BY rowid;";
        let res = self
            .run_hydrating_internal_sql(store, ro_conn.db, sql, now_ms)
            .await;
        drop(ro_conn);
        self.ctx
            .lock()
            .expect("SharedVfsContext mutex")
            .branches
            .remove(&(synthetic_branch, None));

        let qr = res?;
        let mut out = Vec::with_capacity(qr.rows.len());
        for row in qr.rows {
            if row.len() >= 4 {
                if let (
                    SqlValue::Text(object_type),
                    SqlValue::Text(name),
                    SqlValue::Text(tbl_name),
                    SqlValue::Text(ddl),
                ) = (&row[0], &row[1], &row[2], &row[3])
                {
                    out.push(SchemaObject {
                        object_type: object_type.clone(),
                        name: name.clone(),
                        tbl_name: tbl_name.clone(),
                        sql: ddl.clone(),
                    });
                }
            }
        }
        Ok(out)
    }

    /// Computes the 3-way schema diff and live-row constraint validation between
    /// `source` and `target` (`ltx_deploy_diff`).
    pub async fn deploy_diff_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        source: &str,
        target: &str,
        now_ms: i64,
    ) -> Result<Vec<DeployDiffRow>, EngineError> {
        let plan = self
            .build_validated_deploy_plan_async(store, source, target, now_ms)
            .await?;
        Ok(plan.0.rows)
    }

    async fn build_validated_deploy_plan_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        source: &str,
        target: &str,
        now_ms: i64,
    ) -> Result<(DeployPlan, BranchState, Vec<SchemaObject>), EngineError> {
        validate_branch_name(source).map_err(EngineError::InvalidArgument)?;
        validate_branch_name(target).map_err(EngineError::InvalidArgument)?;

        let source_state = self
            .refresh_branch_async(store, source, None, now_ms)
            .await?;
        let Some(source_ref) = &source_state.branch_ref else {
            return Err(EngineError::Sequencer(SequencerError::BranchNotFound(
                source.to_string(),
            )));
        };
        let target_state = self
            .refresh_branch_async(store, target, None, now_ms)
            .await?;

        let base_objs = match &source_ref.fork_manifest {
            Some(fork_rel) => {
                self.extract_schema_for_manifest_async(store, fork_rel, now_ms)
                    .await?
            }
            None => Vec::new(),
        };
        let target_objs = match &target_state.branch_ref {
            Some(tref) => {
                self.extract_schema_for_manifest_async(store, &tref.head_manifest, now_ms)
                    .await?
            }
            None => Vec::new(),
        };
        let source_objs = self
            .extract_schema_for_manifest_async(store, &source_ref.head_manifest, now_ms)
            .await?;

        let mut plan = plan_3way_schema_deploy(&base_objs, &target_objs, &source_objs);

        // Pre-flight live-row constraint verification on `target` before touching `target`!
        if !plan.has_conflicts() && target_state.manifest.db_size_pages > 0 {
            let ro_target = open_raw_connection(
                &self.db_filename,
                self.ctx_id,
                target,
                None,
                target_state.manifest.page_size,
                true,
            )?;

            // 1. Check newly added UNIQUE indexes against existing target rows.
            for uniq in &plan.added_unique_indexes {
                let cols_csv = uniq
                    .columns
                    .iter()
                    .map(|c| quote_ident(c))
                    .collect::<Vec<_>>()
                    .join(", ");
                let non_null_cond = uniq
                    .columns
                    .iter()
                    .map(|c| format!("{} IS NOT NULL", quote_ident(c)))
                    .collect::<Vec<_>>()
                    .join(" AND ");
                let check_sql = format!(
                    "SELECT 1 FROM {} WHERE {non_null_cond} GROUP BY {cols_csv} HAVING COUNT(*) > 1 LIMIT 1;",
                    quote_ident(&uniq.table_name)
                );
                if let Ok(qr) = self
                    .run_hydrating_internal_sql(store, ro_target.db, &check_sql, now_ms)
                    .await
                {
                    if !qr.rows.is_empty() {
                        for row in &mut plan.rows {
                            if row.object_name.eq_ignore_ascii_case(&uniq.index_name) {
                                row.conflict_reason = Some(format!(
                                    "live rows on target table '{}' contain duplicates violating UNIQUE index '{}'",
                                    uniq.table_name, uniq.index_name
                                ));
                            }
                        }
                    }
                }
            }

            // 2. Check Category B shadow tables for NOT NULL without default, newly NOT NULL columns, and CHECK clauses.
            for st in &plan.shadow_tables {
                let mut reason: Option<String> = None;
                if !st.added_not_null_no_default.is_empty() {
                    let non_empty_sql =
                        format!("SELECT 1 FROM {} LIMIT 1;", quote_ident(&st.table_name));
                    if let Ok(qr) = self
                        .run_hydrating_internal_sql(store, ro_target.db, &non_empty_sql, now_ms)
                        .await
                    {
                        if !qr.rows.is_empty() {
                            reason = Some(format!(
                                "cannot add NOT NULL column(s) {:?} without DEFAULT onto non-empty table '{}'",
                                st.added_not_null_no_default, st.table_name
                            ));
                        }
                    }
                }
                if reason.is_none() {
                    for col in &st.newly_not_null_existing {
                        let null_sql = format!(
                            "SELECT 1 FROM {} WHERE {} IS NULL LIMIT 1;",
                            quote_ident(&st.table_name),
                            quote_ident(col)
                        );
                        if let Ok(qr) = self
                            .run_hydrating_internal_sql(store, ro_target.db, &null_sql, now_ms)
                            .await
                        {
                            if !qr.rows.is_empty() {
                                reason = Some(format!(
                                    "live rows on target table '{}' have NULL in newly NOT NULL column '{}'",
                                    st.table_name, col
                                ));
                                break;
                            }
                        }
                    }
                }
                if reason.is_none() {
                    for chk in &st.check_clauses {
                        let chk_sql = format!(
                            "SELECT 1 FROM {} WHERE NOT ({chk}) LIMIT 1;",
                            quote_ident(&st.table_name)
                        );
                        if let Ok(qr) = self
                            .run_hydrating_internal_sql(store, ro_target.db, &chk_sql, now_ms)
                            .await
                        {
                            if !qr.rows.is_empty() {
                                reason = Some(format!(
                                    "live rows on target table '{}' violate new CHECK ({chk})",
                                    st.table_name
                                ));
                                break;
                            }
                        }
                    }
                }
                if let Some(msg) = reason {
                    for row in &mut plan.rows {
                        if row.object_type == "table"
                            && row.object_name.eq_ignore_ascii_case(&st.table_name)
                        {
                            row.conflict_reason = Some(msg.clone());
                        }
                    }
                }
            }
        }

        Ok((plan, target_state, target_objs))
    }

    /// Executes the 4-phase PlanetScale-style online Deploy Request (`ltx_deploy_branch`),
    /// copying Category B tables in bounded chunks with live DML sync triggers and recording
    /// `pre_deploy_manifest` for instant rollback.
    pub async fn deploy_branch_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        source: &str,
        target: &str,
        chunk_rows: usize,
        now_ms: i64,
    ) -> Result<DeployOutcome, EngineError> {
        let (plan, initial_target_state, initial_target_objs) = self
            .build_validated_deploy_plan_async(store, source, target, now_ms)
            .await?;
        if let Some(conflict) = plan.first_conflict() {
            return Err(EngineError::SchemaConflict(conflict));
        }

        let initial_head = initial_target_state
            .branch_ref
            .as_ref()
            .map(|r| r.head_manifest.clone())
            .ok_or_else(|| {
                EngineError::Sequencer(SequencerError::BranchNotFound(target.to_string()))
            })?;

        if plan.is_noop() {
            return Ok(DeployOutcome {
                source_branch: source.to_string(),
                target_branch: target.to_string(),
                applied_changes: 0,
                shadow_tables_copied: 0,
                backfill_batches: 0,
                new_tip_txid: initial_target_state.manifest.tip_txid,
                pre_deploy_manifest: initial_head,
            });
        }

        let applied = self
            .apply_deploy_plan_async(
                store,
                target,
                &plan,
                &initial_target_objs,
                chunk_rows,
                now_ms,
            )
            .await;
        let (final_state, total_backfill_batches) = match applied {
            Ok(done) => done,
            Err(e) => {
                if !plan.shadow_tables.is_empty() {
                    let _ = self
                        .exec_deploy_step_with_cas_retry(
                            store,
                            target,
                            &shadow_cleanup_sql(&plan),
                            PreDeployPin::Keep,
                            now_ms,
                        )
                        .await;
                }
                return Err(e);
            }
        };
        let pre_deploy_manifest = final_state
            .manifest
            .pre_deploy_manifest
            .clone()
            .unwrap_or(initial_head);

        Ok(DeployOutcome {
            source_branch: source.to_string(),
            target_branch: target.to_string(),
            applied_changes: plan.rows.len(),
            shadow_tables_copied: plan.shadow_tables.len(),
            backfill_batches: total_backfill_batches,
            new_tip_txid: final_state.manifest.tip_txid,
            pre_deploy_manifest,
        })
    }

    /// Runs the shadow copies and the cutover of `plan` on `target`, and
    /// returns the committed state and the number of backfill batches.
    async fn apply_deploy_plan_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        target: &str,
        plan: &DeployPlan,
        initial_target_objs: &[SchemaObject],
        chunk_rows: usize,
        now_ms: i64,
    ) -> Result<(BranchState, usize), EngineError> {
        // The first commit that this deploy makes on `target` records the head it
        // replaces as the pre-deploy manifest, and the later commits carry that
        // forward. The head that `target` had when the deploy started can lose its
        // segments to compaction and a GC sweep before the cutover lands.
        let mut pre_deploy = PreDeployPin::Head;

        let batch_limit = chunk_rows.max(1);
        let mut total_backfill_batches = 0usize;

        // Phase 3: Online chunked shadow-table copy with live DML sync triggers.
        for st in &plan.shadow_tables {
            let trg_ins = format!("_ltx_trg_ins_{}", st.table_name);
            let trg_upd = format!("_ltx_trg_upd_{}", st.table_name);
            let trg_del = format!("_ltx_trg_del_{}", st.table_name);
            let q_tbl = quote_ident(&st.table_name);
            let q_shd = quote_ident(&st.shadow_name);

            let cols_csv = st
                .shared_columns
                .iter()
                .map(|c| quote_ident(c))
                .collect::<Vec<_>>()
                .join(", ");
            let new_cols_csv = st
                .shared_columns
                .iter()
                .map(|c| format!("NEW.{}", quote_ident(c)))
                .collect::<Vec<_>>()
                .join(", ");

            let insert_cols = if cols_csv.is_empty() {
                "rowid".to_string()
            } else {
                format!("rowid, {cols_csv}")
            };
            let new_vals = if new_cols_csv.is_empty() {
                "NEW.rowid".to_string()
            } else {
                format!("NEW.rowid, {new_cols_csv}")
            };

            // 3.1 Setup Transaction: clean up any crashed attempt, create `_ltx_shadow_T` and
            // live DML sync triggers so concurrent writers on `target` mirror changes automatically.
            let setup_sql = format!(
                "BEGIN IMMEDIATE; \
                 DROP TRIGGER IF EXISTS {}; \
                 DROP TRIGGER IF EXISTS {}; \
                 DROP TRIGGER IF EXISTS {}; \
                 DROP TABLE IF EXISTS {q_shd}; \
                 {}; \
                 CREATE TRIGGER {} AFTER INSERT ON {q_tbl} BEGIN \
                   INSERT OR REPLACE INTO {q_shd} ({insert_cols}) VALUES ({new_vals}); \
                 END; \
                 CREATE TRIGGER {} AFTER UPDATE ON {q_tbl} BEGIN \
                   DELETE FROM {q_shd} WHERE rowid = OLD.rowid; \
                   INSERT OR REPLACE INTO {q_shd} ({insert_cols}) VALUES ({new_vals}); \
                 END; \
                 CREATE TRIGGER {} AFTER DELETE ON {q_tbl} BEGIN \
                   DELETE FROM {q_shd} WHERE rowid = OLD.rowid; \
                 END; \
                 COMMIT;",
                quote_ident(&trg_ins),
                quote_ident(&trg_upd),
                quote_ident(&trg_del),
                st.create_shadow_sql.trim().trim_end_matches(';'),
                quote_ident(&trg_ins),
                quote_ident(&trg_upd),
                quote_ident(&trg_del),
            );
            self.exec_deploy_step_with_cas_retry(store, target, &setup_sql, pre_deploy, now_ms)
                .await?;
            pre_deploy = PreDeployPin::Keep;

            // 3.2 Bounded Backfill Batches interleaved with live OLTP writers.
            let mut cursor_rowid: Option<i64> = None;
            loop {
                let where_clause = match cursor_rowid {
                    Some(last) => format!("WHERE rowid > {last}"),
                    None => String::new(),
                };
                let probe_sql = format!(
                    "SELECT MAX(sub.rid), COUNT(sub.rid) FROM (SELECT rowid AS rid FROM {q_tbl} {where_clause} ORDER BY rowid ASC LIMIT {batch_limit}) AS sub;"
                );
                let probe = self
                    .execute_async(store, Some(target), None, &probe_sql, now_ms)
                    .await?;
                let (next_max, count) = match probe.rows.first().map(|r| r.as_slice()) {
                    Some([SqlValue::Integer(max_id), SqlValue::Integer(cnt)]) if *cnt > 0 => {
                        (*max_id, *cnt)
                    }
                    _ => break,
                };

                let range = match cursor_rowid {
                    Some(last) => format!("rowid > {last} AND rowid <= {next_max}"),
                    None => format!("rowid <= {next_max}"),
                };
                // A row that breaks a constraint of the new schema fails the
                // step. The sync triggers already copied the rows they skip.
                // Foreign keys stay off so rows that already broke one copy.
                let backfill_sql = format!(
                    "PRAGMA foreign_keys = OFF; \
                     BEGIN IMMEDIATE; \
                     INSERT INTO {q_shd} ({insert_cols}) \
                     SELECT {insert_cols} FROM {q_tbl} WHERE {range} \
                     AND rowid NOT IN (SELECT rowid FROM {q_shd} WHERE {range}) ORDER BY rowid ASC; \
                     COMMIT; \
                     PRAGMA foreign_keys = ON;"
                );
                self.exec_deploy_step_with_cas_retry(
                    store,
                    target,
                    &backfill_sql,
                    PreDeployPin::Keep,
                    now_ms,
                )
                .await?;
                total_backfill_batches += 1;
                cursor_rowid = Some(next_max);
                if (count as usize) < batch_limit {
                    break;
                }
            }
        }

        // Phase 3.3 & Phase 4: Verify zero concurrent schema drift on `target`, execute single
        // atomic cutover transaction, and check `PRAGMA foreign_key_check`.
        let latest_target = self
            .refresh_branch_async(store, target, None, now_ms)
            .await?;
        let current_target_objs = match &latest_target.branch_ref {
            Some(tref) => {
                self.extract_schema_for_manifest_async(store, &tref.head_manifest, now_ms)
                    .await?
            }
            None => Vec::new(),
        };
        if current_target_objs != initial_target_objs {
            // Another concurrent `ltx_deploy_branch` modified `target`'s schema while we backfilled.
            return Err(EngineError::SchemaConflict(format!(
                "concurrent schema drift detected on target branch '{target}' during deploy"
            )));
        }

        let known_fk_violations = self
            .execute_async(
                store,
                Some(target),
                None,
                "PRAGMA foreign_key_check;",
                now_ms,
            )
            .await?
            .rows;

        let mut cutover = String::from("PRAGMA foreign_keys = OFF; BEGIN EXCLUSIVE;");
        for ddl in &plan.direct_pre_ddl {
            cutover.push(' ');
            cutover.push_str(ddl.trim().trim_end_matches(';'));
            cutover.push(';');
        }
        // Legacy rename skips re-parsing the views and triggers that name a
        // shadowed table, which fail while the table is dropped.
        cutover.push_str(" PRAGMA legacy_alter_table = ON;");
        for st in &plan.shadow_tables {
            let trg_ins = quote_ident(&format!("_ltx_trg_ins_{}", st.table_name));
            let trg_upd = quote_ident(&format!("_ltx_trg_upd_{}", st.table_name));
            let trg_del = quote_ident(&format!("_ltx_trg_del_{}", st.table_name));
            let q_tbl = quote_ident(&st.table_name);
            let q_shd = quote_ident(&st.shadow_name);
            let message = format!(
                "{DEPLOY_ASSERT_PREFIX} would lose or resurrect rows of table {}",
                st.table_name
            )
            .replace('\'', "''");
            // REPLACE writes on the table and new UNIQUE constraints can make
            // the shadow table drop or keep rows that the sync triggers miss.
            cutover.push_str(&format!(
                " SELECT _ltx_deploy_assert(\
                    NOT EXISTS (SELECT rowid FROM {q_tbl} EXCEPT SELECT rowid FROM {q_shd}) \
                    AND NOT EXISTS (SELECT rowid FROM {q_shd} EXCEPT SELECT rowid FROM {q_tbl}), \
                    '{message}');"
            ));
            cutover.push_str(&format!(
                " DROP TRIGGER IF EXISTS {trg_ins}; \
                  DROP TRIGGER IF EXISTS {trg_upd}; \
                  DROP TRIGGER IF EXISTS {trg_del}; \
                  DROP TABLE {q_tbl}; \
                  ALTER TABLE {q_shd} RENAME TO {q_tbl};"
            ));
        }
        cutover.push_str(" PRAGMA legacy_alter_table = OFF;");
        for ddl in &plan.direct_post_ddl {
            cutover.push(' ');
            cutover.push_str(ddl.trim().trim_end_matches(';'));
            cutover.push(';');
        }
        cutover.push_str(" PRAGMA foreign_key_check;");

        let final_state = self
            .exec_cutover_with_fk_check(
                store,
                target,
                &cutover,
                &known_fk_violations,
                pre_deploy,
                now_ms,
            )
            .await?;
        Ok((final_state, total_backfill_batches))
    }

    /// Drops the shadow tables and sync triggers that a deploy left on `target`, and returns
    /// their names. A deploy removes its own when it fails, but it can't when the writer lease
    /// moves to another node first or the process dies. Until they go, the triggers copy every
    /// write into a shadow table that has the new schema's constraints, so a write that the new
    /// `CHECK` or `NOT NULL` rejects fails on `target` too.
    ///
    /// Call this only when no deploy of `target` is running, such as after a deploy returned an
    /// error: it removes the objects that a running deploy depends on. It changes nothing, and
    /// commits nothing, when there is nothing to remove.
    pub async fn remove_deploy_leftovers_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        target: &str,
        now_ms: i64,
    ) -> Result<Vec<String>, EngineError> {
        validate_branch_name(target).map_err(EngineError::InvalidArgument)?;
        let found = self
            .execute_async(
                store,
                Some(target),
                None,
                "SELECT type, name FROM sqlite_schema \
                 WHERE type IN ('table', 'trigger') \
                 AND (name LIKE '\\_ltx\\_shadow\\_%' ESCAPE '\\' \
                      OR name LIKE '\\_ltx\\_trg\\_%' ESCAPE '\\') \
                 ORDER BY type DESC, rowid;",
                now_ms,
            )
            .await?;
        let mut names = Vec::new();
        let mut drops = String::from("BEGIN IMMEDIATE;");
        for row in &found.rows {
            let [SqlValue::Text(kind), SqlValue::Text(name)] = row.as_slice() else {
                continue;
            };
            let what = if kind == "trigger" {
                "TRIGGER"
            } else {
                "TABLE"
            };
            drops.push_str(&format!(" DROP {what} IF EXISTS {};", quote_ident(name)));
            names.push(name.clone());
        }
        if names.is_empty() {
            return Ok(names);
        }
        drops.push_str(" COMMIT;");
        self.exec_deploy_step_with_cas_retry(store, target, &drops, PreDeployPin::Keep, now_ms)
            .await?;
        Ok(names)
    }

    async fn exec_deploy_step_with_cas_retry<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        branch: &str,
        sql: &str,
        pre_deploy: PreDeployPin,
        now_ms: i64,
    ) -> Result<BranchState, EngineError> {
        let mut last_err = None;
        for _ in 0..8 {
            let st = self
                .refresh_branch_async(store, branch, None, now_ms)
                .await?;
            let page_size = st.manifest.page_size;
            let is_sync = self
                .ctx
                .lock()
                .expect("SharedVfsContext mutex")
                .sync_store
                .is_some();
            if is_sync && pre_deploy == PreDeployPin::Keep {
                match self
                    .execute_async(store, Some(branch), None, sql, now_ms)
                    .await
                {
                    Ok(_) => return self.refresh_branch_async(store, branch, None, now_ms).await,
                    Err(e) => {
                        // A failed step can leave the shared connection with
                        // foreign keys off.
                        let _ = self
                            .execute_async(
                                store,
                                Some(branch),
                                None,
                                "PRAGMA foreign_keys = ON;",
                                now_ms,
                            )
                            .await;
                        last_err = Some(e);
                        continue;
                    }
                }
            }

            // Run under explicit batch capture so we can attach `pre_deploy` and retry on 412 CAS!
            {
                let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
                g.group_commit_mode = true;
                g.group_batches.remove(branch);
            }
            let conn = open_raw_connection(
                &self.db_filename,
                self.ctx_id,
                branch,
                None,
                page_size,
                false,
            )?;
            let step_res = self
                .run_hydrating_internal_sql(store, conn.db, sql, now_ms)
                .await;
            drop(conn);
            let batch_opt = {
                let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
                g.group_commit_mode = false;
                g.group_batches.remove(branch)
            };
            step_res?;
            if let Some(batch) = batch_opt {
                match self
                    .commit_batch_async(store, branch, &batch, pre_deploy, now_ms)
                    .await
                {
                    Ok(committed) => {
                        // Invalidate primary connection so it picks up the newly deployed schema!
                        self.conn.take();
                        return Ok(committed);
                    }
                    Err(
                        err @ EngineError::Sequencer(
                            SequencerError::CasConflict(_)
                            | SequencerError::LeaseHeldByOther { .. }
                            | SequencerError::Fenced { .. },
                        ),
                    ) => {
                        last_err = Some(err);
                        continue;
                    }
                    Err(other) => return Err(other),
                }
            } else {
                return Ok(st);
            }
        }
        Err(last_err.unwrap_or_else(|| {
            EngineError::Sequencer(SequencerError::CasConflict(format!(
                "deploy step exceeded CAS retry budget on '{branch}'"
            )))
        }))
    }

    async fn exec_cutover_with_fk_check<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        branch: &str,
        cutover_without_commit: &str,
        known_fk_violations: &[Vec<SqlValue>],
        pre_deploy: PreDeployPin,
        now_ms: i64,
    ) -> Result<BranchState, EngineError> {
        let mut last_err = None;
        for _ in 0..6 {
            let st = self
                .refresh_branch_async(store, branch, None, now_ms)
                .await?;
            let page_size = st.manifest.page_size;
            {
                let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
                g.group_commit_mode = true;
                g.group_batches.remove(branch);
            }
            let conn = open_raw_connection(
                &self.db_filename,
                self.ctx_id,
                branch,
                None,
                page_size,
                false,
            )?;
            register_deploy_assert(conn.db)?;
            let check_res = self
                .run_hydrating_internal_sql(store, conn.db, cutover_without_commit, now_ms)
                .await;
            let qr = match check_res {
                Ok(qr) => qr,
                Err(e) => {
                    let _ = exec_raw_step_multi(conn.db, "ROLLBACK; PRAGMA foreign_keys = ON;");
                    self.ctx
                        .lock()
                        .expect("SharedVfsContext mutex")
                        .group_commit_mode = false;
                    return Err(match e {
                        EngineError::Sqlite { message, .. }
                            if message.starts_with(DEPLOY_ASSERT_PREFIX) =>
                        {
                            EngineError::SchemaConflict(message)
                        }
                        other => other,
                    });
                }
            };
            // Violations that were there before the deploy don't block it.
            let new_violation = qr
                .rows
                .iter()
                .find(|row| !known_fk_violations.contains(row));
            if let Some(violation) = new_violation {
                let _ = exec_raw_step_multi(conn.db, "ROLLBACK; PRAGMA foreign_keys = ON;");
                {
                    let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
                    g.group_commit_mode = false;
                    g.group_batches.remove(branch);
                }
                return Err(EngineError::SchemaConflict(format!(
                    "PRAGMA foreign_key_check failed during deploy cutover: {violation:?}"
                )));
            }
            let commit_res = self
                .run_hydrating_internal_sql(
                    store,
                    conn.db,
                    "COMMIT; PRAGMA foreign_keys = ON;",
                    now_ms,
                )
                .await;
            drop(conn);
            let batch_opt = {
                let mut g = self.ctx.lock().expect("SharedVfsContext mutex");
                g.group_commit_mode = false;
                g.group_batches.remove(branch)
            };
            commit_res?;
            if let Some(batch) = batch_opt {
                match self
                    .commit_batch_async(store, branch, &batch, pre_deploy, now_ms)
                    .await
                {
                    Ok(committed) => {
                        self.conn.take();
                        return Ok(committed);
                    }
                    Err(
                        err @ EngineError::Sequencer(
                            SequencerError::CasConflict(_)
                            | SequencerError::LeaseHeldByOther { .. }
                            | SequencerError::Fenced { .. },
                        ),
                    ) => {
                        last_err = Some(err);
                        continue;
                    }
                    Err(other) => return Err(other),
                }
            } else {
                return Ok(st);
            }
        }
        Err(last_err.unwrap_or_else(|| {
            EngineError::Sequencer(SequencerError::CasConflict(
                "cutover CAS retry budget exhausted".to_string(),
            ))
        }))
    }

    /// Atomically fast-forwards `target` to `source`'s head manifest via `If-Match` **only if**
    /// `target.head_manifest == source.fork_manifest` (zero diverged writes on `target`).
    pub async fn fast_forward_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        source: &str,
        target: &str,
        now_ms: i64,
    ) -> Result<u64, EngineError> {
        validate_branch_name(source).map_err(EngineError::InvalidArgument)?;
        validate_branch_name(target).map_err(EngineError::InvalidArgument)?;

        let src_state = self
            .refresh_branch_async(store, source, None, now_ms)
            .await?;
        let tgt_state = self
            .refresh_branch_async(store, target, None, now_ms)
            .await?;
        let Some(src_ref) = &src_state.branch_ref else {
            return Err(EngineError::Sequencer(SequencerError::BranchNotFound(
                source.to_string(),
            )));
        };
        let (Some(tgt_ref), Some(tgt_etag)) = (&tgt_state.branch_ref, &tgt_state.ref_etag) else {
            return Err(EngineError::Sequencer(SequencerError::BranchNotFound(
                target.to_string(),
            )));
        };

        if src_ref.fork_manifest.as_deref() != Some(tgt_ref.head_manifest.as_str()) {
            return Err(EngineError::SchemaConflict(format!(
                "cannot fast-forward '{target}' to '{source}': target head '{}' diverged from fork base '{:?}'",
                tgt_ref.head_manifest, src_ref.fork_manifest
            )));
        }

        let epoch = {
            let mut node = self.take_node();
            let ep = node
                .ensure_lease(store, target, tgt_state.manifest.epoch, now_ms)
                .await;
            self.put_node(node);
            ep?
        };
        let keys = self
            .ctx
            .lock()
            .expect("SharedVfsContext mutex")
            .node
            .keys
            .clone();

        let mut ff_manifest = src_state.manifest.clone();
        ff_manifest.branch = target.to_string();
        ff_manifest.epoch = epoch;
        ff_manifest.pre_deploy_manifest = Some(tgt_ref.head_manifest.clone());

        let ff_rel = keys.manifest_rel(
            target,
            ff_manifest.tip_txid,
            epoch,
            &self.unique_tag("ff", now_ms),
        );
        store
            .put_conditional(
                &keys.full_key(&ff_rel),
                encode_metadata(&ff_manifest),
                PutCondition::Unconditional,
                now_ms,
            )
            .await
            .map_err(SequencerError::from)?;

        let mut new_ref = tgt_ref.clone();
        new_ref.head_manifest = ff_rel;
        match store
            .put_conditional(
                &keys.ref_key(target),
                encode_metadata(&new_ref),
                PutCondition::IfMatch(tgt_etag.clone()),
                now_ms,
            )
            .await
            .map_err(SequencerError::from)?
        {
            CasWriteOutcome::Committed(_) => {
                self.conn.take();
                let updated = self
                    .refresh_branch_async(store, target, None, now_ms)
                    .await?;
                Ok(updated.manifest.tip_txid)
            }
            CasWriteOutcome::PreconditionFailed { .. } => Err(EngineError::Sequencer(
                SequencerError::CasConflict(format!("fast-forward CAS conflict on '{target}'")),
            )),
        }
    }

    /// Atomically reverts `target` back to `head_manifest.pre_deploy_manifest` via `If-Match`,
    /// bumping `epoch` so stalled post-deploy writers are fenced while restoring exact pre-deploy
    /// schema and row state bit-for-bit.
    pub async fn revert_deploy_async<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        target: &str,
        now_ms: i64,
    ) -> Result<u64, EngineError> {
        validate_branch_name(target).map_err(EngineError::InvalidArgument)?;
        let tgt_state = self
            .refresh_branch_async(store, target, None, now_ms)
            .await?;
        let (Some(tgt_ref), Some(tgt_etag)) = (&tgt_state.branch_ref, &tgt_state.ref_etag) else {
            return Err(EngineError::Sequencer(SequencerError::BranchNotFound(
                target.to_string(),
            )));
        };
        let Some(pre_rel) = &tgt_state.manifest.pre_deploy_manifest else {
            return Err(EngineError::InvalidArgument(format!(
                "branch '{target}' has no pre_deploy_manifest to revert to"
            )));
        };

        let (pre_manifest, epoch) = {
            let mut node = self.take_node();
            let pm = node.load_manifest(store, pre_rel).await;
            let ep = match &pm {
                Ok(_) => {
                    node.ensure_lease(store, target, tgt_state.manifest.epoch, now_ms)
                        .await
                }
                Err(e) => Err(e.clone()),
            };
            self.put_node(node);
            (pm?, ep?)
        };

        let keys = self
            .ctx
            .lock()
            .expect("SharedVfsContext mutex")
            .node
            .keys
            .clone();

        let mut restored = pre_manifest;
        restored.branch = target.to_string();
        restored.epoch = epoch.max(tgt_state.manifest.epoch + 1);
        restored.pre_deploy_manifest = None;

        let rev_rel = keys.manifest_rel(
            target,
            restored.tip_txid,
            restored.epoch,
            &self.unique_tag("revert", now_ms),
        );
        store
            .put_conditional(
                &keys.full_key(&rev_rel),
                encode_metadata(&restored),
                PutCondition::Unconditional,
                now_ms,
            )
            .await
            .map_err(SequencerError::from)?;

        let mut new_ref = tgt_ref.clone();
        new_ref.head_manifest = rev_rel;
        match store
            .put_conditional(
                &keys.ref_key(target),
                encode_metadata(&new_ref),
                PutCondition::IfMatch(tgt_etag.clone()),
                now_ms,
            )
            .await
            .map_err(SequencerError::from)?
        {
            CasWriteOutcome::Committed(_) => {
                self.conn.take();
                let updated = self
                    .refresh_branch_async(store, target, None, now_ms)
                    .await?;
                Ok(updated.manifest.tip_txid)
            }
            CasWriteOutcome::PreconditionFailed { .. } => Err(EngineError::Sequencer(
                SequencerError::CasConflict(format!("revert CAS conflict on '{target}'")),
            )),
        }
    }

    /// Triggers a non-destructive leveled compaction check on `branch`.
    pub async fn compact_branch_async<S: AsyncObjectStore + ?Sized>(
        &self,
        store: &S,
        branch: &str,
        force: bool,
        now_ms: i64,
    ) -> Result<bool, EngineError> {
        let mut node = self.take_node();
        let res = node
            .maybe_compact_branch(store, branch, force, now_ms)
            .await;
        self.put_node(node);
        let did_compact = res?;
        if did_compact {
            let _ = self.refresh_branch_async(store, branch, None, now_ms).await;
        }
        Ok(did_compact)
    }

    /// Runs reference-pinned mark-and-sweep garbage collection across all branches.
    pub async fn gc_sweep_async<S: AsyncObjectStore + ?Sized>(
        &self,
        store: &S,
        now_ms: i64,
    ) -> Result<GcReport, EngineError> {
        let mut node = self.take_node();
        let res = node.gc_sweep(store, now_ms).await;
        self.put_node(node);
        Ok(res?)
    }
}

async fn warm_page1_if_cold<S: AsyncObjectStore + ?Sized>(
    node: &mut NodeEngine,
    store: &S,
    pagemap: &crate::pagemap::PageMap,
) -> Result<(), SequencerError> {
    let Some(slice) = pagemap.lookup(1) else {
        return Ok(());
    };
    let fk = FrameKey::new(Arc::clone(&slice.segment_key), 1);
    if node.tier1.get_copy(&fk).is_some() || node.tier2.get(&fk, slice.frame_crc64).is_some() {
        return Ok(());
    }
    if let Some(plan) = pagemap.plan_coalesced_prefetch(1, node.cfg.prefetch_max_bytes) {
        node.hydrate_prefetch(store, &plan).await?;
    }
    Ok(())
}

fn sql_disallows_outer_savepoint(sql: &str) -> bool {
    let trimmed = sql.trim_start().to_ascii_uppercase();
    trimmed.starts_with("BEGIN")
        || trimmed.starts_with("COMMIT")
        || trimmed.starts_with("END")
        || trimmed.starts_with("ROLLBACK")
        || trimmed.starts_with("PRAGMA")
        || trimmed.starts_with("ATTACH")
        || trimmed.starts_with("DETACH")
        || trimmed.starts_with("VACUUM")
}
