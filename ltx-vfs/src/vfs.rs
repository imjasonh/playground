//! The SQLite VFS (`sqlite3_vfs` and version 3 `sqlite3_io_methods`) that
//! reads and writes a branch through [`NodeEngine`].
//!
//! The main database file reads pages from the caches and object storage and
//! hands Tier 1 frames to SQLite through `xFetch`. Page 1 always goes through
//! `xRead`, which clears the WAL version bytes and adds a per-connection bump
//! to the change counter and schema cookie, so switching branches with
//! `PRAGMA ltx_branch` makes SQLite drop its page cache. An `ATTACH` URI can
//! name a branch and a transaction ID. Temporary files live in memory.

use crate::cache::FrameKey;
use crate::ltx::DEFAULT_PAGE_SIZE;
use crate::metrics::CacheTier;
use crate::metrics::Counter;
use crate::metrics::Labels;
use crate::pagemap::validate_branch_name;
use crate::pagemap::BatchBuffer;
use crate::pagemap::PageMap;
use crate::pagemap::PrefetchPlan;
use crate::sequencer::BranchState;
use crate::sequencer::NodeConfig;
use crate::sequencer::NodeEngine;
use crate::sequencer::PreDeployPin;
use crate::sqlite_api;
use crate::store::poll_immediate;
use crate::store::SyncAsAsyncStore;
use crate::store::SyncObjectStore;
use libsqlite3_sys as ffi;
use std::collections::BTreeMap;
use std::ffi::c_char;
use std::ffi::c_int;
use std::ffi::c_void;
use std::ffi::CStr;
use std::ffi::CString;
use std::ptr;
use std::sync::atomic::AtomicU64;
use std::sync::atomic::Ordering;
use std::sync::Arc;
use std::sync::Mutex;
use std::sync::OnceLock;
#[cfg(not(target_arch = "wasm32"))]
use std::time::SystemTime;
#[cfg(not(target_arch = "wasm32"))]
use std::time::UNIX_EPOCH;

pub const LTX_VFS_NAME: &CStr = c"ltx";
const SQLITE_HEADER_MAGIC: &[u8; 16] = b"SQLite format 3\0";

/// Branch resolution request queued when an async Sans-I/O guest switches or
/// attaches a branch not yet cached in memory.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PendingBranchResolve {
    pub branch: String,
    pub snapshot_txid: Option<u64>,
}

/// Shared VFS runtime state backing all main/attached connections on one node.
pub struct SharedVfsContext {
    pub ctx_id: u64,
    pub db_filename: String,
    pub node: NodeEngine,
    pub sync_store: Option<Arc<dyn SyncObjectStore>>,
    pub now_ms: i64,
    pub branches: BTreeMap<(String, Option<u64>), BranchState>,
    /// Temporary pages hydrated during the current async SQL statement execution.
    pub statement_staging: BTreeMap<FrameKey, Vec<u8>>,
    /// Coalesced range fetches needed before retrying an async SQL statement.
    pub pending_misses: Vec<PrefetchPlan>,
    /// Branch metadata fetches needed before retrying an async SQL statement.
    pub pending_branches: Vec<PendingBranchResolve>,
    /// When `true`, `xSync` defers network commits to the outer group-commit batcher.
    pub group_commit_mode: bool,
    /// Active group-commit dirty buffer shared across batched transactions on a branch.
    pub group_batches: BTreeMap<String, BatchBuffer>,
    pub last_error: Option<String>,
    /// When `true`, `now_ms` follows the system wall clock and leases are
    /// released when the last open file on this context closes. Used by
    /// connections opened directly through the SQLite VFS (such as the loadable
    /// extension), while `LtxDatabase` supplies explicit timestamps.
    pub wall_clock: bool,
    open_files: usize,
}

/// Current wall-clock time in Unix milliseconds (or `1_000` on `wasm32`).
pub(crate) fn system_now_ms() -> i64 {
    #[cfg(not(target_arch = "wasm32"))]
    {
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(1_000, |d| d.as_millis() as i64)
    }
    #[cfg(target_arch = "wasm32")]
    {
        1_000
    }
}

impl SharedVfsContext {
    pub fn new(
        ctx_id: u64,
        db_filename: String,
        node: NodeEngine,
        sync_store: Option<Arc<dyn SyncObjectStore>>,
        now_ms: i64,
    ) -> Self {
        Self {
            ctx_id,
            db_filename,
            node,
            sync_store,
            now_ms,
            branches: BTreeMap::new(),
            statement_staging: BTreeMap::new(),
            pending_misses: Vec::new(),
            pending_branches: Vec::new(),
            group_commit_mode: false,
            group_batches: BTreeMap::new(),
            last_error: None,
            wall_clock: false,
            open_files: 0,
        }
    }

    pub(crate) fn refresh_clock(&mut self) {
        if self.wall_clock {
            self.now_ms = system_now_ms();
        }
    }

    pub fn ensure_branch_loaded(
        &mut self,
        branch: &str,
        snapshot_txid: Option<u64>,
    ) -> Result<BranchState, c_int> {
        let key = (branch.to_string(), snapshot_txid);
        if let Some(st) = self.branches.get(&key) {
            return Ok(st.clone());
        }
        if let Some(sync_store) = self.sync_store.clone() {
            let store_adapter = SyncAsAsyncStore(&*sync_store);
            match poll_immediate(self.node.resolve_branch(
                &store_adapter,
                branch,
                snapshot_txid,
                self.now_ms,
            )) {
                Ok(st) => {
                    self.branches.insert(key, st.clone());
                    Ok(st)
                }
                Err(e) => {
                    self.last_error = Some(e.to_string());
                    Err(ffi::SQLITE_ERROR)
                }
            }
        } else {
            let req = PendingBranchResolve {
                branch: branch.to_string(),
                snapshot_txid,
            };
            if !self.pending_branches.contains(&req) {
                self.pending_branches.push(req);
            }
            Err(ffi::SQLITE_IOERR)
        }
    }
}

#[derive(Default)]
struct VfsRegistry {
    by_id: BTreeMap<u64, Arc<Mutex<SharedVfsContext>>>,
    by_name: BTreeMap<String, Arc<Mutex<SharedVfsContext>>>,
}

static NEXT_CTX_ID: AtomicU64 = AtomicU64::new(1);
static REGISTRY: OnceLock<Mutex<VfsRegistry>> = OnceLock::new();

fn registry() -> &'static Mutex<VfsRegistry> {
    REGISTRY.get_or_init(|| Mutex::new(VfsRegistry::default()))
}

pub fn register_context(
    db_filename: String,
    node: NodeEngine,
    sync_store: Option<Arc<dyn SyncObjectStore>>,
    now_ms: i64,
) -> (u64, Arc<Mutex<SharedVfsContext>>) {
    let id = NEXT_CTX_ID.fetch_add(1, Ordering::Relaxed);
    let ctx = Arc::new(Mutex::new(SharedVfsContext::new(
        id,
        db_filename.clone(),
        node,
        sync_store,
        now_ms,
    )));
    let mut reg = registry().lock().expect("VfsRegistry mutex");
    reg.by_id.insert(id, Arc::clone(&ctx));
    reg.by_name.insert(db_filename, Arc::clone(&ctx));
    (id, ctx)
}

pub fn unregister_context(ctx_id: u64) {
    let mut reg = registry().lock().expect("VfsRegistry mutex");
    if let Some(ctx) = reg.by_id.remove(&ctx_id) {
        let name = ctx
            .lock()
            .expect("SharedVfsContext mutex")
            .db_filename
            .clone();
        if let Some(existing) = reg.by_name.get(&name) {
            if Arc::ptr_eq(existing, &ctx) {
                reg.by_name.remove(&name);
            }
        }
    }
}

pub fn lookup_context_by_id(ctx_id: u64) -> Option<Arc<Mutex<SharedVfsContext>>> {
    let reg = registry().lock().expect("VfsRegistry mutex");
    reg.by_id.get(&ctx_id).cloned()
}

/// Returns the ID of the context behind the `main` database of `db` when the
/// `ltx` VFS opened it.
///
/// # Safety
///
/// `db` must be an open SQLite connection.
pub unsafe fn main_db_ctx_id(db: *mut ffi::sqlite3) -> Option<u64> {
    let mut p_file: *mut ffi::sqlite3_file = ptr::null_mut();
    // SAFETY: `db` is open, and `SQLITE_FCNTL_FILE_POINTER` writes a
    // `sqlite3_file` pointer into `p_file`.
    let rc = unsafe {
        sqlite_api::file_control(
            db,
            c"main".as_ptr(),
            ffi::SQLITE_FCNTL_FILE_POINTER,
            (&mut p_file as *mut *mut ffi::sqlite3_file).cast(),
        )
    };
    // SAFETY: SQLite returned a live file of `db`, or null.
    if rc != ffi::SQLITE_OK
        || p_file.is_null()
        || !ptr::eq(unsafe { (*p_file).pMethods }, &MAIN_IO_METHODS)
    {
        return None;
    }
    // SAFETY: A file with `MAIN_IO_METHODS` is an `LtxCFile` from `vfs_open`.
    let main = unsafe { main_file(p_file) }?;
    Some(main.ctx.lock().expect("SharedVfsContext mutex").ctx_id)
}

/// Returns the bucket URI a URI filename without `bucket=` opens: `LTX_BUCKET`
/// when it is set, the same variable `sqlite3_ltxvfs_init` reads.
#[cfg(all(feature = "cloud", not(target_arch = "wasm32")))]
fn default_bucket_uri() -> Option<String> {
    std::env::var("LTX_BUCKET")
        .ok()
        .filter(|uri| !uri.trim().is_empty())
}

#[cfg(not(all(feature = "cloud", not(target_arch = "wasm32"))))]
fn default_bucket_uri() -> Option<String> {
    None
}

#[cfg(all(feature = "cloud", not(target_arch = "wasm32")))]
fn open_bucket(uri: &str) -> Result<Arc<dyn SyncObjectStore>, crate::store::StoreError> {
    crate::cloud_store::open_store_from_uri(uri)
}

#[cfg(all(not(feature = "cloud"), not(target_arch = "wasm32")))]
fn open_bucket(uri: &str) -> Result<Arc<dyn SyncObjectStore>, crate::store::StoreError> {
    if uri == "memory://" {
        return Ok(Arc::new(crate::store::MemObjectStore::new()));
    }
    let dir = uri.strip_prefix("file://").unwrap_or(uri);
    Ok(Arc::new(crate::store::FsObjectStore::new(dir)?))
}

/// Finds or creates the context for a main database that SQLite opens through
/// the `ltx` VFS.
///
/// `ctx=` names a context that `LtxDatabase` registered. Otherwise the bucket
/// is `bucket=` (any URI that `open_store_from_uri` takes), then
/// `LTX_BUCKET`, and the database ID is `db=` or the filename's stem.
/// Connections that name the same file, bucket, and database share one
/// context, and so one node and one writer lease. A file with no bucket gets
/// an in-memory store that lasts as long as the process.
fn resolve_or_create_context(
    filename: &str,
    ctx_param: Option<u64>,
    db_param: Option<String>,
    bucket_param: Option<String>,
) -> Result<Arc<Mutex<SharedVfsContext>>, c_int> {
    let bucket = bucket_param.or_else(default_bucket_uri);
    let key = match &bucket {
        Some(uri) => format!(
            "{filename}?bucket={uri}&db={}",
            db_param.as_deref().unwrap_or_default()
        ),
        None => filename.to_string(),
    };
    {
        let reg = registry().lock().expect("VfsRegistry mutex");
        if let Some(id) = ctx_param {
            if let Some(c) = reg.by_id.get(&id) {
                return Ok(Arc::clone(c));
            }
        }
        if let Some(c) = reg.by_name.get(&key) {
            return Ok(Arc::clone(c));
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    if let Some(uri) = bucket {
        let db_id = db_param.unwrap_or_else(|| {
            std::path::Path::new(filename)
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("default")
                .to_string()
        });
        let store = open_bucket(&uri).map_err(|_| ffi::SQLITE_CANTOPEN)?;
        let cfg = NodeConfig {
            node_id: format!("ext-pid-{}", std::process::id()),
            db_id,
            ..NodeConfig::default()
        };
        let node = NodeEngine::new(cfg);
        let (_, ctx) = register_context(key, node, Some(store), system_now_ms());
        ctx.lock().expect("SharedVfsContext mutex").wall_clock = true;
        return Ok(ctx);
    }

    #[cfg(target_arch = "wasm32")]
    let _ = (db_param, bucket);

    // Fallback ephemeral in-memory object store for bare `sqlite3_open_v2` calls.
    let db_id = std::path::Path::new(filename)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("default")
        .to_string();
    let store = Arc::new(crate::store::MemObjectStore::new());
    let cfg = NodeConfig {
        db_id,
        ..NodeConfig::default()
    };
    let (_, ctx) = register_context(
        filename.to_string(),
        NodeEngine::new(cfg),
        Some(store),
        system_now_ms(),
    );
    ctx.lock().expect("SharedVfsContext mutex").wall_clock = true;
    Ok(ctx)
}

// File state structures placed inside SQLite's `sqlite3_file` allocation

#[repr(C)]
struct LtxCFile {
    base: ffi::sqlite3_file,
    kind: FileKind,
}

enum FileKind {
    Main(Box<MainDbFile>),
    Temp(Box<MemTempFile>),
}

struct MainDbFile {
    ctx: Arc<Mutex<SharedVfsContext>>,
    branch: String,
    snapshot_txid: Option<u64>,
    read_only: bool,
    lock_level: c_int,
    snapshot_pagemap: Arc<PageMap>,
    /// The manifest that `snapshot_pagemap` was built from. A batch of this file's
    /// writes commits only while the branch's head is still this manifest.
    snapshot_head: Option<String>,
    local_batch: Option<BatchBuffer>,
    /// Added to page 1's change counter and schema cookie on reads and
    /// subtracted on writes. It only grows, so after `PRAGMA ltx_branch` SQLite
    /// sees new values and drops its page cache.
    virtual_bump: u32,
    max_observed_cookie: u32,
    max_observed_change: u32,
    force_cache_bust: bool,
}

#[derive(Default)]
struct MemTempFile {
    buf: Vec<u8>,
    lock_level: c_int,
}

/// Byte offset of the file change counter in Page 1.
const CHANGE_COUNTER_OFFSET: usize = 24;
/// Byte offset of the schema cookie in Page 1.
const SCHEMA_COOKIE_OFFSET: usize = 40;

/// Returns the change counter and schema cookie of `page` when it is an initialized
/// Page 1.
fn page1_counters(page: &[u8]) -> Option<(u32, u32)> {
    if page.len() < SCHEMA_COOKIE_OFFSET + 4 || &page[..16] != SQLITE_HEADER_MAGIC {
        return None;
    }
    let field = |off: usize| u32::from_be_bytes(page[off..off + 4].try_into().expect("4 bytes"));
    Some((field(CHANGE_COUNTER_OFFSET), field(SCHEMA_COOKIE_OFFSET)))
}

/// Returns the page map and head manifest of `state`, which a file keeps as its
/// snapshot.
fn snapshot_of(state: &BranchState) -> (Arc<PageMap>, Option<String>) {
    (
        Arc::clone(&state.pagemap),
        state.head_manifest().map(str::to_string),
    )
}

impl MainDbFile {
    /// Returns the writes that `snapshot_pagemap` doesn't hold yet: the branch's
    /// group-commit batch, this transaction's batch, or else the batch that
    /// earlier transactions of the same async request left for the engine to
    /// commit.
    fn pending_batch<'a>(&'a self, ctx: &'a SharedVfsContext) -> Option<&'a BatchBuffer> {
        if ctx.group_commit_mode {
            return ctx.group_batches.get(&self.branch);
        }
        self.local_batch
            .as_ref()
            .or_else(|| ctx.group_batches.get(&self.branch))
    }

    /// Returns the batch that this file's next write goes to.
    fn writable_batch<'a>(&'a mut self, ctx: &'a mut SharedVfsContext) -> &'a mut BatchBuffer {
        let page_size = self.snapshot_pagemap.page_size();
        let fresh = || {
            BatchBuffer::new(
                page_size,
                self.snapshot_pagemap.db_size_pages(),
                self.snapshot_head.clone(),
            )
        };
        if ctx.group_commit_mode {
            return ctx
                .group_batches
                .entry(self.branch.clone())
                .or_insert_with(fresh);
        }
        // Copy the batch that earlier transactions parked. A transaction that
        // ends without `xSync` drops `local_batch`, and must not drop their
        // pages with it.
        self.local_batch.get_or_insert_with(|| {
            ctx.group_batches
                .get(&self.branch)
                .cloned()
                .unwrap_or_else(fresh)
        })
    }

    fn bump_virtual_cookies(&mut self) {
        let floor = self.max_observed_cookie.max(self.max_observed_change);
        self.virtual_bump = self.virtual_bump.max(floor).wrapping_add(16);
        self.force_cache_bust = true;
    }

    /// Rewrites the part of Page 1's header that a read at `file_offset` returned in
    /// `dst`. `counters` are the stored change counter and schema cookie of an
    /// initialized Page 1.
    fn apply_page1_virtual_header(
        &mut self,
        counters: Option<(u32, u32)>,
        file_offset: usize,
        dst: &mut [u8],
    ) {
        // Mask WAL read/write versions at offsets 18..20 (`0x02` -> `0x01`) so any snapshot
        // opens without `-shm` coordination.
        for wal_off in [18usize, 19usize] {
            if wal_off >= file_offset && wal_off < file_offset + dst.len() {
                let rel = wal_off - file_offset;
                if dst[rel] == 2 {
                    dst[rel] = 1;
                }
            }
        }

        // SQLite reads the change counter (24..28) in two ways: with the whole page,
        // and in the 16 bytes at offset 24 that it compares with the copy it kept from
        // the page, to decide whether to drop its page cache. Both reads must return
        // the bumped value. Otherwise the 16 bytes of a branch can equal the copy from
        // before a switch, and SQLite keeps the pages of the branch it left.
        let Some((raw_change, raw_cookie)) = counters else {
            return;
        };
        let virt_change = raw_change.wrapping_add(self.virtual_bump);
        let virt_cookie = raw_cookie.wrapping_add(self.virtual_bump);
        self.max_observed_change = self.max_observed_change.max(virt_change);
        self.max_observed_cookie = self.max_observed_cookie.max(virt_cookie);
        for (field_off, value) in [
            (CHANGE_COUNTER_OFFSET, virt_change),
            (SCHEMA_COOKIE_OFFSET, virt_cookie),
        ] {
            for (i, byte) in value.to_be_bytes().into_iter().enumerate() {
                let off = field_off + i;
                if off >= file_offset && off < file_offset + dst.len() {
                    dst[off - file_offset] = byte;
                }
            }
        }
    }

    fn unmask_page1_for_storage(&self, page_bytes: &[u8]) -> Vec<u8> {
        let mut clean = page_bytes.to_vec();
        if clean.len() >= 44 && &clean[..16] == SQLITE_HEADER_MAGIC && self.virtual_bump > 0 {
            let virt_change = u32::from_be_bytes(clean[24..28].try_into().expect("4 bytes"));
            let virt_cookie = u32::from_be_bytes(clean[40..44].try_into().expect("4 bytes"));
            // SQLite starts both counters from 0 in an empty database, whatever the
            // bump is, so the first pages it writes there hold values below the bump.
            // Subtracting with wraparound stored values near `u32::MAX`, and a later
            // bump added to those wrapped to a small number. That number could equal
            // a cookie SQLite already held, and SQLite then kept the schema of the
            // branch it had left. An empty branch always reads as cookie 0, so a
            // stored cookie is at least 1.
            let raw_change = virt_change.saturating_sub(self.virtual_bump);
            let raw_cookie = virt_cookie.saturating_sub(self.virtual_bump).max(1);
            clean[24..28].copy_from_slice(&raw_change.to_be_bytes());
            clean[40..44].copy_from_slice(&raw_cookie.to_be_bytes());
        }
        clean
    }
}

/// Invalidates all open `MainDbFile` handles on `ctx` by bumping a generation counter
/// via `branches` refresh. Called when a fenced write rolls back or an external deploy swings refs.
pub fn refresh_cached_branch_in_ctx(ctx: &mut SharedVfsContext, state: BranchState) {
    ctx.branches.insert((state.branch.clone(), None), state);
}

unsafe fn as_ltx_file<'a>(p_file: *mut ffi::sqlite3_file) -> &'a mut LtxCFile {
    // SAFETY: Every `sqlite3_file` using `MAIN_IO_METHODS` or `TEMP_IO_METHODS` was
    // initialized in `vfs_open` as an `LtxCFile`.
    unsafe { &mut *(p_file as *mut LtxCFile) }
}

/// Returns the main database state of `p_file`, or `None` for a temp file.
unsafe fn main_file<'a>(p_file: *mut ffi::sqlite3_file) -> Option<&'a mut MainDbFile> {
    // SAFETY: The caller passes a file that `vfs_open` initialized.
    match &mut unsafe { as_ltx_file(p_file) }.kind {
        FileKind::Main(m) => Some(m),
        FileKind::Temp(_) => None,
    }
}

/// Returns the buffer of temp file `p_file`, or `None` for the main database.
unsafe fn temp_file<'a>(p_file: *mut ffi::sqlite3_file) -> Option<&'a mut MemTempFile> {
    // SAFETY: The caller passes a file that `vfs_open` initialized.
    match &mut unsafe { as_ltx_file(p_file) }.kind {
        FileKind::Temp(t) => Some(t),
        FileKind::Main(_) => None,
    }
}

unsafe fn uri_param(z_name: *const c_char, param: &CStr) -> Option<String> {
    if z_name.is_null() {
        return None;
    }
    // SAFETY: `z_name` is SQLite's open URI filename block and `param` is NUL-terminated.
    let val_ptr = unsafe { sqlite_api::uri_parameter(z_name, param.as_ptr()) };
    if val_ptr.is_null() {
        None
    } else {
        // SAFETY: `sqlite3_uri_parameter` returns a NUL-terminated string owned by SQLite.
        Some(
            unsafe { CStr::from_ptr(val_ptr) }
                .to_string_lossy()
                .into_owned(),
        )
    }
}

// Main DB `sqlite3_io_methods` (Version 3 with xFetch / xUnfetch)

unsafe extern "C" fn main_close(p_file: *mut ffi::sqlite3_file) -> c_int {
    let ctx_arc = unsafe { main_file(p_file) }.map(|f| Arc::clone(&f.ctx));
    // SAFETY: Dropping the `FileKind` constructed in `vfs_open` via `ptr::drop_in_place`.
    unsafe {
        let f = p_file as *mut LtxCFile;
        ptr::drop_in_place(&mut (*f).kind);
    }
    if let Some(ctx_arc) = ctx_arc {
        let mut ctx = ctx_arc.lock().expect("SharedVfsContext mutex");
        ctx.open_files = ctx.open_files.saturating_sub(1);
        if ctx.wall_clock && ctx.open_files == 0 {
            ctx.refresh_clock();
            if let Some(sync_store) = ctx.sync_store.clone() {
                ctx.refresh_clock();
                let now_ms = ctx.now_ms;
                let adapter = SyncAsAsyncStore(&*sync_store);
                let _ = poll_immediate(ctx.node.release_leases(&adapter, now_ms));
            }
        }
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn main_read(
    p_file: *mut ffi::sqlite3_file,
    z_buf: *mut c_void,
    i_amt: c_int,
    i_ofst: ffi::sqlite3_int64,
) -> c_int {
    if i_amt <= 0 || i_ofst < 0 {
        return ffi::SQLITE_OK;
    }
    let amt = i_amt as usize;
    let offset = i_ofst as u64;
    // SAFETY: SQLite provides a writable `z_buf` of `i_amt` bytes.
    let dst = unsafe { std::slice::from_raw_parts_mut(z_buf as *mut u8, amt) };
    // SAFETY: SQLite passes a file that `vfs_open` initialized.
    let Some(file) = (unsafe { main_file(p_file) }) else {
        return ffi::SQLITE_INTERNAL;
    };

    let ctx_arc = Arc::clone(&file.ctx);
    let mut ctx = ctx_arc.lock().expect("SharedVfsContext mutex");
    let page_size = file.snapshot_pagemap.page_size() as u64;

    let active_pages = file.pending_batch(&ctx).map_or_else(
        || file.snapshot_pagemap.db_size_pages(),
        BatchBuffer::db_size_pages,
    );
    let file_size = (active_pages as u64) * page_size;

    if offset >= file_size {
        dst.fill(0);
        return ffi::SQLITE_IOERR_SHORT_READ;
    }

    let pgno = ((offset / page_size) as u32) + 1;
    let in_page_off = (offset % page_size) as usize;
    if in_page_off + amt > page_size as usize {
        // Sub-page reads in SQLite never straddle page boundaries except header probes, which
        // lie within bytes 0..100 of page 1. Zero-fill if ever exceeded.
        dst.fill(0);
        return ffi::SQLITE_IOERR_SHORT_READ;
    }

    let counters = if let Some(dirty) = file.pending_batch(&ctx).and_then(|b| b.read_page(pgno)) {
        serve_page(dirty, in_page_off, dst)
    } else {
        let Some(slice) = file.snapshot_pagemap.lookup(pgno).cloned() else {
            dst.fill(0);
            return ffi::SQLITE_OK;
        };
        let fk = FrameKey::new(Arc::clone(&slice.segment_key), pgno);
        let counters = 'served: {
            if let Some(cached) = ctx.node.tier1.get_copy(&fk) {
                let counters = serve_page(cached, in_page_off, dst);
                ctx.node
                    .metrics
                    .add(Counter::PageReads, Labels::tier1(slice.page_kind), 1);
                break 'served counters;
            }
            if let Some(owned) = ctx.node.tier2.get(&fk, slice.frame_crc64) {
                let counters = serve_page(&owned, in_page_off, dst);
                ctx.node.tier1.insert(fk, slice.page_kind, &owned);
                ctx.node
                    .metrics
                    .add(Counter::PageReads, Labels::tier(CacheTier::Tier2), 1);
                break 'served counters;
            }
            // Pages that an async request fetched but Tier 1 had no room for.
            if let Some(staged) = ctx.statement_staging.get(&fk) {
                break 'served serve_page(staged, in_page_off, dst);
            }

            let max_prefetch = ctx.node.cfg.prefetch_max_bytes;
            let Some(plan) = file
                .snapshot_pagemap
                .plan_coalesced_prefetch(pgno, max_prefetch)
            else {
                dst.fill(0);
                return ffi::SQLITE_IOERR_READ;
            };
            let Some(sync_store) = ctx.sync_store.clone() else {
                if !ctx.pending_misses.contains(&plan) {
                    ctx.pending_misses.push(plan);
                }
                return ffi::SQLITE_IOERR_READ;
            };
            let adapter = SyncAsAsyncStore(&*sync_store);
            match poll_immediate(ctx.node.hydrate_prefetch(&adapter, &plan)) {
                Ok(fetched_pages) => match fetched_pages.iter().find(|(p, _)| *p == pgno) {
                    Some((_, bytes)) => serve_page(bytes, in_page_off, dst),
                    None => return ffi::SQLITE_IOERR_READ,
                },
                Err(e) => {
                    ctx.last_error = Some(e.to_string());
                    return ffi::SQLITE_IOERR_READ;
                }
            }
        };
        ctx.node.metrics.add(Counter::XreadCopies, Labels::NONE, 1);
        ctx.node
            .metrics
            .add(Counter::PrefetchBytesConsumed, Labels::NONE, amt as u64);
        counters
    };
    if pgno == 1 {
        file.apply_page1_virtual_header(counters, in_page_off, dst);
    }
    ffi::SQLITE_OK
}

/// Copies the bytes of `page` that a read at `in_page_off` asked for into `dst`,
/// and returns the page's counters if it is Page 1.
fn serve_page(page: &[u8], in_page_off: usize, dst: &mut [u8]) -> Option<(u32, u32)> {
    dst.copy_from_slice(&page[in_page_off..in_page_off + dst.len()]);
    page1_counters(page)
}

unsafe extern "C" fn main_write(
    p_file: *mut ffi::sqlite3_file,
    z_buf: *const c_void,
    i_amt: c_int,
    i_ofst: ffi::sqlite3_int64,
) -> c_int {
    if i_amt <= 0 || i_ofst < 0 {
        return ffi::SQLITE_OK;
    }
    // SAFETY: SQLite passes a file that `vfs_open` initialized.
    let Some(file) = (unsafe { main_file(p_file) }) else {
        return ffi::SQLITE_INTERNAL;
    };
    if file.read_only {
        return ffi::SQLITE_READONLY;
    }

    let page_size = file.snapshot_pagemap.page_size();
    if (i_amt as u32) != page_size || !(i_ofst as u64).is_multiple_of(page_size as u64) {
        return ffi::SQLITE_IOERR_WRITE;
    }
    let pgno = ((i_ofst as u64 / page_size as u64) as u32) + 1;
    // SAFETY: SQLite passes `i_amt` readable bytes in `z_buf`.
    let raw_slice = unsafe { std::slice::from_raw_parts(z_buf as *const u8, i_amt as usize) };
    let clean_page = if pgno == 1 {
        file.unmask_page1_for_storage(raw_slice)
    } else {
        raw_slice.to_vec()
    };

    let ctx_arc = Arc::clone(&file.ctx);
    let mut ctx = ctx_arc.lock().expect("SharedVfsContext mutex");
    file.writable_batch(&mut ctx).write_page(pgno, &clean_page);
    ffi::SQLITE_OK
}

unsafe extern "C" fn main_truncate(
    p_file: *mut ffi::sqlite3_file,
    size: ffi::sqlite3_int64,
) -> c_int {
    if size < 0 {
        return ffi::SQLITE_IOERR_TRUNCATE;
    }
    // SAFETY: SQLite passes a file that `vfs_open` initialized.
    let Some(file) = (unsafe { main_file(p_file) }) else {
        return ffi::SQLITE_INTERNAL;
    };
    if file.read_only {
        return ffi::SQLITE_READONLY;
    }
    let page_size = file.snapshot_pagemap.page_size();
    let new_pages = ((size as u64) / (page_size as u64)) as u32;
    let ctx_arc = Arc::clone(&file.ctx);
    let mut ctx = ctx_arc.lock().expect("SharedVfsContext mutex");
    file.writable_batch(&mut ctx).truncate_pages(new_pages);
    ffi::SQLITE_OK
}

unsafe extern "C" fn main_sync(p_file: *mut ffi::sqlite3_file, _flags: c_int) -> c_int {
    // SAFETY: SQLite passes a file that `vfs_open` initialized.
    let Some(file) = (unsafe { main_file(p_file) }) else {
        return ffi::SQLITE_INTERNAL;
    };
    let ctx_arc = Arc::clone(&file.ctx);
    let mut ctx = ctx_arc.lock().expect("SharedVfsContext mutex");
    if ctx.group_commit_mode {
        if let Some(batch) = ctx.group_batches.get_mut(&file.branch) {
            batch.record_tx_committed();
        }
        return ffi::SQLITE_OK;
    }

    let Some(mut batch) = file.local_batch.take() else {
        return ffi::SQLITE_OK;
    };
    batch.record_tx_committed();

    let Some(sync_store) = ctx.sync_store.clone() else {
        // The async executor commits the batch after SQLite returns. The batch
        // already holds the pages of any batch parked earlier in the request.
        ctx.group_batches.insert(file.branch.clone(), batch);
        return ffi::SQLITE_OK;
    };

    ctx.refresh_clock();
    let now_ms = ctx.now_ms;
    let adapter = SyncAsAsyncStore(&*sync_store);
    let cur_state =
        match poll_immediate(
            ctx.node
                .resolve_branch(&adapter, &file.branch, None, now_ms),
        ) {
            Ok(st) => st,
            Err(e) => {
                ctx.last_error = Some(e.to_string());
                file.bump_virtual_cookies();
                return ffi::SQLITE_IOERR_FSYNC;
            }
        };
    match poll_immediate(ctx.node.commit_batch(
        &adapter,
        &cur_state,
        &batch,
        PreDeployPin::Keep,
        now_ms,
    )) {
        Ok(new_state) => {
            (file.snapshot_pagemap, file.snapshot_head) = snapshot_of(&new_state);
            refresh_cached_branch_in_ctx(&mut ctx, new_state);
            ffi::SQLITE_OK
        }
        Err(e) => {
            ctx.last_error = Some(e.to_string());
            if let Ok(fresh) =
                poll_immediate(
                    ctx.node
                        .resolve_branch(&adapter, &file.branch, None, now_ms),
                )
            {
                (file.snapshot_pagemap, file.snapshot_head) = snapshot_of(&fresh);
                refresh_cached_branch_in_ctx(&mut ctx, fresh);
            }
            file.bump_virtual_cookies();
            ffi::SQLITE_BUSY
        }
    }
}

unsafe extern "C" fn main_file_size(
    p_file: *mut ffi::sqlite3_file,
    p_size: *mut ffi::sqlite3_int64,
) -> c_int {
    // SAFETY: SQLite passes a file that `vfs_open` initialized.
    let Some(file) = (unsafe { main_file(p_file) }) else {
        return ffi::SQLITE_INTERNAL;
    };
    let ctx = file.ctx.lock().expect("SharedVfsContext mutex");
    let page_size = file.snapshot_pagemap.page_size() as i64;
    let pages = file.pending_batch(&ctx).map_or_else(
        || file.snapshot_pagemap.db_size_pages(),
        BatchBuffer::db_size_pages,
    );
    drop(ctx);
    // SAFETY: SQLite passes a valid output pointer `p_size`.
    unsafe {
        *p_size = (pages as i64) * page_size;
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn main_lock(p_file: *mut ffi::sqlite3_file, e_lock: c_int) -> c_int {
    // SAFETY: SQLite passes a file that `vfs_open` initialized.
    let Some(file) = (unsafe { main_file(p_file) }) else {
        return ffi::SQLITE_INTERNAL;
    };
    if e_lock > ffi::SQLITE_LOCK_SHARED && file.read_only {
        return ffi::SQLITE_READONLY;
    }
    if file.lock_level == ffi::SQLITE_LOCK_NONE && e_lock >= ffi::SQLITE_LOCK_SHARED {
        let mut ctx = file.ctx.lock().expect("SharedVfsContext mutex");
        let prev_head = file.snapshot_head.clone();
        if file.snapshot_txid.is_none() {
            if let Some(sync_store) = ctx.sync_store.clone() {
                if !ctx.group_commit_mode {
                    ctx.refresh_clock();
                    let now_ms = ctx.now_ms;
                    let adapter = SyncAsAsyncStore(&*sync_store);
                    if let Ok(fresh) = poll_immediate(ctx.node.resolve_branch(
                        &adapter,
                        &file.branch,
                        None,
                        now_ms,
                    )) {
                        refresh_cached_branch_in_ctx(&mut ctx, fresh);
                    }
                }
            }
        }
        if let Some(st) = ctx.branches.get(&(file.branch.clone(), file.snapshot_txid)) {
            (file.snapshot_pagemap, file.snapshot_head) = snapshot_of(st);
        }
        // Compare manifests, not `PageMap` pointers: the node rebuilds the page
        // map of an empty branch, or of a manifest it dropped from its cache, on
        // every resolve.
        let changed_externally = file.snapshot_head != prev_head;
        drop(ctx);
        if changed_externally || file.force_cache_bust {
            file.bump_virtual_cookies();
            file.force_cache_bust = false;
        }
    }
    file.lock_level = e_lock;
    ffi::SQLITE_OK
}

unsafe extern "C" fn main_unlock(p_file: *mut ffi::sqlite3_file, e_lock: c_int) -> c_int {
    // SAFETY: SQLite passes a file that `vfs_open` initialized.
    let Some(file) = (unsafe { main_file(p_file) }) else {
        return ffi::SQLITE_INTERNAL;
    };
    if e_lock == ffi::SQLITE_LOCK_NONE {
        // Discard any uncommitted local dirty pages if SQLite rolled back without xSync.
        file.local_batch = None;
    }
    file.lock_level = e_lock;
    ffi::SQLITE_OK
}

unsafe extern "C" fn main_check_reserved_lock(
    p_file: *mut ffi::sqlite3_file,
    p_res_out: *mut c_int,
) -> c_int {
    // SAFETY: SQLite passes a file that `vfs_open` initialized.
    let Some(file) = (unsafe { main_file(p_file) }) else {
        return ffi::SQLITE_INTERNAL;
    };
    // SAFETY: SQLite passes a valid output pointer.
    unsafe {
        *p_res_out = i32::from(file.lock_level >= ffi::SQLITE_LOCK_RESERVED);
    }
    ffi::SQLITE_OK
}

unsafe fn sqlite_mprintf_str(msg: &str) -> *mut c_char {
    let clean = msg.replace('\0', " ");
    let Ok(cstr) = CString::new(clean) else {
        return ptr::null_mut();
    };
    // SAFETY: `%s` formats the NUL-terminated `cstr` into a `sqlite3_malloc` buffer
    // that SQLite frees after handling `SQLITE_FCNTL_PRAGMA`.
    unsafe { sqlite_api::mprintf_str(cstr.as_ptr()) }
}

unsafe extern "C" fn main_file_control(
    p_file: *mut ffi::sqlite3_file,
    op: c_int,
    p_arg: *mut c_void,
) -> c_int {
    // SAFETY: SQLite passes a file that `vfs_open` initialized.
    let Some(file) = (unsafe { main_file(p_file) }) else {
        return ffi::SQLITE_NOTFOUND;
    };

    if op == ffi::SQLITE_FCNTL_MMAP_SIZE {
        if !p_arg.is_null() {
            // SAFETY: `p_arg` is `*mut sqlite3_int64` for `SQLITE_FCNTL_MMAP_SIZE`.
            unsafe {
                let sz = p_arg as *mut ffi::sqlite3_int64;
                if *sz < 0 {
                    *sz = 256 * 1024 * 1024;
                }
            }
        }
        return ffi::SQLITE_OK;
    }

    if op == ffi::SQLITE_FCNTL_PRAGMA && !p_arg.is_null() {
        // SAFETY: For `SQLITE_FCNTL_PRAGMA`, `p_arg` is `*mut *mut c_char` (`azArg[0..=2]`).
        let az_arg = p_arg as *mut *mut c_char;
        // SAFETY: `azArg[1]` is always the non-null pragma name.
        let name_ptr = unsafe { *az_arg.add(1) };
        if name_ptr.is_null() {
            return ffi::SQLITE_NOTFOUND;
        }
        // SAFETY: `name_ptr` is a valid NUL-terminated C string.
        let pragma_name = unsafe { CStr::from_ptr(name_ptr) }.to_string_lossy();
        if pragma_name.eq_ignore_ascii_case("ltx_branch") {
            // SAFETY: `azArg[2]` is either NULL (query) or NUL-terminated RHS value.
            let rhs_ptr = unsafe { *az_arg.add(2) };
            if rhs_ptr.is_null() {
                // SAFETY: `azArg[0]` is SQLite's result/error slot.
                unsafe {
                    *az_arg = sqlite_mprintf_str(&file.branch);
                }
                return ffi::SQLITE_OK;
            }
            if file.lock_level > ffi::SQLITE_LOCK_NONE || file.local_batch.is_some() {
                // SAFETY: `azArg[0]` holds error message on non-OK return.
                unsafe {
                    *az_arg = sqlite_mprintf_str(
                        "cannot switch PRAGMA ltx_branch inside an active transaction",
                    );
                }
                return ffi::SQLITE_BUSY;
            }
            // SAFETY: `rhs_ptr` is non-null NUL-terminated string.
            let raw_target = unsafe { CStr::from_ptr(rhs_ptr) }.to_string_lossy();
            let target_branch = raw_target.trim().trim_matches('\'').trim_matches('"');
            if let Err(msg) = validate_branch_name(target_branch) {
                // SAFETY: `azArg[0]` error slot.
                unsafe {
                    *az_arg = sqlite_mprintf_str(&msg);
                }
                return ffi::SQLITE_ERROR;
            }

            let mut ctx = file.ctx.lock().expect("SharedVfsContext mutex");
            match ctx.ensure_branch_loaded(target_branch, None) {
                Ok(st) => {
                    drop(ctx);
                    file.branch = target_branch.to_string();
                    file.snapshot_txid = None;
                    file.read_only = false;
                    (file.snapshot_pagemap, file.snapshot_head) = snapshot_of(&st);
                    file.bump_virtual_cookies();
                    // SAFETY: Return new branch name to caller.
                    unsafe {
                        *az_arg = sqlite_mprintf_str(&file.branch);
                    }
                    return ffi::SQLITE_OK;
                }
                Err(code) => {
                    let err_msg = ctx
                        .last_error
                        .clone()
                        .unwrap_or_else(|| format!("branch '{target_branch}' unavailable"));
                    drop(ctx);
                    if code != ffi::SQLITE_IOERR {
                        // SAFETY: `azArg[0]` error slot.
                        unsafe {
                            *az_arg = sqlite_mprintf_str(&err_msg);
                        }
                    }
                    return code;
                }
            }
        }
        if pragma_name.eq_ignore_ascii_case("ltx_txid") {
            let tip = file.snapshot_pagemap.tip_txid().to_string();
            // SAFETY: `azArg[0]` result slot.
            unsafe {
                *az_arg = sqlite_mprintf_str(&tip);
            }
            return ffi::SQLITE_OK;
        }
    }

    ffi::SQLITE_NOTFOUND
}

unsafe extern "C" fn main_sector_size(p_file: *mut ffi::sqlite3_file) -> c_int {
    // SAFETY: Valid `LtxCFile` handle.
    match unsafe { main_file(p_file) } {
        Some(m) => m.snapshot_pagemap.page_size() as c_int,
        None => DEFAULT_PAGE_SIZE as c_int,
    }
}

unsafe extern "C" fn main_device_characteristics(_p_file: *mut ffi::sqlite3_file) -> c_int {
    ffi::SQLITE_IOCAP_ATOMIC4K
        | ffi::SQLITE_IOCAP_SAFE_APPEND
        | ffi::SQLITE_IOCAP_SEQUENTIAL
        | ffi::SQLITE_IOCAP_POWERSAFE_OVERWRITE
}

unsafe extern "C" fn main_shm_map(
    _p_file: *mut ffi::sqlite3_file,
    _i_pg: c_int,
    _pgsz: c_int,
    _b_extend: c_int,
    pp: *mut *mut c_void,
) -> c_int {
    if !pp.is_null() {
        // SAFETY: Output pointer cleared.
        unsafe { *pp = ptr::null_mut() };
    }
    ffi::SQLITE_IOERR_SHMMAP
}

unsafe extern "C" fn main_shm_lock(
    _p_file: *mut ffi::sqlite3_file,
    _offset: c_int,
    _n: c_int,
    _flags: c_int,
) -> c_int {
    ffi::SQLITE_IOERR_SHMLOCK
}

unsafe extern "C" fn main_shm_barrier(_p_file: *mut ffi::sqlite3_file) {}

unsafe extern "C" fn main_shm_unmap(_p_file: *mut ffi::sqlite3_file, _delete_flag: c_int) -> c_int {
    ffi::SQLITE_OK
}

unsafe extern "C" fn main_fetch(
    p_file: *mut ffi::sqlite3_file,
    i_ofst: ffi::sqlite3_int64,
    i_amt: c_int,
    pp: *mut *mut c_void,
) -> c_int {
    // SAFETY: `pp` is SQLite's non-null output pointer for `xFetch`.
    unsafe {
        *pp = ptr::null_mut();
    }
    if i_ofst <= 0 || i_amt <= 0 {
        // Page 1 goes through `xRead`, which rewrites parts of its header.
        return ffi::SQLITE_OK;
    }
    // SAFETY: SQLite passes a file that `vfs_open` initialized.
    let Some(file) = (unsafe { main_file(p_file) }) else {
        return ffi::SQLITE_OK;
    };

    let page_size = file.snapshot_pagemap.page_size() as u64;
    if (i_amt as u64) != page_size || !(i_ofst as u64).is_multiple_of(page_size) {
        return ffi::SQLITE_OK;
    }
    let pgno = ((i_ofst as u64 / page_size) as u32) + 1;

    let ctx_arc = Arc::clone(&file.ctx);
    let mut ctx = ctx_arc.lock().expect("SharedVfsContext mutex");
    if file
        .pending_batch(&ctx)
        .and_then(|b| b.read_page(pgno))
        .is_some()
    {
        return ffi::SQLITE_OK;
    }

    let Some(slice) = file.snapshot_pagemap.lookup(pgno).cloned() else {
        return ffi::SQLITE_OK;
    };
    let fk = FrameKey::new(Arc::clone(&slice.segment_key), pgno);

    // `xFetch` hands out pointers into Tier 1 only.
    if ctx.node.tier1.get_copy(&fk).is_none() {
        if let Some(owned) = ctx.node.tier2.get(&fk, slice.frame_crc64) {
            ctx.node.tier1.insert(fk.clone(), slice.page_kind, &owned);
            ctx.node
                .metrics
                .add(Counter::PageReads, Labels::tier(CacheTier::Tier2), 1);
        }
    }

    if let Some(ptr) = ctx.node.tier1.fetch_zero_copy(&fk) {
        ctx.node
            .metrics
            .add(Counter::PageReads, Labels::tier1(slice.page_kind), 1);
        ctx.node.metrics.add(Counter::XfetchHits, Labels::NONE, 1);
        ctx.node
            .metrics
            .add(Counter::PrefetchBytesConsumed, Labels::NONE, page_size);
        // SAFETY: `ptr` points to a 4 KB-aligned `FrameSlot` whose `borrow_count` is now `>= 1`.
        unsafe {
            *pp = ptr as *mut c_void;
        }
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn main_unfetch(
    p_file: *mut ffi::sqlite3_file,
    _i_ofst: ffi::sqlite3_int64,
    p: *mut c_void,
) -> c_int {
    if p.is_null() {
        return ffi::SQLITE_OK;
    }
    // SAFETY: SQLite passes a file that `vfs_open` initialized.
    let Some(file) = (unsafe { main_file(p_file) }) else {
        return ffi::SQLITE_OK;
    };
    let mut ctx = file.ctx.lock().expect("SharedVfsContext mutex");
    match ctx.node.tier1.unfetch(p as *const u8) {
        Ok(()) => ffi::SQLITE_OK,
        Err(msg) => {
            ctx.last_error = Some(msg);
            ffi::SQLITE_IOERR
        }
    }
}

static MAIN_IO_METHODS: ffi::sqlite3_io_methods = ffi::sqlite3_io_methods {
    iVersion: 3,
    xClose: Some(main_close),
    xRead: Some(main_read),
    xWrite: Some(main_write),
    xTruncate: Some(main_truncate),
    xSync: Some(main_sync),
    xFileSize: Some(main_file_size),
    xLock: Some(main_lock),
    xUnlock: Some(main_unlock),
    xCheckReservedLock: Some(main_check_reserved_lock),
    xFileControl: Some(main_file_control),
    xSectorSize: Some(main_sector_size),
    xDeviceCharacteristics: Some(main_device_characteristics),
    xShmMap: Some(main_shm_map),
    xShmLock: Some(main_shm_lock),
    xShmBarrier: Some(main_shm_barrier),
    xShmUnmap: Some(main_shm_unmap),
    xFetch: Some(main_fetch),
    xUnfetch: Some(main_unfetch),
};

// In-memory Temp / Journal `sqlite3_io_methods` (Version 1)

unsafe extern "C" fn temp_read(
    p_file: *mut ffi::sqlite3_file,
    z_buf: *mut c_void,
    i_amt: c_int,
    i_ofst: ffi::sqlite3_int64,
) -> c_int {
    if i_amt <= 0 || i_ofst < 0 {
        return ffi::SQLITE_OK;
    }
    let amt = i_amt as usize;
    let off = usize::try_from(i_ofst).unwrap_or(usize::MAX);
    // SAFETY: Writable output buffer provided by SQLite.
    let dst = unsafe { std::slice::from_raw_parts_mut(z_buf as *mut u8, amt) };
    // SAFETY: SQLite passes a file that `vfs_open` initialized.
    let Some(temp) = (unsafe { temp_file(p_file) }) else {
        return ffi::SQLITE_INTERNAL;
    };
    if off >= temp.buf.len() {
        dst.fill(0);
        return ffi::SQLITE_IOERR_SHORT_READ;
    }
    let avail = (temp.buf.len() - off).min(amt);
    dst[..avail].copy_from_slice(&temp.buf[off..off + avail]);
    if avail < amt {
        dst[avail..].fill(0);
        return ffi::SQLITE_IOERR_SHORT_READ;
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn temp_write(
    p_file: *mut ffi::sqlite3_file,
    z_buf: *const c_void,
    i_amt: c_int,
    i_ofst: ffi::sqlite3_int64,
) -> c_int {
    if i_amt <= 0 || i_ofst < 0 {
        return ffi::SQLITE_OK;
    }
    let amt = i_amt as usize;
    let Some(end) = usize::try_from(i_ofst)
        .ok()
        .and_then(|off| off.checked_add(amt))
    else {
        return ffi::SQLITE_FULL;
    };
    // SAFETY: Readable buffer provided by SQLite.
    let src = unsafe { std::slice::from_raw_parts(z_buf as *const u8, amt) };
    // SAFETY: SQLite passes a file that `vfs_open` initialized.
    let Some(temp) = (unsafe { temp_file(p_file) }) else {
        return ffi::SQLITE_INTERNAL;
    };
    if end > temp.buf.len() {
        temp.buf.resize(end, 0);
    }
    temp.buf[end - amt..end].copy_from_slice(src);
    ffi::SQLITE_OK
}

unsafe extern "C" fn temp_truncate(
    p_file: *mut ffi::sqlite3_file,
    size: ffi::sqlite3_int64,
) -> c_int {
    if size < 0 {
        return ffi::SQLITE_IOERR_TRUNCATE;
    }
    // SAFETY: SQLite passes a file that `vfs_open` initialized.
    let Some(temp) = (unsafe { temp_file(p_file) }) else {
        return ffi::SQLITE_INTERNAL;
    };
    temp.buf
        .truncate(usize::try_from(size).unwrap_or(usize::MAX));
    ffi::SQLITE_OK
}

unsafe extern "C" fn temp_sync(_p_file: *mut ffi::sqlite3_file, _flags: c_int) -> c_int {
    ffi::SQLITE_OK
}

unsafe extern "C" fn temp_file_size(
    p_file: *mut ffi::sqlite3_file,
    p_size: *mut ffi::sqlite3_int64,
) -> c_int {
    // SAFETY: SQLite passes a file that `vfs_open` initialized.
    let Some(temp) = (unsafe { temp_file(p_file) }) else {
        return ffi::SQLITE_INTERNAL;
    };
    // SAFETY: Valid output pointer.
    unsafe {
        *p_size = temp.buf.len() as i64;
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn temp_lock(p_file: *mut ffi::sqlite3_file, e_lock: c_int) -> c_int {
    // SAFETY: SQLite passes a file that `vfs_open` initialized.
    let Some(temp) = (unsafe { temp_file(p_file) }) else {
        return ffi::SQLITE_INTERNAL;
    };
    temp.lock_level = e_lock;
    ffi::SQLITE_OK
}

unsafe extern "C" fn temp_unlock(p_file: *mut ffi::sqlite3_file, e_lock: c_int) -> c_int {
    // SAFETY: SQLite passes a file that `vfs_open` initialized.
    let Some(temp) = (unsafe { temp_file(p_file) }) else {
        return ffi::SQLITE_INTERNAL;
    };
    temp.lock_level = e_lock;
    ffi::SQLITE_OK
}

unsafe extern "C" fn temp_check_reserved_lock(
    _p_file: *mut ffi::sqlite3_file,
    p_res_out: *mut c_int,
) -> c_int {
    // SAFETY: Valid output pointer.
    unsafe {
        *p_res_out = 0;
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn temp_file_control(
    _p_file: *mut ffi::sqlite3_file,
    _op: c_int,
    _p_arg: *mut c_void,
) -> c_int {
    ffi::SQLITE_NOTFOUND
}

unsafe extern "C" fn temp_sector_size(_p_file: *mut ffi::sqlite3_file) -> c_int {
    DEFAULT_PAGE_SIZE as c_int
}

unsafe extern "C" fn temp_device_characteristics(_p_file: *mut ffi::sqlite3_file) -> c_int {
    ffi::SQLITE_IOCAP_ATOMIC | ffi::SQLITE_IOCAP_SAFE_APPEND | ffi::SQLITE_IOCAP_SEQUENTIAL
}

static TEMP_IO_METHODS: ffi::sqlite3_io_methods = ffi::sqlite3_io_methods {
    iVersion: 1,
    xClose: Some(main_close),
    xRead: Some(temp_read),
    xWrite: Some(temp_write),
    xTruncate: Some(temp_truncate),
    xSync: Some(temp_sync),
    xFileSize: Some(temp_file_size),
    xLock: Some(temp_lock),
    xUnlock: Some(temp_unlock),
    xCheckReservedLock: Some(temp_check_reserved_lock),
    xFileControl: Some(temp_file_control),
    xSectorSize: Some(temp_sector_size),
    xDeviceCharacteristics: Some(temp_device_characteristics),
    xShmMap: None,
    xShmLock: None,
    xShmBarrier: None,
    xShmUnmap: None,
    xFetch: None,
    xUnfetch: None,
};

// `sqlite3_vfs` callbacks

unsafe extern "C" fn vfs_open(
    _p_vfs: *mut ffi::sqlite3_vfs,
    z_name: *const c_char,
    p_file: *mut ffi::sqlite3_file,
    flags: c_int,
    p_out_flags: *mut c_int,
) -> c_int {
    // SAFETY: Zero `pMethods` first so SQLite will not call `xClose` if `xOpen` returns an error.
    unsafe {
        (*p_file).pMethods = ptr::null();
    }

    let is_main = (flags & ffi::SQLITE_OPEN_MAIN_DB) != 0;
    if !is_main {
        let out = LtxCFile {
            base: ffi::sqlite3_file {
                pMethods: &TEMP_IO_METHODS,
            },
            kind: FileKind::Temp(Box::default()),
        };
        // SAFETY: `szOsFile` was registered as `size_of::<LtxCFile>()`.
        unsafe {
            ptr::write(p_file as *mut LtxCFile, out);
            if !p_out_flags.is_null() {
                *p_out_flags = flags;
            }
        }
        return ffi::SQLITE_OK;
    }

    let filename = if z_name.is_null() {
        "memory.db".to_string()
    } else {
        // SAFETY: Non-null NUL-terminated filename string.
        unsafe { CStr::from_ptr(z_name) }
            .to_string_lossy()
            .into_owned()
    };

    // SAFETY: `z_name` is SQLite's open URI string block.
    let ctx_param = unsafe { uri_param(z_name, c"ctx") }.and_then(|v| v.parse::<u64>().ok());
    // SAFETY: URI parameter extraction.
    let branch = unsafe { uri_param(z_name, c"branch") }.unwrap_or_else(|| "main".to_string());
    if validate_branch_name(&branch).is_err() {
        return ffi::SQLITE_CANTOPEN;
    }
    // SAFETY: URI parameter extraction.
    let txid_raw = unsafe { uri_param(z_name, c"txid") };
    let snapshot_txid = match txid_raw {
        None => None,
        Some(s) => match s.parse::<u64>() {
            Ok(v) if v > 0 => Some(v),
            _ => return ffi::SQLITE_CANTOPEN,
        },
    };
    // SAFETY: URI parameter extraction.
    let db_param = unsafe { uri_param(z_name, c"db") };
    // SAFETY: URI parameter extraction.
    let bucket_param = unsafe { uri_param(z_name, c"bucket") };

    let ctx = match resolve_or_create_context(&filename, ctx_param, db_param, bucket_param) {
        Ok(c) => c,
        Err(rc) => return rc,
    };

    let branch_state = {
        let mut guard = ctx.lock().expect("SharedVfsContext mutex");
        guard.refresh_clock();
        match guard.ensure_branch_loaded(&branch, snapshot_txid) {
            Ok(st) => {
                guard.open_files += 1;
                st
            }
            Err(rc) => return rc,
        }
    };

    let read_only = (flags & ffi::SQLITE_OPEN_READONLY) != 0 || snapshot_txid.is_some();
    let (snapshot_pagemap, snapshot_head) = snapshot_of(&branch_state);
    let main_file = MainDbFile {
        ctx,
        branch,
        snapshot_txid,
        read_only,
        lock_level: ffi::SQLITE_LOCK_NONE,
        snapshot_pagemap,
        snapshot_head,
        local_batch: None,
        virtual_bump: 0,
        max_observed_cookie: 0,
        max_observed_change: 0,
        force_cache_bust: false,
    };

    let out = LtxCFile {
        base: ffi::sqlite3_file {
            pMethods: &MAIN_IO_METHODS,
        },
        kind: FileKind::Main(Box::new(main_file)),
    };
    // SAFETY: `szOsFile` matches `size_of::<LtxCFile>()`.
    unsafe {
        ptr::write(p_file as *mut LtxCFile, out);
        if !p_out_flags.is_null() {
            let mut out_f = flags;
            if read_only {
                out_f = (out_f & !ffi::SQLITE_OPEN_READWRITE) | ffi::SQLITE_OPEN_READONLY;
            }
            *p_out_flags = out_f;
        }
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn vfs_delete(
    _p_vfs: *mut ffi::sqlite3_vfs,
    _z_name: *const c_char,
    _sync_dir: c_int,
) -> c_int {
    // Journals live in memory and go away when SQLite closes them.
    ffi::SQLITE_OK
}

unsafe extern "C" fn vfs_access(
    _p_vfs: *mut ffi::sqlite3_vfs,
    _z_name: *const c_char,
    _flags: c_int,
    p_res_out: *mut c_int,
) -> c_int {
    // Report journals / WAL sidecars as absent (`0`) so SQLite never attempts hot-journal recovery.
    if !p_res_out.is_null() {
        // SAFETY: Valid output pointer.
        unsafe { *p_res_out = 0 };
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn vfs_full_pathname(
    _p_vfs: *mut ffi::sqlite3_vfs,
    z_name: *const c_char,
    n_out: c_int,
    z_out: *mut c_char,
) -> c_int {
    if z_name.is_null() || z_out.is_null() || n_out <= 0 {
        return ffi::SQLITE_CANTOPEN;
    }
    // SAFETY: `z_name` is NUL-terminated and `z_out` has `n_out` writable bytes.
    let bytes = unsafe { CStr::from_ptr(z_name) }.to_bytes_with_nul();
    if bytes.len() > n_out as usize {
        return ffi::SQLITE_CANTOPEN;
    }
    // SAFETY: Bounds checked above.
    unsafe {
        ptr::copy_nonoverlapping(bytes.as_ptr() as *const c_char, z_out, bytes.len());
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn vfs_randomness(
    _p_vfs: *mut ffi::sqlite3_vfs,
    n_byte: c_int,
    z_out: *mut c_char,
) -> c_int {
    if n_byte <= 0 || z_out.is_null() {
        return 0;
    }
    // A fixed xorshift stream keeps simulations deterministic.
    static RNG_SEQ: AtomicU64 = AtomicU64::new(0x517c_c1b7_2722_0a95);
    let mut state = RNG_SEQ.fetch_add(0x9e37_79b9_7f4a_7c15, Ordering::Relaxed);
    // SAFETY: `z_out` has `n_byte` writable bytes.
    let dst = unsafe { std::slice::from_raw_parts_mut(z_out as *mut u8, n_byte as usize) };
    for b in dst.iter_mut() {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        *b = (state & 0xff) as u8;
    }
    n_byte
}

unsafe extern "C" fn vfs_sleep(_p_vfs: *mut ffi::sqlite3_vfs, microseconds: c_int) -> c_int {
    microseconds
}

/// Milliseconds since the Julian day epoch, as `xCurrentTimeInt64` reports
/// them. On wasm32 the time stays at 2026-01-01T00:00:00Z, so that simulations
/// read no ambient clock.
fn julian_day_ms() -> i64 {
    #[cfg(target_arch = "wasm32")]
    {
        212_633_985_600_000
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        const UNIX_EPOCH_JULIAN_MS: i64 = 210_866_760_000_000;
        let since_unix = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| i64::try_from(d.as_millis()).unwrap_or(i64::MAX));
        UNIX_EPOCH_JULIAN_MS.saturating_add(since_unix)
    }
}

unsafe extern "C" fn vfs_current_time(
    _p_vfs: *mut ffi::sqlite3_vfs,
    p_time_out: *mut f64,
) -> c_int {
    if !p_time_out.is_null() {
        // SAFETY: SQLite passes a valid output pointer.
        unsafe { *p_time_out = julian_day_ms() as f64 / 86_400_000.0 };
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn vfs_current_time_int64(
    _p_vfs: *mut ffi::sqlite3_vfs,
    p_time_out: *mut ffi::sqlite3_int64,
) -> c_int {
    if !p_time_out.is_null() {
        // SAFETY: SQLite passes a valid output pointer.
        unsafe { *p_time_out = julian_day_ms() };
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn vfs_get_last_error(
    _p_vfs: *mut ffi::sqlite3_vfs,
    _n_buf: c_int,
    _z_buf: *mut c_char,
) -> c_int {
    0
}

struct StaticVfsCell(std::cell::UnsafeCell<ffi::sqlite3_vfs>);
// SAFETY: `LTX_VFS` is mutated only once inside `VFS_INIT_ONCE` before SQLite accesses it.
unsafe impl Sync for StaticVfsCell {}

static LTX_VFS: StaticVfsCell = StaticVfsCell(std::cell::UnsafeCell::new(ffi::sqlite3_vfs {
    iVersion: 3,
    szOsFile: 0,
    mxPathname: 512,
    pNext: ptr::null_mut(),
    zName: LTX_VFS_NAME.as_ptr(),
    pAppData: ptr::null_mut(),
    xOpen: Some(vfs_open),
    xDelete: Some(vfs_delete),
    xAccess: Some(vfs_access),
    xFullPathname: Some(vfs_full_pathname),
    xDlOpen: None,
    xDlError: None,
    xDlSym: None,
    xDlClose: None,
    xRandomness: Some(vfs_randomness),
    xSleep: Some(vfs_sleep),
    xCurrentTime: Some(vfs_current_time),
    xGetLastError: Some(vfs_get_last_error),
    xCurrentTimeInt64: Some(vfs_current_time_int64),
    xSetSystemCall: None,
    xGetSystemCall: None,
    xNextSystemCall: None,
}));

static VFS_REGISTERED: OnceLock<Result<(), c_int>> = OnceLock::new();

/// Registers the `"ltx"` VFS with SQLite (idempotent across repeated calls).
pub fn register_ltx_vfs(make_default: bool) -> Result<(), c_int> {
    #[cfg(target_arch = "wasm32")]
    {
        // SAFETY: SQLite permits recursive initialization from its OS initialization hook.
        let rc = unsafe { ffi::sqlite3_initialize() };
        if rc != ffi::SQLITE_OK {
            return Err(rc);
        }
    }

    *VFS_REGISTERED.get_or_init(|| {
        let vfs_ptr = LTX_VFS.0.get();
        // SAFETY: Runs at most once inside `OnceLock::get_or_init`.
        unsafe {
            (*vfs_ptr).szOsFile = std::mem::size_of::<LtxCFile>() as c_int;
            let rc = sqlite_api::vfs_register(vfs_ptr, c_int::from(make_default));
            if rc == ffi::SQLITE_OK {
                Ok(())
            } else {
                Err(rc)
            }
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::LtxDatabase;
    use crate::engine::SqlValue;
    use crate::store::MemObjectStore;

    #[test]
    fn async_request_sees_its_earlier_transactions() {
        let mem = MemObjectStore::default();
        let store = SyncAsAsyncStore(&mem);
        for (db, sql) in [
            (
                "implicit.db",
                "PRAGMA user_version; CREATE TABLE t (x); INSERT INTO t VALUES (1);",
            ),
            (
                "explicit.db",
                "BEGIN; CREATE TABLE t (x); COMMIT; BEGIN; INSERT INTO t VALUES (1); COMMIT;",
            ),
            (
                "rollback.db",
                "BEGIN; CREATE TABLE t (x); INSERT INTO t VALUES (1); COMMIT; \
                 PRAGMA cache_size = 5; BEGIN; \
                 WITH RECURSIVE n(i) AS (SELECT 1 UNION ALL SELECT i + 1 FROM n WHERE i < 100) \
                 INSERT INTO t SELECT zeroblob(3000) FROM n; ROLLBACK;",
            ),
        ] {
            let cfg = NodeConfig {
                db_id: db.to_string(),
                ..NodeConfig::default()
            };
            let mut engine = LtxDatabase::new_sans_io(db, cfg, 1_000);
            poll_immediate(engine.execute_async(&store, None, None, sql, 1_000))
                .unwrap_or_else(|e| panic!("{db}: {e}"));
            let rows = poll_immediate(engine.execute_async(
                &store,
                None,
                None,
                "SELECT x FROM t ORDER BY x;",
                2_000,
            ))
            .unwrap_or_else(|e| panic!("{db}: {e}"))
            .rows;
            assert_eq!(rows, vec![vec![SqlValue::Integer(1)]], "{db}");
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn current_time_follows_the_system_clock() {
        let before = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_millis() as i64;
        let mut julian_ms: ffi::sqlite3_int64 = 0;
        let mut julian_days = 0.0;
        // SAFETY: Both outputs are valid, and neither function reads the VFS.
        unsafe {
            vfs_current_time_int64(ptr::null_mut(), &mut julian_ms);
            vfs_current_time(ptr::null_mut(), &mut julian_days);
        }
        let unix_ms = julian_ms - 210_866_760_000_000;
        assert!(
            (before..before + 60_000).contains(&unix_ms),
            "{unix_ms} is not near {before}"
        );
        assert!(((julian_days * 86_400_000.0) as i64 - julian_ms).abs() < 60_000);
    }
}
