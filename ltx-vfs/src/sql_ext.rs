//! SQLite scalar functions (`ltx_create_branch`, `ltx_delete_branch`,
//! `ltx_deploy_branch`, `ltx_fast_forward`, `ltx_revert_deploy`, `ltx_deploy_cleanup`), the eponymous
//! `ltx_deploy_diff(source, target)` virtual table, and the C-ABI loadable
//! extension entrypoint (`sqlite3_ltxvfs_init`).

use crate::engine::BranchMode;
use crate::engine::EngineError;
use crate::engine::LtxDatabase;
use crate::engine::DEFAULT_SHADOW_BACKFILL_CHUNK;
use crate::schema_diff::DeployDiffRow;
#[cfg(not(target_arch = "wasm32"))]
use crate::sequencer::NodeConfig;
use crate::store::poll_immediate;
use crate::store::SyncAsAsyncStore;
use crate::store::SyncObjectStore;
use crate::vfs::lookup_context_by_id;
use crate::vfs::main_db_ctx_id;
#[cfg(not(target_arch = "wasm32"))]
use crate::vfs::register_ltx_vfs;
use libsqlite3_sys as ffi;
use std::ffi::c_char;
use std::ffi::c_int;
use std::ffi::c_void;
use std::ffi::CStr;
use std::ffi::CString;
use std::ptr;
use std::sync::Arc;

#[derive(Clone, Copy)]
struct FnUserData {
    ctx_id: u64,
}

unsafe fn arg_text(argv: *mut *mut ffi::sqlite3_value, idx: usize) -> Option<String> {
    // SAFETY: Caller passes valid `idx < argc`.
    unsafe {
        let v = *argv.add(idx);
        if ffi::sqlite3_value_type(v) == ffi::SQLITE_NULL {
            return None;
        }
        let ptr = ffi::sqlite3_value_text(v);
        let len = ffi::sqlite3_value_bytes(v) as usize;
        if ptr.is_null() {
            Some(String::new())
        } else {
            let slice = std::slice::from_raw_parts(ptr, len);
            Some(String::from_utf8_lossy(slice).into_owned())
        }
    }
}

unsafe fn set_result_error(ctx: *mut ffi::sqlite3_context, msg: &str) {
    let clean = msg.replace('\0', " ");
    if let Ok(cstr) = CString::new(clean) {
        // SAFETY: `ctx` is a valid SQLite function context.
        unsafe {
            ffi::sqlite3_result_error(ctx, cstr.as_ptr(), -1);
        }
    }
}

unsafe fn set_result_text(ctx: *mut ffi::sqlite3_context, val: &str) {
    // SAFETY: `SQLITE_TRANSIENT` tells SQLite to copy the UTF-8 byte slice immediately.
    unsafe {
        ffi::sqlite3_result_text(
            ctx,
            val.as_ptr() as *const c_char,
            val.len() as c_int,
            ffi::SQLITE_TRANSIENT(),
        );
    }
}

fn open_helper_db(ctx_id: u64) -> Result<(LtxDatabase, Arc<dyn SyncObjectStore>, i64), String> {
    let shared = lookup_context_by_id(ctx_id)
        .ok_or_else(|| format!("VFS context {ctx_id} is no longer registered"))?;
    let (cfg, sync_store, now_ms) = {
        let g = shared.lock().expect("SharedVfsContext mutex");
        let Some(st) = g.sync_store.clone() else {
            return Err(
                "SQL control functions inside async Wasm guests use LtxDatabase async methods"
                    .to_string(),
            );
        };
        let cfg = g.node.cfg.clone();
        (cfg, st, g.now_ms)
    };
    let helper = LtxDatabase::open_sync(
        format!("__helper_{ctx_id}.db"),
        cfg,
        Arc::clone(&sync_store),
        "main",
        now_ms,
    )
    .map_err(|e| e.to_string())?;
    Ok((helper, sync_store, now_ms))
}

fn sync_parent_ctx_branches(ctx_id: u64, branches: &[&str]) {
    let Some(shared) = lookup_context_by_id(ctx_id) else {
        return;
    };
    let mut g = shared.lock().expect("SharedVfsContext mutex");
    let Some(sync_store) = g.sync_store.clone() else {
        return;
    };
    let now_ms = g.now_ms;
    let adapter = SyncAsAsyncStore(&*sync_store);
    for &b in branches {
        if let Ok(fresh) = poll_immediate(g.node.resolve_branch(&adapter, b, None, now_ms)) {
            g.branches.insert((b.to_string(), None), fresh);
        } else {
            g.branches.remove(&(b.to_string(), None));
        }
    }
}

/// Returns the function's user data, with the context of the calling
/// connection's main database when the `ltx` VFS opened it, so a connection
/// opened with `bucket=` changes branches in that bucket.
unsafe fn fn_user_data(ctx: *mut ffi::sqlite3_context) -> FnUserData {
    // SAFETY: `ctx` is a live function context whose user data is a
    // `FnUserData`, and its connection is open while the function runs.
    unsafe {
        let ud = *(ffi::sqlite3_user_data(ctx) as *const FnUserData);
        FnUserData {
            ctx_id: main_db_ctx_id(ffi::sqlite3_context_db_handle(ctx)).unwrap_or(ud.ctx_id),
        }
    }
}

unsafe extern "C" fn free_userdata(p: *mut c_void) {
    if !p.is_null() {
        // SAFETY: Allocated with `Box::into_raw(Box::new(FnUserData { .. }))`.
        unsafe {
            drop(Box::from_raw(p as *mut FnUserData));
        }
    }
}

unsafe extern "C" fn sql_create_branch(
    ctx: *mut ffi::sqlite3_context,
    argc: c_int,
    argv: *mut *mut ffi::sqlite3_value,
) {
    if !(2..=3).contains(&argc) {
        // SAFETY: Valid `ctx`.
        unsafe {
            set_result_error(ctx, "ltx_create_branch expects (name, parent [, mode])");
        }
        return;
    }
    // SAFETY: Extracting user data and function arguments.
    let (ud, name, parent, mode_str) = unsafe {
        let ud = fn_user_data(ctx);
        let name = arg_text(argv, 0);
        let parent = arg_text(argv, 1);
        let mode_str = if argc == 3 {
            arg_text(argv, 2).unwrap_or_else(|| "cow".to_string())
        } else {
            "cow".to_string()
        };
        (ud, name, parent, mode_str)
    };
    let (Some(name), Some(parent)) = (name, parent) else {
        // SAFETY: Valid `ctx`.
        unsafe { set_result_error(ctx, "branch name and parent must be non-null") };
        return;
    };
    let mode = match BranchMode::parse(&mode_str) {
        Ok(m) => m,
        Err(msg) => {
            // SAFETY: Valid `ctx`.
            unsafe { set_result_error(ctx, &msg) };
            return;
        }
    };

    let (mut helper, store, now_ms) = match open_helper_db(ud.ctx_id) {
        Ok(t) => t,
        Err(msg) => {
            // SAFETY: Valid `ctx`.
            unsafe { set_result_error(ctx, &msg) };
            return;
        }
    };
    let adapter = SyncAsAsyncStore(&*store);
    match poll_immediate(helper.create_branch_async(&adapter, &name, &parent, mode, None, now_ms)) {
        Ok(bref) => {
            sync_parent_ctx_branches(ud.ctx_id, &[&name, &parent]);
            // SAFETY: Valid `ctx`.
            unsafe { set_result_text(ctx, &bref.head_manifest) };
        }
        Err(e) => {
            // SAFETY: Valid `ctx`.
            unsafe { set_result_error(ctx, &e.to_string()) };
        }
    }
}

unsafe extern "C" fn sql_delete_branch(
    ctx: *mut ffi::sqlite3_context,
    argc: c_int,
    argv: *mut *mut ffi::sqlite3_value,
) {
    if argc != 1 {
        // SAFETY: Valid `ctx`.
        unsafe { set_result_error(ctx, "ltx_delete_branch expects (name)") };
        return;
    }
    // SAFETY: Extracting user data and arg 0.
    let (ud, Some(name)) = (unsafe {
        let ud = fn_user_data(ctx);
        (ud, arg_text(argv, 0))
    }) else {
        // SAFETY: Valid `ctx`.
        unsafe { set_result_error(ctx, "branch name must be non-null") };
        return;
    };

    let (mut helper, store, now_ms) = match open_helper_db(ud.ctx_id) {
        Ok(t) => t,
        Err(msg) => {
            // SAFETY: Valid `ctx`.
            unsafe { set_result_error(ctx, &msg) };
            return;
        }
    };
    let adapter = SyncAsAsyncStore(&*store);
    match poll_immediate(helper.delete_branch_async(&adapter, &name, now_ms)) {
        Ok(()) => {
            sync_parent_ctx_branches(ud.ctx_id, &[&name]);
            // SAFETY: Valid `ctx`.
            unsafe { ffi::sqlite3_result_int(ctx, 1) };
        }
        Err(e) => {
            // SAFETY: Valid `ctx`.
            unsafe { set_result_error(ctx, &e.to_string()) };
        }
    }
}

unsafe extern "C" fn sql_deploy_branch(
    ctx: *mut ffi::sqlite3_context,
    argc: c_int,
    argv: *mut *mut ffi::sqlite3_value,
) {
    if argc != 2 {
        // SAFETY: Valid `ctx`.
        unsafe { set_result_error(ctx, "ltx_deploy_branch expects (source, target)") };
        return;
    }
    // SAFETY: Extracting user data and args 0..=1.
    let (ud, Some(source), Some(target)) = (unsafe {
        let ud = fn_user_data(ctx);
        (ud, arg_text(argv, 0), arg_text(argv, 1))
    }) else {
        // SAFETY: Valid `ctx`.
        unsafe { set_result_error(ctx, "source and target branch names must be non-null") };
        return;
    };

    let (mut helper, store, now_ms) = match open_helper_db(ud.ctx_id) {
        Ok(t) => t,
        Err(msg) => {
            // SAFETY: Valid `ctx`.
            unsafe { set_result_error(ctx, &msg) };
            return;
        }
    };
    let adapter = SyncAsAsyncStore(&*store);
    match poll_immediate(helper.deploy_branch_async(
        &adapter,
        &source,
        &target,
        DEFAULT_SHADOW_BACKFILL_CHUNK,
        now_ms,
    )) {
        Ok(outcome) => {
            sync_parent_ctx_branches(ud.ctx_id, &[&source, &target]);
            let json = serde_json::to_string(&outcome).unwrap_or_default();
            // SAFETY: Valid `ctx`.
            unsafe { set_result_text(ctx, &json) };
        }
        Err(e) => {
            // SAFETY: Valid `ctx`.
            unsafe { set_result_error(ctx, &e.to_string()) };
        }
    }
}

unsafe extern "C" fn sql_fast_forward(
    ctx: *mut ffi::sqlite3_context,
    argc: c_int,
    argv: *mut *mut ffi::sqlite3_value,
) {
    if argc != 2 {
        // SAFETY: Valid `ctx`.
        unsafe { set_result_error(ctx, "ltx_fast_forward expects (source, target)") };
        return;
    }
    // SAFETY: Extracting user data and args.
    let (ud, Some(source), Some(target)) = (unsafe {
        let ud = fn_user_data(ctx);
        (ud, arg_text(argv, 0), arg_text(argv, 1))
    }) else {
        // SAFETY: Valid `ctx`.
        unsafe { set_result_error(ctx, "source and target branch names must be non-null") };
        return;
    };

    let (mut helper, store, now_ms) = match open_helper_db(ud.ctx_id) {
        Ok(t) => t,
        Err(msg) => {
            // SAFETY: Valid `ctx`.
            unsafe { set_result_error(ctx, &msg) };
            return;
        }
    };
    let adapter = SyncAsAsyncStore(&*store);
    match poll_immediate(helper.fast_forward_async(&adapter, &source, &target, now_ms)) {
        Ok(tip) => {
            sync_parent_ctx_branches(ud.ctx_id, &[&source, &target]);
            // SAFETY: Valid `ctx`.
            unsafe { ffi::sqlite3_result_int64(ctx, tip as i64) };
        }
        Err(e) => {
            // SAFETY: Valid `ctx`.
            unsafe { set_result_error(ctx, &e.to_string()) };
        }
    }
}

unsafe extern "C" fn sql_revert_deploy(
    ctx: *mut ffi::sqlite3_context,
    argc: c_int,
    argv: *mut *mut ffi::sqlite3_value,
) {
    if argc != 1 {
        // SAFETY: Valid `ctx`.
        unsafe { set_result_error(ctx, "ltx_revert_deploy expects (target)") };
        return;
    }
    // SAFETY: Extracting user data and arg 0.
    let (ud, Some(target)) = (unsafe {
        let ud = fn_user_data(ctx);
        (ud, arg_text(argv, 0))
    }) else {
        // SAFETY: Valid `ctx`.
        unsafe { set_result_error(ctx, "target branch name must be non-null") };
        return;
    };

    let (mut helper, store, now_ms) = match open_helper_db(ud.ctx_id) {
        Ok(t) => t,
        Err(msg) => {
            // SAFETY: Valid `ctx`.
            unsafe { set_result_error(ctx, &msg) };
            return;
        }
    };
    let adapter = SyncAsAsyncStore(&*store);
    match poll_immediate(helper.revert_deploy_async(&adapter, &target, now_ms)) {
        Ok(tip) => {
            sync_parent_ctx_branches(ud.ctx_id, &[&target]);
            // SAFETY: Valid `ctx`.
            unsafe { ffi::sqlite3_result_int64(ctx, tip as i64) };
        }
        Err(e) => {
            // SAFETY: Valid `ctx`.
            unsafe { set_result_error(ctx, &e.to_string()) };
        }
    }
}

unsafe extern "C" fn sql_deploy_cleanup(
    ctx: *mut ffi::sqlite3_context,
    argc: c_int,
    argv: *mut *mut ffi::sqlite3_value,
) {
    if argc != 1 {
        // SAFETY: Valid `ctx`.
        unsafe { set_result_error(ctx, "ltx_deploy_cleanup expects (target)") };
        return;
    }
    // SAFETY: Extracting user data and arg 0.
    let (ud, Some(target)) = (unsafe {
        let ud = fn_user_data(ctx);
        (ud, arg_text(argv, 0))
    }) else {
        // SAFETY: Valid `ctx`.
        unsafe { set_result_error(ctx, "target branch name must be non-null") };
        return;
    };

    let (mut helper, store, now_ms) = match open_helper_db(ud.ctx_id) {
        Ok(t) => t,
        Err(msg) => {
            // SAFETY: Valid `ctx`.
            unsafe { set_result_error(ctx, &msg) };
            return;
        }
    };
    let adapter = SyncAsAsyncStore(&*store);
    match poll_immediate(helper.remove_deploy_leftovers_async(&adapter, &target, now_ms)) {
        Ok(removed) => {
            sync_parent_ctx_branches(ud.ctx_id, &[&target]);
            // SAFETY: Valid `ctx`.
            unsafe { ffi::sqlite3_result_int64(ctx, removed.len() as i64) };
        }
        Err(e) => {
            // SAFETY: Valid `ctx`.
            unsafe { set_result_error(ctx, &e.to_string()) };
        }
    }
}

// ---------------------------------------------------------------------------
// Eponymous Table-Valued Virtual Table: `ltx_deploy_diff(source, target)`
// ---------------------------------------------------------------------------

#[repr(C)]
struct DeployDiffVtab {
    base: ffi::sqlite3_vtab,
    ctx_id: u64,
}

#[repr(C)]
struct DeployDiffCursor {
    base: ffi::sqlite3_vtab_cursor,
    rows: Vec<DeployDiffRow>,
    idx: usize,
}

const VTAB_DDL: &CStr = c"CREATE TABLE x(seq INTEGER, change_type TEXT, object_type TEXT, object_name TEXT, ddl_sql TEXT, requires_table_copy INTEGER, conflict_reason TEXT, source TEXT HIDDEN, target TEXT HIDDEN)";

unsafe extern "C" fn vtab_connect(
    db: *mut ffi::sqlite3,
    p_aux: *mut c_void,
    _argc: c_int,
    _argv: *const *const c_char,
    pp_vtab: *mut *mut ffi::sqlite3_vtab,
    _pz_err: *mut *mut c_char,
) -> c_int {
    // SAFETY: Declaring eponymous virtual table schema to SQLite.
    let rc = unsafe { ffi::sqlite3_declare_vtab(db, VTAB_DDL.as_ptr()) };
    if rc != ffi::SQLITE_OK {
        return rc;
    }
    let aux_ctx_id = if p_aux.is_null() {
        0
    } else {
        // SAFETY: `p_aux` points to `FnUserData`.
        unsafe { (*(p_aux as *const FnUserData)).ctx_id }
    };
    // SAFETY: `db` is the open connection that is connecting the table.
    let ctx_id = unsafe { main_db_ctx_id(db) }.unwrap_or(aux_ctx_id);
    let vtab = Box::new(DeployDiffVtab {
        base: ffi::sqlite3_vtab {
            pModule: ptr::null(),
            nRef: 0,
            zErrMsg: ptr::null_mut(),
        },
        ctx_id,
    });
    // SAFETY: Returning heap-allocated `DeployDiffVtab` starting with `sqlite3_vtab`.
    unsafe {
        *pp_vtab = Box::into_raw(vtab) as *mut ffi::sqlite3_vtab;
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn vtab_disconnect(p_vtab: *mut ffi::sqlite3_vtab) -> c_int {
    if !p_vtab.is_null() {
        // SAFETY: Allocated in `vtab_connect` via `Box::into_raw`.
        unsafe {
            drop(Box::from_raw(p_vtab as *mut DeployDiffVtab));
        }
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn vtab_best_index(
    _p_vtab: *mut ffi::sqlite3_vtab,
    p_info: *mut ffi::sqlite3_index_info,
) -> c_int {
    // Columns 7 (`source`) and 8 (`target`) are the HIDDEN table-valued function parameters.
    // SAFETY: Inspecting and populating `sqlite3_index_info` constraint arrays.
    unsafe {
        let info = &mut *p_info;
        let mut src_idx: Option<usize> = None;
        let mut tgt_idx: Option<usize> = None;
        for i in 0..(info.nConstraint as usize) {
            let c = &*info.aConstraint.add(i);
            if c.usable != 0 && c.op == ffi::SQLITE_INDEX_CONSTRAINT_EQ as u8 {
                if c.iColumn == 7 {
                    src_idx = Some(i);
                } else if c.iColumn == 8 {
                    tgt_idx = Some(i);
                }
            }
        }
        if let (Some(si), Some(ti)) = (src_idx, tgt_idx) {
            (*info.aConstraintUsage.add(si)).argvIndex = 1;
            (*info.aConstraintUsage.add(si)).omit = 1;
            (*info.aConstraintUsage.add(ti)).argvIndex = 2;
            (*info.aConstraintUsage.add(ti)).omit = 1;
            info.idxNum = 1;
            info.estimatedCost = 10.0;
            info.estimatedRows = 10;
        } else {
            return ffi::SQLITE_CONSTRAINT;
        }
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn vtab_open(
    p_vtab: *mut ffi::sqlite3_vtab,
    pp_cursor: *mut *mut ffi::sqlite3_vtab_cursor,
) -> c_int {
    let cursor = Box::new(DeployDiffCursor {
        base: ffi::sqlite3_vtab_cursor { pVtab: p_vtab },
        rows: Vec::new(),
        idx: 0,
    });
    // SAFETY: Returning heap-allocated cursor starting with `sqlite3_vtab_cursor`.
    unsafe {
        *pp_cursor = Box::into_raw(cursor) as *mut ffi::sqlite3_vtab_cursor;
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn vtab_close(p_cursor: *mut ffi::sqlite3_vtab_cursor) -> c_int {
    if !p_cursor.is_null() {
        // SAFETY: Allocated in `vtab_open` via `Box::into_raw`.
        unsafe {
            drop(Box::from_raw(p_cursor as *mut DeployDiffCursor));
        }
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn vtab_filter(
    p_cursor: *mut ffi::sqlite3_vtab_cursor,
    idx_num: c_int,
    _idx_str: *const c_char,
    argc: c_int,
    argv: *mut *mut ffi::sqlite3_value,
) -> c_int {
    if idx_num != 1 || argc < 2 {
        return ffi::SQLITE_ERROR;
    }
    // SAFETY: Valid cursor and `argv[0..2]` supplied by SQLite.
    let (cur, source, target, ctx_id) = unsafe {
        let cur = &mut *(p_cursor as *mut DeployDiffCursor);
        let vtab = &*(cur.base.pVtab as *const DeployDiffVtab);
        (cur, arg_text(argv, 0), arg_text(argv, 1), vtab.ctx_id)
    };
    let (Some(source), Some(target)) = (source, target) else {
        return ffi::SQLITE_ERROR;
    };

    let Ok((mut helper, store, now_ms)) = open_helper_db(ctx_id) else {
        return ffi::SQLITE_ERROR;
    };
    let adapter = SyncAsAsyncStore(&*store);
    match poll_immediate(helper.deploy_diff_async(&adapter, &source, &target, now_ms)) {
        Ok(rows) => {
            cur.rows = rows;
            cur.idx = 0;
            ffi::SQLITE_OK
        }
        Err(e) => {
            if let Ok(cmsg) = CString::new(e.to_string().replace('\0', " ")) {
                // SAFETY: Setting `zErrMsg` with `sqlite3_mprintf` as required by SQLite vtab API.
                unsafe {
                    if !(*cur.base.pVtab).zErrMsg.is_null() {
                        ffi::sqlite3_free((*cur.base.pVtab).zErrMsg as *mut c_void);
                    }
                    (*cur.base.pVtab).zErrMsg = ffi::sqlite3_mprintf(c"%s".as_ptr(), cmsg.as_ptr());
                }
            }
            ffi::SQLITE_ERROR
        }
    }
}

unsafe extern "C" fn vtab_next(p_cursor: *mut ffi::sqlite3_vtab_cursor) -> c_int {
    // SAFETY: Valid cursor.
    unsafe {
        let cur = &mut *(p_cursor as *mut DeployDiffCursor);
        cur.idx += 1;
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn vtab_eof(p_cursor: *mut ffi::sqlite3_vtab_cursor) -> c_int {
    // SAFETY: Valid cursor.
    unsafe {
        let cur = &*(p_cursor as *const DeployDiffCursor);
        c_int::from(cur.idx >= cur.rows.len())
    }
}

unsafe extern "C" fn vtab_column(
    p_cursor: *mut ffi::sqlite3_vtab_cursor,
    ctx: *mut ffi::sqlite3_context,
    col: c_int,
) -> c_int {
    // SAFETY: Valid cursor positioned before EOF.
    unsafe {
        let cur = &*(p_cursor as *const DeployDiffCursor);
        let Some(row) = cur.rows.get(cur.idx) else {
            ffi::sqlite3_result_null(ctx);
            return ffi::SQLITE_OK;
        };
        match col {
            0 => ffi::sqlite3_result_int64(ctx, row.seq as i64),
            1 => set_result_text(ctx, &row.change_type),
            2 => set_result_text(ctx, &row.object_type),
            3 => set_result_text(ctx, &row.object_name),
            4 => set_result_text(ctx, &row.ddl_sql),
            5 => ffi::sqlite3_result_int(ctx, c_int::from(row.requires_table_copy)),
            6 => match &row.conflict_reason {
                Some(r) => set_result_text(ctx, r),
                None => ffi::sqlite3_result_null(ctx),
            },
            _ => ffi::sqlite3_result_null(ctx),
        }
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn vtab_rowid(
    p_cursor: *mut ffi::sqlite3_vtab_cursor,
    p_rowid: *mut ffi::sqlite3_int64,
) -> c_int {
    // SAFETY: Valid cursor and output pointer.
    unsafe {
        let cur = &*(p_cursor as *const DeployDiffCursor);
        *p_rowid = (cur.idx + 1) as i64;
    }
    ffi::SQLITE_OK
}

static DEPLOY_DIFF_MODULE: ffi::sqlite3_module = ffi::sqlite3_module {
    iVersion: 0,
    xCreate: None, // Eponymous-only table-valued function!
    xConnect: Some(vtab_connect),
    xBestIndex: Some(vtab_best_index),
    xDisconnect: Some(vtab_disconnect),
    xDestroy: None,
    xOpen: Some(vtab_open),
    xClose: Some(vtab_close),
    xFilter: Some(vtab_filter),
    xNext: Some(vtab_next),
    xEof: Some(vtab_eof),
    xColumn: Some(vtab_column),
    xRowid: Some(vtab_rowid),
    xUpdate: None,
    xBegin: None,
    xSync: None,
    xCommit: None,
    xRollback: None,
    xFindFunction: None,
    xRename: None,
    xSavepoint: None,
    xRelease: None,
    xRollbackTo: None,
    xShadowName: None,
    xIntegrity: None,
};

/// Registers all `ltx_*` branching and promotion SQL functions on `db`.
///
/// # Safety
///
/// `db` must be a valid, open `sqlite3*` database connection handle.
pub unsafe fn register_ltx_sql_functions(
    db: *mut ffi::sqlite3,
    ctx_id: Option<u64>,
) -> Result<(), EngineError> {
    let cid = ctx_id.unwrap_or(0);
    let funcs: &[(
        &CStr,
        c_int,
        unsafe extern "C" fn(*mut ffi::sqlite3_context, c_int, *mut *mut ffi::sqlite3_value),
    )] = &[
        (c"ltx_create_branch", -1, sql_create_branch),
        (c"ltx_delete_branch", 1, sql_delete_branch),
        (c"ltx_deploy_branch", 2, sql_deploy_branch),
        (c"ltx_fast_forward", 2, sql_fast_forward),
        (c"ltx_revert_deploy", 1, sql_revert_deploy),
        (c"ltx_deploy_cleanup", 1, sql_deploy_cleanup),
    ];

    for &(name, n_arg, func) in funcs {
        let ud = Box::into_raw(Box::new(FnUserData { ctx_id: cid })) as *mut c_void;
        // Direct-only keeps a view or trigger in a database's schema from
        // changing branches when someone reads it.
        // SAFETY: Registering UTF-8 SQL scalar function with destructor `free_userdata`.
        let rc = unsafe {
            ffi::sqlite3_create_function_v2(
                db,
                name.as_ptr(),
                n_arg,
                ffi::SQLITE_UTF8 | ffi::SQLITE_DIRECTONLY,
                ud,
                Some(func),
                None,
                None,
                Some(free_userdata),
            )
        };
        if rc != ffi::SQLITE_OK {
            return Err(EngineError::Sqlite {
                code: rc,
                message: format!("failed to register SQL function {:?}", name),
            });
        }
    }

    let vtab_ud = Box::into_raw(Box::new(FnUserData { ctx_id: cid })) as *mut c_void;
    // SAFETY: Registering eponymous `ltx_deploy_diff` virtual table module.
    let rc = unsafe {
        ffi::sqlite3_create_module_v2(
            db,
            c"ltx_deploy_diff".as_ptr(),
            &DEPLOY_DIFF_MODULE,
            vtab_ud,
            Some(free_userdata),
        )
    };
    if rc != ffi::SQLITE_OK {
        return Err(EngineError::Sqlite {
            code: rc,
            message: "failed to register ltx_deploy_diff virtual table".to_string(),
        });
    }
    Ok(())
}

/// Standard C-ABI SQLite loadable extension entrypoint (`SELECT load_extension('libltx_vfs')`).
///
/// Registers the `"ltx"` VFS globally and installs all `ltx_*` branching and
/// schema-promotion SQL functions on `db`.
///
/// # Safety
///
/// `db` must be either null or a valid open `sqlite3*` connection provided by SQLite's
/// extension loader.
#[cfg(not(target_arch = "wasm32"))]
#[no_mangle]
pub unsafe extern "C" fn sqlite3_ltxvfs_init(
    db: *mut ffi::sqlite3,
    _pz_err_msg: *mut *mut c_char,
    _p_api: *const c_void,
) -> c_int {
    if let Err(rc) = register_ltx_vfs(false) {
        return rc;
    }
    if !db.is_null() {
        let store: Arc<dyn SyncObjectStore> = {
            #[cfg(feature = "cloud")]
            {
                if let Ok(uri) = std::env::var("LTX_BUCKET") {
                    if !uri.trim().is_empty() {
                        match crate::cloud_store::open_store_from_uri(&uri) {
                            Ok(s) => s,
                            Err(_) => return ffi::SQLITE_CANTOPEN,
                        }
                    } else {
                        Arc::new(crate::store::MemObjectStore::new())
                    }
                } else {
                    Arc::new(crate::store::MemObjectStore::new())
                }
            }
            #[cfg(not(feature = "cloud"))]
            {
                Arc::new(crate::store::MemObjectStore::new())
            }
        };
        let node = crate::sequencer::NodeEngine::new(NodeConfig::default());
        let (ctx_id, _) = crate::vfs::register_context(
            "extension-default.db".to_string(),
            node,
            Some(store),
            1_000,
        );
        // SAFETY: `db` is non-null and supplied by SQLite's extension loader.
        if let Err(EngineError::Sqlite { code, .. }) =
            unsafe { register_ltx_sql_functions(db, Some(ctx_id)) }
        {
            return code;
        }
    }
    ffi::SQLITE_OK
}

#[cfg(all(test, feature = "cloud"))]
mod tests {
    use super::*;
    use crate::engine::SqlValue;
    use crate::store::FsObjectStore;

    fn open(uri: &str) -> *mut ffi::sqlite3 {
        let uri = CString::new(uri).unwrap();
        let mut db = ptr::null_mut();
        // SAFETY: `uri` and `db` outlive the call.
        let rc = unsafe {
            ffi::sqlite3_open_v2(
                uri.as_ptr(),
                &mut db,
                ffi::SQLITE_OPEN_READWRITE | ffi::SQLITE_OPEN_CREATE | ffi::SQLITE_OPEN_URI,
                ptr::null(),
            )
        };
        assert_eq!(rc, ffi::SQLITE_OK, "open {uri:?}");
        // SAFETY: `db` is open, which is all the extension entry point needs.
        let rc = unsafe { sqlite3_ltxvfs_init(db, ptr::null_mut(), ptr::null()) };
        assert_eq!(rc, ffi::SQLITE_OK);
        db
    }

    fn query(db: *mut ffi::sqlite3, sql: &str) -> Result<Option<String>, String> {
        let sql = CString::new(sql).unwrap();
        let mut stmt = ptr::null_mut();
        // SAFETY: `db` is open; `stmt` is finalized before returning.
        unsafe {
            let mut rc = ffi::sqlite3_prepare_v2(db, sql.as_ptr(), -1, &mut stmt, ptr::null_mut());
            let mut first = None;
            if rc == ffi::SQLITE_OK {
                rc = ffi::sqlite3_step(stmt);
                if rc == ffi::SQLITE_ROW {
                    let text = ffi::sqlite3_column_text(stmt, 0);
                    if !text.is_null() {
                        first = Some(CStr::from_ptr(text.cast()).to_string_lossy().into_owned());
                    }
                    rc = ffi::SQLITE_DONE;
                }
            }
            let err = CStr::from_ptr(ffi::sqlite3_errmsg(db))
                .to_string_lossy()
                .into_owned();
            ffi::sqlite3_finalize(stmt);
            if rc == ffi::SQLITE_DONE {
                Ok(first)
            } else {
                Err(err)
            }
        }
    }

    #[test]
    fn bucket_uri_parameter_opens_that_store_per_connection() {
        let dir = tempfile::tempdir().unwrap();
        let bucket = format!("file://{}", dir.path().display());

        let db = open(&format!("file:app.db?vfs=ltx&bucket={bucket}&branch=main"));
        query(db, "CREATE TABLE t(id INTEGER PRIMARY KEY, v TEXT)").unwrap();
        query(db, "INSERT INTO t(v) VALUES ('a'), ('b'), ('c')").unwrap();
        assert!(query(db, "SELECT ltx_create_branch('feature', 'main')")
            .unwrap()
            .is_some());

        // The same file in another bucket is another database.
        let other = open("file:app.db?vfs=ltx&bucket=memory://&branch=main");
        let err = query(other, "SELECT count(*) FROM t").unwrap_err();
        assert!(err.contains("no such table"), "{err}");
        // SAFETY: Both connections are open and have no statements left.
        unsafe {
            ffi::sqlite3_close(other);
            ffi::sqlite3_close(db);
        }

        let store: Arc<dyn SyncObjectStore> = Arc::new(FsObjectStore::new(dir.path()).unwrap());
        for branch in ["main", "feature"] {
            let cfg = NodeConfig {
                node_id: "verifier".to_string(),
                db_id: "app".to_string(),
                ..NodeConfig::default()
            };
            let mut check = LtxDatabase::open_sync(
                format!("bucket-check-{branch}.db"),
                cfg,
                Arc::clone(&store),
                branch,
                2_000,
            )
            .unwrap();
            let res = check
                .execute_sync("SELECT group_concat(v) FROM t", 2_000)
                .unwrap();
            assert_eq!(
                res.rows,
                vec![vec![SqlValue::Text("a,b,c".to_string())]],
                "{branch}"
            );
        }
    }

    #[test]
    fn unopenable_bucket_fails_the_open() {
        let uri = CString::new("file:bad.db?vfs=ltx&bucket=gs://").unwrap();
        register_ltx_vfs(false).unwrap();
        let mut db = ptr::null_mut();
        // SAFETY: `uri` and `db` outlive the calls, and `db` is closed.
        let rc = unsafe {
            let rc = ffi::sqlite3_open_v2(
                uri.as_ptr(),
                &mut db,
                ffi::SQLITE_OPEN_READWRITE | ffi::SQLITE_OPEN_CREATE | ffi::SQLITE_OPEN_URI,
                ptr::null(),
            );
            ffi::sqlite3_close(db);
            rc
        };
        assert_eq!(rc, ffi::SQLITE_CANTOPEN);
    }
}
