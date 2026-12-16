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
use crate::sqlite_api;
use crate::store::poll_immediate;
use crate::store::SyncAsAsyncStore;
use crate::store::SyncObjectStore;
use crate::vfs::lookup_context_by_id;
use crate::vfs::main_db_ctx_id;
#[cfg(not(target_arch = "wasm32"))]
use crate::vfs::register_ltx_vfs;
#[cfg(not(target_arch = "wasm32"))]
use crate::vfs::system_now_ms;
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
        if sqlite_api::value_type(v) == ffi::SQLITE_NULL {
            return None;
        }
        let ptr = sqlite_api::value_text(v);
        let len = sqlite_api::value_bytes(v) as usize;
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
            sqlite_api::result_error(ctx, cstr.as_ptr(), -1);
        }
    }
}

unsafe fn set_result_text(ctx: *mut ffi::sqlite3_context, val: &str) {
    // SAFETY: `SQLITE_TRANSIENT` tells SQLite to copy the UTF-8 byte slice immediately.
    unsafe {
        sqlite_api::result_text(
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
        let mut g = shared.lock().expect("SharedVfsContext mutex");
        g.refresh_clock();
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
        let ud = *(sqlite_api::user_data(ctx) as *const FnUserData);
        FnUserData {
            ctx_id: main_db_ctx_id(sqlite_api::context_db_handle(ctx)).unwrap_or(ud.ctx_id),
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

/// The value that a control function returns.
enum Output {
    Text(String),
    Int(i64),
}

/// Runs a control function on a helper database over the calling
/// connection's store, then reloads the branches that its first two
/// arguments name in the calling connection's context.
///
/// # Safety
///
/// SQLite must have passed `ctx` and the `argc` values in `argv`.
unsafe fn control_fn(
    ctx: *mut ffi::sqlite3_context,
    argc: c_int,
    argv: *mut *mut ffi::sqlite3_value,
    run: impl FnOnce(
        &mut LtxDatabase,
        &SyncAsAsyncStore<'_, dyn SyncObjectStore>,
        &[String],
        i64,
    ) -> Result<Output, EngineError>,
) {
    // SAFETY: The caller passes a live context and `argc` arguments.
    let ctx_id = unsafe { fn_user_data(ctx) }.ctx_id;
    let mut args = Vec::new();
    for i in 0..argc as usize {
        // SAFETY: `i < argc`.
        match unsafe { arg_text(argv, i) } {
            Some(arg) => args.push(arg),
            // The arguments after the branch names take their default when NULL.
            None if i >= 2 => break,
            None => {
                // SAFETY: Valid `ctx`.
                unsafe { set_result_error(ctx, "branch names must not be NULL") };
                return;
            }
        }
    }
    let result = open_helper_db(ctx_id).and_then(|(mut helper, store, now_ms)| {
        let out = run(&mut helper, &SyncAsAsyncStore(&*store), &args, now_ms)
            .map_err(|e| e.to_string())?;
        let branches: Vec<&str> = args.iter().take(2).map(String::as_str).collect();
        sync_parent_ctx_branches(ctx_id, &branches);
        Ok(out)
    });
    // SAFETY: Valid `ctx`.
    unsafe {
        match result {
            Ok(Output::Text(text)) => set_result_text(ctx, &text),
            Ok(Output::Int(n)) => sqlite_api::result_int64(ctx, n),
            Err(msg) => set_result_error(ctx, &msg),
        }
    }
}

/// `ltx_create_branch(name, parent [, mode])`.
unsafe extern "C" fn sql_create_branch(
    ctx: *mut ffi::sqlite3_context,
    argc: c_int,
    argv: *mut *mut ffi::sqlite3_value,
) {
    // SAFETY: SQLite passes the function's context and arguments.
    unsafe {
        control_fn(ctx, argc, argv, |db, store, args, now_ms| {
            let mode = BranchMode::parse(args.get(2).map_or("cow", String::as_str))
                .map_err(EngineError::InvalidArgument)?;
            let bref = poll_immediate(
                db.create_branch_async(store, &args[0], &args[1], mode, None, now_ms),
            )?;
            Ok(Output::Text(bref.head_manifest))
        })
    }
}

/// `ltx_delete_branch(name)`.
unsafe extern "C" fn sql_delete_branch(
    ctx: *mut ffi::sqlite3_context,
    argc: c_int,
    argv: *mut *mut ffi::sqlite3_value,
) {
    // SAFETY: SQLite passes the function's context and arguments.
    unsafe {
        control_fn(ctx, argc, argv, |db, store, args, now_ms| {
            poll_immediate(db.delete_branch_async(store, &args[0], now_ms))?;
            Ok(Output::Int(1))
        })
    }
}

/// `ltx_deploy_branch(source, target)`.
unsafe extern "C" fn sql_deploy_branch(
    ctx: *mut ffi::sqlite3_context,
    argc: c_int,
    argv: *mut *mut ffi::sqlite3_value,
) {
    // SAFETY: SQLite passes the function's context and arguments.
    unsafe {
        control_fn(ctx, argc, argv, |db, store, args, now_ms| {
            let outcome = poll_immediate(db.deploy_branch_async(
                store,
                &args[0],
                &args[1],
                DEFAULT_SHADOW_BACKFILL_CHUNK,
                now_ms,
            ))?;
            Ok(Output::Text(
                serde_json::to_string(&outcome).unwrap_or_default(),
            ))
        })
    }
}

/// `ltx_fast_forward(source, target)`.
unsafe extern "C" fn sql_fast_forward(
    ctx: *mut ffi::sqlite3_context,
    argc: c_int,
    argv: *mut *mut ffi::sqlite3_value,
) {
    // SAFETY: SQLite passes the function's context and arguments.
    unsafe {
        control_fn(ctx, argc, argv, |db, store, args, now_ms| {
            let tip = poll_immediate(db.fast_forward_async(store, &args[0], &args[1], now_ms))?;
            Ok(Output::Int(tip as i64))
        })
    }
}

/// `ltx_revert_deploy(target)`.
unsafe extern "C" fn sql_revert_deploy(
    ctx: *mut ffi::sqlite3_context,
    argc: c_int,
    argv: *mut *mut ffi::sqlite3_value,
) {
    // SAFETY: SQLite passes the function's context and arguments.
    unsafe {
        control_fn(ctx, argc, argv, |db, store, args, now_ms| {
            let tip = poll_immediate(db.revert_deploy_async(store, &args[0], now_ms))?;
            Ok(Output::Int(tip as i64))
        })
    }
}

/// `ltx_deploy_cleanup(target)`.
unsafe extern "C" fn sql_deploy_cleanup(
    ctx: *mut ffi::sqlite3_context,
    argc: c_int,
    argv: *mut *mut ffi::sqlite3_value,
) {
    // SAFETY: SQLite passes the function's context and arguments.
    unsafe {
        control_fn(ctx, argc, argv, |db, store, args, now_ms| {
            let removed =
                poll_immediate(db.remove_deploy_leftovers_async(store, &args[0], now_ms))?;
            Ok(Output::Int(removed.len() as i64))
        })
    }
}

// `ltx_deploy_diff(source, target)`, a table-valued function.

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
    let rc = unsafe { sqlite_api::declare_vtab(db, VTAB_DDL.as_ptr()) };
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
    _idx_num: c_int,
    _idx_str: *const c_char,
    _argc: c_int,
    argv: *mut *mut ffi::sqlite3_value,
) -> c_int {
    // SAFETY: Valid cursor, and `vtab_best_index` asks for the two arguments.
    let (cur, source, target, ctx_id) = unsafe {
        let cur = &mut *(p_cursor as *mut DeployDiffCursor);
        let vtab = &*(cur.base.pVtab as *const DeployDiffVtab);
        (cur, arg_text(argv, 0), arg_text(argv, 1), vtab.ctx_id)
    };
    let rows = match (source, target) {
        (Some(source), Some(target)) => {
            open_helper_db(ctx_id).and_then(|(mut helper, store, now_ms)| {
                poll_immediate(helper.deploy_diff_async(
                    &SyncAsAsyncStore(&*store),
                    &source,
                    &target,
                    now_ms,
                ))
                .map_err(|e| e.to_string())
            })
        }
        _ => Err("source and target must not be NULL".to_string()),
    };
    match rows {
        Ok(rows) => {
            cur.rows = rows;
            cur.idx = 0;
            ffi::SQLITE_OK
        }
        Err(msg) => {
            if let Ok(cmsg) = CString::new(msg.replace('\0', " ")) {
                // SAFETY: Setting `zErrMsg` with `sqlite3_mprintf` as required by SQLite vtab API.
                unsafe {
                    sqlite_api::free((*cur.base.pVtab).zErrMsg as *mut c_void);
                    (*cur.base.pVtab).zErrMsg = sqlite_api::mprintf_str(cmsg.as_ptr());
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
            sqlite_api::result_null(ctx);
            return ffi::SQLITE_OK;
        };
        match col {
            0 => sqlite_api::result_int64(ctx, row.seq as i64),
            1 => set_result_text(ctx, &row.change_type),
            2 => set_result_text(ctx, &row.object_type),
            3 => set_result_text(ctx, &row.object_name),
            4 => set_result_text(ctx, &row.ddl_sql),
            5 => sqlite_api::result_int(ctx, c_int::from(row.requires_table_copy)),
            6 => match &row.conflict_reason {
                Some(r) => set_result_text(ctx, r),
                None => sqlite_api::result_null(ctx),
            },
            _ => sqlite_api::result_null(ctx),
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
    // No xCreate, so the module is eponymous-only: CREATE VIRTUAL TABLE can't use it.
    xCreate: None,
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
        (c"ltx_create_branch", 2, sql_create_branch),
        (c"ltx_create_branch", 3, sql_create_branch),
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
            sqlite_api::create_function_v2(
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
        sqlite_api::create_module_v2(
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

/// Auto-extension callback installed by [`sqlite3_ltxvfs_init`] so connections
/// opened later through the `"ltx"` VFS (such as after `.open` in `sqlite3`)
/// automatically get the `ltx_*` SQL functions and `ltx_deploy_diff`.
#[cfg(not(target_arch = "wasm32"))]
unsafe extern "C" fn ltx_auto_extension(
    db: *mut ffi::sqlite3,
    _pz_err_msg: *mut *mut c_char,
    _p_api: *const ffi::sqlite3_api_routines,
) -> c_int {
    if db.is_null() {
        return ffi::SQLITE_OK;
    }
    // SAFETY: `db` is an open connection supplied by SQLite's auto-extension hook.
    let Some(ctx_id) = (unsafe { main_db_ctx_id(db) }) else {
        // Leave connections that do not use the `"ltx"` VFS untouched.
        return ffi::SQLITE_OK;
    };
    // SAFETY: `db` is open.
    match unsafe { register_ltx_sql_functions(db, Some(ctx_id)) } {
        Ok(()) => ffi::SQLITE_OK,
        Err(EngineError::Sqlite { code, .. }) => code,
        Err(_) => ffi::SQLITE_ERROR,
    }
}

/// Standard C-ABI SQLite loadable extension entrypoint (`SELECT load_extension('libltx_vfs')`
/// or `.load ./libltx_vfs`).
///
/// Registers the `"ltx"` VFS globally, installs an auto-extension hook so
/// newly opened `"ltx"` connections receive the `ltx_*` SQL functions, and
/// installs those functions on `db`. When called by a host SQLite with a
/// non-null `p_api`, all SQLite C-API calls dispatch through `p_api` and the
/// function returns `SQLITE_OK_LOAD_PERMANENTLY`.
///
/// # Safety
///
/// `db` must be either null or a valid open `sqlite3*` connection provided by SQLite's
/// extension loader. If non-null, `p_api` must point to SQLite's live
/// `sqlite3_api_routines` table and `pz_err_msg` must be writable.
#[cfg(not(target_arch = "wasm32"))]
#[no_mangle]
pub unsafe extern "C" fn sqlite3_ltxvfs_init(
    db: *mut ffi::sqlite3,
    pz_err_msg: *mut *mut c_char,
    p_api: *const c_void,
) -> c_int {
    let loaded_externally = !p_api.is_null();
    if loaded_externally {
        // SAFETY: `p_api` is SQLite's live `sqlite3_api_routines` pointer table.
        unsafe { sqlite_api::install_extension_api(p_api) };
        // SAFETY: `p_api` is installed.
        let version = unsafe { sqlite_api::libversion_number() };
        if version < sqlite_api::MIN_EXTENSION_SQLITE_VERSION {
            if !pz_err_msg.is_null() {
                if let Ok(msg) = CString::new(format!(
                    "ltx-vfs requires SQLite 3.31.0 or later (found version {version})"
                )) {
                    // SAFETY: `pz_err_msg` is writable and `mprintf_str` uses SQLite's allocator.
                    unsafe { *pz_err_msg = sqlite_api::mprintf_str(msg.as_ptr()) };
                }
            }
            return ffi::SQLITE_ERROR;
        }
    }
    if let Err(rc) = register_ltx_vfs(false) {
        return rc;
    }
    if loaded_externally {
        // SAFETY: `ltx_auto_extension` has the C ABI SQLite expects.
        let rc = unsafe { sqlite_api::auto_extension(Some(ltx_auto_extension)) };
        if rc != ffi::SQLITE_OK {
            return rc;
        }
    }
    if !db.is_null() {
        let Ok(store) = extension_store() else {
            return ffi::SQLITE_CANTOPEN;
        };
        let node = crate::sequencer::NodeEngine::new(NodeConfig {
            node_id: format!("ext-pid-{}", std::process::id()),
            ..NodeConfig::default()
        });
        let (ctx_id, ctx) = crate::vfs::register_context(
            "extension-default.db".to_string(),
            node,
            Some(store),
            system_now_ms(),
        );
        ctx.lock().expect("SharedVfsContext mutex").wall_clock = true;
        // SAFETY: `db` is non-null and supplied by SQLite's extension loader.
        if let Err(e) = unsafe { register_ltx_sql_functions(db, Some(ctx_id)) } {
            return match e {
                EngineError::Sqlite { code, .. } => code,
                _ => ffi::SQLITE_ERROR,
            };
        }
    }
    if loaded_externally {
        ffi::SQLITE_OK_LOAD_PERMANENTLY
    } else {
        ffi::SQLITE_OK
    }
}

/// Opens the store that `LTX_BUCKET` names, or an in-memory one.
#[cfg(not(target_arch = "wasm32"))]
fn extension_store() -> Result<Arc<dyn SyncObjectStore>, crate::store::StoreError> {
    #[cfg(feature = "cloud")]
    if let Some(uri) = std::env::var("LTX_BUCKET")
        .ok()
        .filter(|uri| !uri.trim().is_empty())
    {
        return crate::cloud_store::open_store_from_uri(&uri);
    }
    Ok(Arc::new(crate::store::MemObjectStore::new()))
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
