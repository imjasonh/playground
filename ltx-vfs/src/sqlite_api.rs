//! SQLite C-API dispatch that works both against the bundled `sqlite3.c` and
//! when `libltx_vfs` is loaded as an external extension into a host SQLite
//! (`sqlite3`, Python `sqlite3`, Ruby, etc.).
//!
//! When loaded via `sqlite3_ltxvfs_init`, the host passes its
//! `sqlite3_api_routines` pointer table (`pApi`). SQLite guarantees that table
//! is append-only (new routines are added only at the end since SQLite 3.3),
//! so each slot index matches `sqlite3ext.h`.

#![allow(clippy::too_many_arguments)]

use libsqlite3_sys as ffi;
use std::ffi::c_char;
use std::ffi::c_int;
use std::ffi::c_void;
#[cfg(not(target_arch = "wasm32"))]
use std::ptr;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::AtomicPtr;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::Ordering;

/// Minimum host SQLite version required when loaded as an extension (3.31.0,
/// matching `SQLITE_DIRECTONLY`).
#[cfg(not(target_arch = "wasm32"))]
pub const MIN_EXTENSION_SQLITE_VERSION: c_int = 3_031_000;

/// Host SQLite version that introduced `sqlite3_total_changes64` (slot 254).
#[cfg(not(target_arch = "wasm32"))]
const TOTAL_CHANGES64_SQLITE_VERSION: c_int = 3_037_000;

#[cfg(not(target_arch = "wasm32"))]
static EXTENSION_API: AtomicPtr<*const c_void> = AtomicPtr::new(ptr::null_mut());

/// Installs the host SQLite's `sqlite3_api_routines` table passed to
/// `sqlite3_ltxvfs_init`.
///
/// # Safety
///
/// `p_api` must be a valid `const sqlite3_api_routines *` from SQLite's
/// extension loader that stays live for the rest of the process.
#[cfg(not(target_arch = "wasm32"))]
pub unsafe fn install_extension_api(p_api: *const c_void) {
    if !p_api.is_null() {
        EXTENSION_API.store(p_api.cast::<*const c_void>().cast_mut(), Ordering::Release);
    }
}

/// Reads function pointer `T` from slot `index` of `sqlite3_api_routines`.
#[cfg(not(target_arch = "wasm32"))]
#[inline]
unsafe fn slot<T: Copy>(index: usize) -> Option<T> {
    const {
        assert!(std::mem::size_of::<T>() == std::mem::size_of::<*const c_void>());
    }
    let table = EXTENSION_API.load(Ordering::Acquire);
    if table.is_null() {
        return None;
    }
    // SAFETY: `table` is SQLite's append-only `sqlite3_api_routines` array.
    let ptr = unsafe { *table.add(index) };
    if ptr.is_null() {
        return None;
    }
    // SAFETY: Caller specifies the exact C function pointer type for `index`.
    Some(unsafe { std::mem::transmute_copy(&ptr) })
}

macro_rules! sqlite_fn {
    (
        $index:expr, $name:ident => $ffi_name:ident ( $($arg:ident : $ty:ty),* $(,)? ) $(-> $ret:ty)?
    ) => {
        #[inline]
        pub unsafe fn $name($($arg: $ty),*) $(-> $ret)? {
            #[cfg(not(target_arch = "wasm32"))]
            if let Some(f) = unsafe { slot::<unsafe extern "C" fn($($ty),*) $(-> $ret)?>($index) } {
                return unsafe { f($($arg),*) };
            }
            unsafe { ffi::$ffi_name($($arg),*) }
        }
    };
}

// Slot indices from `sqlite3ext.h` (`struct sqlite3_api_routines`).
sqlite_fn!(16, close => sqlite3_close(db: *mut ffi::sqlite3) -> c_int);
sqlite_fn!(19, column_blob => sqlite3_column_blob(stmt: *mut ffi::sqlite3_stmt, col: c_int) -> *const c_void);
sqlite_fn!(20, column_bytes => sqlite3_column_bytes(stmt: *mut ffi::sqlite3_stmt, col: c_int) -> c_int);
sqlite_fn!(22, column_count => sqlite3_column_count(stmt: *mut ffi::sqlite3_stmt) -> c_int);
sqlite_fn!(27, column_double => sqlite3_column_double(stmt: *mut ffi::sqlite3_stmt, col: c_int) -> f64);
sqlite_fn!(29, column_int64 => sqlite3_column_int64(stmt: *mut ffi::sqlite3_stmt, col: c_int) -> ffi::sqlite3_int64);
sqlite_fn!(30, column_name => sqlite3_column_name(stmt: *mut ffi::sqlite3_stmt, col: c_int) -> *const c_char);
sqlite_fn!(36, column_text => sqlite3_column_text(stmt: *mut ffi::sqlite3_stmt, col: c_int) -> *const u8);
sqlite_fn!(38, column_type => sqlite3_column_type(stmt: *mut ffi::sqlite3_stmt, col: c_int) -> c_int);
sqlite_fn!(50, declare_vtab => sqlite3_declare_vtab(db: *mut ffi::sqlite3, sql: *const c_char) -> c_int);
sqlite_fn!(53, errmsg => sqlite3_errmsg(db: *mut ffi::sqlite3) -> *const c_char);
sqlite_fn!(57, finalize => sqlite3_finalize(stmt: *mut ffi::sqlite3_stmt) -> c_int);
sqlite_fn!(58, free => sqlite3_free(ptr: *mut c_void));
sqlite_fn!(60, get_autocommit => sqlite3_get_autocommit(db: *mut ffi::sqlite3) -> c_int);
#[cfg(not(target_arch = "wasm32"))]
sqlite_fn!(67, libversion_number => sqlite3_libversion_number() -> c_int);
sqlite_fn!(
    75,
    progress_handler => sqlite3_progress_handler(
        db: *mut ffi::sqlite3,
        n: c_int,
        cb: Option<unsafe extern "C" fn(*mut c_void) -> c_int>,
        arg: *mut c_void,
    )
);
sqlite_fn!(80, result_error => sqlite3_result_error(ctx: *mut ffi::sqlite3_context, msg: *const c_char, len: c_int));
sqlite_fn!(82, result_int => sqlite3_result_int(ctx: *mut ffi::sqlite3_context, val: c_int));
sqlite_fn!(83, result_int64 => sqlite3_result_int64(ctx: *mut ffi::sqlite3_context, val: ffi::sqlite3_int64));
sqlite_fn!(84, result_null => sqlite3_result_null(ctx: *mut ffi::sqlite3_context));
sqlite_fn!(
    85,
    result_text => sqlite3_result_text(
        ctx: *mut ffi::sqlite3_context,
        val: *const c_char,
        len: c_int,
        destructor: ffi::sqlite3_destructor_type,
    )
);
sqlite_fn!(
    91,
    set_authorizer => sqlite3_set_authorizer(
        db: *mut ffi::sqlite3,
        auth: Option<
            unsafe extern "C" fn(
                *mut c_void,
                c_int,
                *const c_char,
                *const c_char,
                *const c_char,
                *const c_char,
            ) -> c_int,
        >,
        arg: *mut c_void,
    ) -> c_int
);
sqlite_fn!(94, step => sqlite3_step(stmt: *mut ffi::sqlite3_stmt) -> c_int);
#[cfg(not(target_arch = "wasm32"))]
sqlite_fn!(97, total_changes => sqlite3_total_changes(db: *mut ffi::sqlite3) -> c_int);
sqlite_fn!(101, user_data => sqlite3_user_data(ctx: *mut ffi::sqlite3_context) -> *mut c_void);
sqlite_fn!(103, value_bytes => sqlite3_value_bytes(val: *mut ffi::sqlite3_value) -> c_int);
sqlite_fn!(107, value_int64 => sqlite3_value_int64(val: *mut ffi::sqlite3_value) -> ffi::sqlite3_int64);
sqlite_fn!(109, value_text => sqlite3_value_text(val: *mut ffi::sqlite3_value) -> *const u8);
sqlite_fn!(113, value_type => sqlite3_value_type(val: *mut ffi::sqlite3_value) -> c_int);
sqlite_fn!(
    116,
    prepare_v2 => sqlite3_prepare_v2(
        db: *mut ffi::sqlite3,
        sql: *const c_char,
        n_byte: c_int,
        stmt: *mut *mut ffi::sqlite3_stmt,
        tail: *mut *const c_char,
    ) -> c_int
);
sqlite_fn!(
    119,
    create_module_v2 => sqlite3_create_module_v2(
        db: *mut ffi::sqlite3,
        name: *const c_char,
        module: *const ffi::sqlite3_module,
        client_data: *mut c_void,
        destroy: Option<unsafe extern "C" fn(*mut c_void)>,
    ) -> c_int
);
sqlite_fn!(
    127,
    file_control => sqlite3_file_control(
        db: *mut ffi::sqlite3,
        db_name: *const c_char,
        op: c_int,
        arg: *mut c_void,
    ) -> c_int
);
sqlite_fn!(
    135,
    open_v2 => sqlite3_open_v2(
        filename: *const c_char,
        pp_db: *mut *mut ffi::sqlite3,
        flags: c_int,
        vfs: *const c_char,
    ) -> c_int
);
sqlite_fn!(142, vfs_register => sqlite3_vfs_register(vfs: *mut ffi::sqlite3_vfs, make_dflt: c_int) -> c_int);
sqlite_fn!(149, context_db_handle => sqlite3_context_db_handle(ctx: *mut ffi::sqlite3_context) -> *mut ffi::sqlite3);
sqlite_fn!(
    162,
    create_function_v2 => sqlite3_create_function_v2(
        db: *mut ffi::sqlite3,
        name: *const c_char,
        n_arg: c_int,
        text_rep: c_int,
        app: *mut c_void,
        x_func: Option<unsafe extern "C" fn(*mut ffi::sqlite3_context, c_int, *mut *mut ffi::sqlite3_value)>,
        x_step: Option<unsafe extern "C" fn(*mut ffi::sqlite3_context, c_int, *mut *mut ffi::sqlite3_value)>,
        x_final: Option<unsafe extern "C" fn(*mut ffi::sqlite3_context)>,
        x_destroy: Option<unsafe extern "C" fn(*mut c_void)>,
    ) -> c_int
);
sqlite_fn!(185, stmt_readonly => sqlite3_stmt_readonly(stmt: *mut ffi::sqlite3_stmt) -> c_int);
sqlite_fn!(189, uri_parameter => sqlite3_uri_parameter(filename: *const c_char, param: *const c_char) -> *const c_char);
#[cfg(not(target_arch = "wasm32"))]
sqlite_fn!(
    192,
    auto_extension => sqlite3_auto_extension(
        entry: Option<
            unsafe extern "C" fn(
                *mut ffi::sqlite3,
                *mut *mut c_char,
                *const ffi::sqlite3_api_routines,
            ) -> c_int,
        >,
    ) -> c_int
);

/// Allocates a copy of `s` with SQLite's allocator (`sqlite3_mprintf("%s", s)`).
#[inline]
pub unsafe fn mprintf_str(s: *const c_char) -> *mut c_char {
    #[cfg(not(target_arch = "wasm32"))]
    if let Some(f) = unsafe { slot::<unsafe extern "C" fn(*const c_char, ...) -> *mut c_char>(69) }
    {
        return unsafe { f(c"%s".as_ptr(), s) };
    }
    unsafe { ffi::sqlite3_mprintf(c"%s".as_ptr(), s) }
}

/// Returns total row changes on `db`, falling back to 32-bit `total_changes`
/// when loaded into SQLite older than 3.37.0.
#[inline]
pub unsafe fn total_changes64(db: *mut ffi::sqlite3) -> ffi::sqlite3_int64 {
    #[cfg(not(target_arch = "wasm32"))]
    if !EXTENSION_API.load(Ordering::Acquire).is_null() {
        if unsafe { libversion_number() } >= TOTAL_CHANGES64_SQLITE_VERSION {
            if let Some(f) = unsafe {
                slot::<unsafe extern "C" fn(*mut ffi::sqlite3) -> ffi::sqlite3_int64>(254)
            } {
                return unsafe { f(db) };
            }
        }
        return i64::from(unsafe { total_changes(db) });
    }
    unsafe { ffi::sqlite3_total_changes64(db) }
}
