//! Freestanding C runtime shims used by bundled `sqlite3.c` on `wasm32-unknown-unknown`.

#![cfg(target_arch = "wasm32")]

use std::alloc::alloc;
use std::alloc::alloc_zeroed;
use std::alloc::dealloc;
use std::alloc::realloc as rust_realloc;
use std::alloc::Layout;
use std::ffi::c_char;
use std::ffi::c_int;
use std::ffi::c_long;
use std::ffi::c_longlong;
use std::ffi::c_ulong;
use std::ffi::c_ulonglong;
use std::ffi::c_void;
use std::ptr;

const ALIGN: usize = 8;
const HEADER_BYTES: usize = 16;

static mut ERRNO_VAL: c_int = 0;

#[no_mangle]
extern "C" fn __ltx_errno_location() -> *mut c_int {
    ptr::addr_of_mut!(ERRNO_VAL)
}

#[no_mangle]
unsafe extern "C" fn malloc(size: usize) -> *mut c_void {
    let payload = size.max(1);
    let Some(total) = payload.checked_add(HEADER_BYTES) else {
        return ptr::null_mut();
    };
    let Ok(layout) = Layout::from_size_align(total, ALIGN) else {
        return ptr::null_mut();
    };
    // SAFETY: `layout` has non-zero size and power-of-two alignment.
    let base = unsafe { alloc(layout) };
    if base.is_null() {
        return ptr::null_mut();
    }
    // SAFETY: `base` has at least `HEADER_BYTES` writable bytes.
    unsafe {
        (base as *mut usize).write(total);
        base.add(HEADER_BYTES) as *mut c_void
    }
}

#[no_mangle]
unsafe extern "C" fn calloc(nmemb: usize, size: usize) -> *mut c_void {
    let Some(bytes) = nmemb.checked_mul(size) else {
        return ptr::null_mut();
    };
    let payload = bytes.max(1);
    let Some(total) = payload.checked_add(HEADER_BYTES) else {
        return ptr::null_mut();
    };
    let Ok(layout) = Layout::from_size_align(total, ALIGN) else {
        return ptr::null_mut();
    };
    // SAFETY: `layout` has non-zero size and power-of-two alignment.
    let base = unsafe { alloc_zeroed(layout) };
    if base.is_null() {
        return ptr::null_mut();
    }
    // SAFETY: `base` has at least `HEADER_BYTES` writable bytes.
    unsafe {
        (base as *mut usize).write(total);
        base.add(HEADER_BYTES) as *mut c_void
    }
}

#[no_mangle]
unsafe extern "C" fn free(p: *mut c_void) {
    if p.is_null() {
        return;
    }
    // SAFETY: Pointer was returned by `malloc`, `calloc`, or `realloc` with `HEADER_BYTES` prefix.
    unsafe {
        let base = (p as *mut u8).sub(HEADER_BYTES);
        let total = (base as *const usize).read();
        if let Ok(layout) = Layout::from_size_align(total, ALIGN) {
            dealloc(base, layout);
        }
    }
}

#[no_mangle]
unsafe extern "C" fn realloc(p: *mut c_void, new_size: usize) -> *mut c_void {
    if p.is_null() {
        // SAFETY: Delegating null pointer to `malloc` per C standard.
        return unsafe { malloc(new_size) };
    }
    if new_size == 0 {
        // SAFETY: `p` is non-null allocation from this allocator.
        unsafe { free(p) };
        return ptr::null_mut();
    }
    let Some(new_total) = new_size.checked_add(HEADER_BYTES) else {
        return ptr::null_mut();
    };
    // SAFETY: `p` was allocated with `HEADER_BYTES` prefix storing old total size.
    unsafe {
        let old_base = (p as *mut u8).sub(HEADER_BYTES);
        let old_total = (old_base as *const usize).read();
        let Ok(old_layout) = Layout::from_size_align(old_total, ALIGN) else {
            return ptr::null_mut();
        };
        let new_base = rust_realloc(old_base, old_layout, new_total);
        if new_base.is_null() {
            return ptr::null_mut();
        }
        (new_base as *mut usize).write(new_total);
        new_base.add(HEADER_BYTES) as *mut c_void
    }
}

#[no_mangle]
unsafe extern "C" fn abort() -> ! {
    std::process::abort()
}

#[no_mangle]
pub extern "C" fn abs(j: c_int) -> c_int {
    j.wrapping_abs()
}

#[no_mangle]
unsafe extern "C" fn strlen(s: *const c_char) -> usize {
    let mut len = 0usize;
    // SAFETY: Caller passes NUL-terminated C string.
    unsafe {
        while *s.add(len) != 0 {
            len += 1;
        }
    }
    len
}

#[no_mangle]
unsafe extern "C" fn strcmp(s1: *const c_char, s2: *const c_char) -> c_int {
    let mut i = 0usize;
    // SAFETY: Caller passes NUL-terminated C strings.
    unsafe {
        loop {
            let a = *s1.add(i) as u8;
            let b = *s2.add(i) as u8;
            if a != b || a == 0 {
                return (a as c_int) - (b as c_int);
            }
            i += 1;
        }
    }
}

#[no_mangle]
unsafe extern "C" fn strncmp(s1: *const c_char, s2: *const c_char, n: usize) -> c_int {
    let mut i = 0usize;
    // SAFETY: Caller passes strings readable up to `n` bytes or NUL terminator.
    unsafe {
        while i < n {
            let a = *s1.add(i) as u8;
            let b = *s2.add(i) as u8;
            if a != b || a == 0 {
                return (a as c_int) - (b as c_int);
            }
            i += 1;
        }
    }
    0
}

#[no_mangle]
unsafe extern "C" fn memchr(s: *const c_void, c: c_int, n: usize) -> *mut c_void {
    let needle = (c & 0xff) as u8;
    let bytes = s as *const u8;
    // SAFETY: Caller guarantees `s` is readable for `n` bytes.
    unsafe {
        for i in 0..n {
            if *bytes.add(i) == needle {
                return bytes.add(i) as *mut c_void;
            }
        }
    }
    ptr::null_mut()
}

#[no_mangle]
unsafe extern "C" fn strchr(s: *const c_char, c: c_int) -> *mut c_char {
    let needle = (c & 0xff) as u8;
    let mut p = s as *const u8;
    // SAFETY: Caller passes NUL-terminated C string.
    unsafe {
        loop {
            let ch = *p;
            if ch == needle {
                return p as *mut c_char;
            }
            if ch == 0 {
                return ptr::null_mut();
            }
            p = p.add(1);
        }
    }
}

#[no_mangle]
unsafe extern "C" fn strrchr(s: *const c_char, c: c_int) -> *mut c_char {
    let needle = (c & 0xff) as u8;
    let mut p = s as *const u8;
    let mut last: *mut c_char = ptr::null_mut();
    // SAFETY: Caller passes NUL-terminated C string.
    unsafe {
        loop {
            let ch = *p;
            if ch == needle {
                last = p as *mut c_char;
            }
            if ch == 0 {
                return last;
            }
            p = p.add(1);
        }
    }
}

#[no_mangle]
unsafe extern "C" fn strcspn(s: *const c_char, reject: *const c_char) -> usize {
    let mut count = 0usize;
    // SAFETY: Caller passes NUL-terminated C strings.
    unsafe {
        while *s.add(count) != 0 {
            let ch = *s.add(count) as u8;
            let mut r = reject as *const u8;
            while *r != 0 {
                if *r == ch {
                    return count;
                }
                r = r.add(1);
            }
            count += 1;
        }
    }
    count
}

#[no_mangle]
unsafe extern "C" fn strspn(s: *const c_char, accept: *const c_char) -> usize {
    let mut count = 0usize;
    // SAFETY: Caller passes NUL-terminated C strings.
    unsafe {
        while *s.add(count) != 0 {
            let ch = *s.add(count) as u8;
            let mut a = accept as *const u8;
            let mut found = false;
            while *a != 0 {
                if *a == ch {
                    found = true;
                    break;
                }
                a = a.add(1);
            }
            if !found {
                return count;
            }
            count += 1;
        }
    }
    count
}

#[no_mangle]
unsafe extern "C" fn qsort(
    base: *mut c_void,
    nmemb: usize,
    size: usize,
    compar: Option<unsafe extern "C" fn(*const c_void, *const c_void) -> c_int>,
) {
    let Some(cmp) = compar else {
        return;
    };
    if base.is_null() || nmemb <= 1 || size == 0 {
        return;
    }
    let bytes = base as *mut u8;
    let swap_elems = |i: usize, j: usize| {
        if i == j {
            return;
        }
        // SAFETY: `i` and `j` are distinct indices `< nmemb`, each `size` bytes wide.
        unsafe {
            ptr::swap_nonoverlapping(bytes.add(i * size), bytes.add(j * size), size);
        }
    };
    let sift_down = |mut root: usize, end: usize| {
        loop {
            let left = 2 * root + 1;
            if left >= end {
                break;
            }
            let mut swap_idx = root;
            // SAFETY: Indices are `< nmemb`.
            unsafe {
                if cmp(
                    bytes.add(swap_idx * size) as *const c_void,
                    bytes.add(left * size) as *const c_void,
                ) < 0
                {
                    swap_idx = left;
                }
                let right = left + 1;
                if right < end
                    && cmp(
                        bytes.add(swap_idx * size) as *const c_void,
                        bytes.add(right * size) as *const c_void,
                    ) < 0
                {
                    swap_idx = right;
                }
            }
            if swap_idx == root {
                break;
            }
            swap_elems(root, swap_idx);
            root = swap_idx;
        }
    };

    let mut start = nmemb / 2;
    while start > 0 {
        start -= 1;
        sift_down(start, nmemb);
    }
    let mut end = nmemb;
    while end > 1 {
        end -= 1;
        swap_elems(0, end);
        sift_down(0, end);
    }
}

#[no_mangle]
pub extern "C" fn log(x: f64) -> f64 {
    x.ln()
}

#[no_mangle]
pub extern "C" fn log10(x: f64) -> f64 {
    x.log10()
}

#[no_mangle]
pub extern "C" fn log2(x: f64) -> f64 {
    x.log2()
}

#[no_mangle]
pub extern "C" fn exp(x: f64) -> f64 {
    x.exp()
}

#[no_mangle]
pub extern "C" fn pow(x: f64, y: f64) -> f64 {
    x.powf(y)
}

#[no_mangle]
pub extern "C" fn sqrt(x: f64) -> f64 {
    x.sqrt()
}

#[no_mangle]
pub extern "C" fn floor(x: f64) -> f64 {
    x.floor()
}

#[no_mangle]
pub extern "C" fn ceil(x: f64) -> f64 {
    x.ceil()
}

#[no_mangle]
pub extern "C" fn round(x: f64) -> f64 {
    x.round()
}

#[no_mangle]
pub extern "C" fn trunc(x: f64) -> f64 {
    x.trunc()
}

#[no_mangle]
pub extern "C" fn fmod(x: f64, y: f64) -> f64 {
    x % y
}

#[no_mangle]
pub extern "C" fn sin(x: f64) -> f64 {
    x.sin()
}

#[no_mangle]
pub extern "C" fn cos(x: f64) -> f64 {
    x.cos()
}

#[no_mangle]
pub extern "C" fn tan(x: f64) -> f64 {
    x.tan()
}

#[no_mangle]
pub extern "C" fn asin(x: f64) -> f64 {
    x.asin()
}

#[no_mangle]
pub extern "C" fn acos(x: f64) -> f64 {
    x.acos()
}

#[no_mangle]
pub extern "C" fn atan(x: f64) -> f64 {
    x.atan()
}

#[no_mangle]
pub extern "C" fn atan2(y: f64, x: f64) -> f64 {
    y.atan2(x)
}

#[no_mangle]
pub extern "C" fn sinh(x: f64) -> f64 {
    x.sinh()
}

#[no_mangle]
pub extern "C" fn cosh(x: f64) -> f64 {
    x.cosh()
}

#[no_mangle]
pub extern "C" fn tanh(x: f64) -> f64 {
    x.tanh()
}

#[no_mangle]
pub extern "C" fn asinh(x: f64) -> f64 {
    x.asinh()
}

#[no_mangle]
pub extern "C" fn acosh(x: f64) -> f64 {
    x.acosh()
}

#[no_mangle]
pub extern "C" fn atanh(x: f64) -> f64 {
    x.atanh()
}

#[no_mangle]
pub extern "C" fn getenv(_name: *const c_char) -> *mut c_char {
    ptr::null_mut()
}

#[no_mangle]
unsafe extern "C" fn time(tloc: *mut i64) -> i64 {
    if !tloc.is_null() {
        // SAFETY: Non-null output pointer provided by caller.
        unsafe { *tloc = 0 };
    }
    0
}

#[no_mangle]
pub extern "C" fn strtol(_nptr: *const c_char, _endptr: *mut *mut c_char, _base: c_int) -> c_long {
    0
}

#[no_mangle]
pub extern "C" fn strtoul(
    _nptr: *const c_char,
    _endptr: *mut *mut c_char,
    _base: c_int,
) -> c_ulong {
    0
}

#[no_mangle]
pub extern "C" fn strtoll(
    _nptr: *const c_char,
    _endptr: *mut *mut c_char,
    _base: c_int,
) -> c_longlong {
    0
}

#[no_mangle]
pub extern "C" fn strtoull(
    _nptr: *const c_char,
    _endptr: *mut *mut c_char,
    _base: c_int,
) -> c_ulonglong {
    0
}

#[no_mangle]
pub extern "C" fn sqlite3_os_init() -> c_int {
    match crate::vfs::register_ltx_vfs(true) {
        Ok(()) => libsqlite3_sys::SQLITE_OK,
        Err(code) => code,
    }
}

#[no_mangle]
pub extern "C" fn sqlite3_os_end() -> c_int {
    libsqlite3_sys::SQLITE_OK
}
