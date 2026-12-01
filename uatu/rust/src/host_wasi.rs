//! Calls uatu's host functions.

use std::sync::Once;

#[link(wasm_import_module = "uatu")]
unsafe extern "C" {
    #[link_name = "draw"]
    fn uatu_draw(bound: i64) -> i64;
    #[link_name = "assert"]
    fn uatu_assert(
        kind: i32,
        name_ptr: i32,
        name_len: i32,
        ok: i32,
        detail_ptr: i32,
        detail_len: i32,
    );
}

static HOOK: Once = Once::new();

/// Makes a panic exit with status 101, the status libtest gives a failed
/// test. wasm32-wasip1 aborts on panic, and uatu can't read an aborted
/// run's output or shrink its choices.
fn exit_on_panic() {
    HOOK.call_once(|| {
        let previous = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            previous(info);
            std::process::exit(101);
        }));
    });
}

pub fn draw(bound: u64) -> u64 {
    exit_on_panic();
    // SAFETY: uatu.draw reads only its argument.
    unsafe { uatu_draw(bound as i64) as u64 }
}

pub fn assert(kind: u32, name: &str, ok: bool, detail: &str) {
    exit_on_panic();
    // SAFETY: uatu.assert reads the two strings from guest memory during
    // the call. wasm32 pointers and lengths fit in i32.
    unsafe {
        uatu_assert(
            kind as i32,
            name.as_ptr() as i32,
            name.len() as i32,
            i32::from(ok),
            detail.as_ptr() as i32,
            detail.len() as i32,
        );
    }
}
