//! Uatu harness for scad-print's JavaScript: its pure functions, and its
//! order and payment flow against simulated services. See `target.rs` for
//! what it runs, and `guest/checks.js` and `guest/orders.js` for the
//! properties.

mod target;

use std::path::Path;
use std::process::ExitCode;
use target::ScadPrintTarget;

/// The guest that `build.rs` built.
const GUEST_WASM_PATH: &str = env!("SCAD_PRINT_GUEST_WASM");

/// Set to `1` to fail on the properties in [`target::KNOWN_BUGS`] too. The
/// recipes of those bugs replay only with it set.
const STRICT_ENV: &str = "SCAD_PRINT_UATU_STRICT";

fn main() -> ExitCode {
    let strict = std::env::var(STRICT_ENV).is_ok_and(|v| v == "1");
    uatu::cli::run_target("scad-print", Path::new(GUEST_WASM_PATH), |_faults| {
        ScadPrintTarget::new(strict)
    })
}
