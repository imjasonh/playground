//! Entry point for liquid's uatu harness.

use liquid_uatu::target::LiquidTarget;
use liquid_uatu::GUEST_WASM_PATH;
use std::path::Path;
use std::process::ExitCode;

fn main() -> ExitCode {
    uatu::cli::run_target("liquid", Path::new(GUEST_WASM_PATH), |_| {
        LiquidTarget::default()
    })
}
