//! CLI entry point for `ltx-vfs`'s `uatu` deterministic simulation harness.

use ltx_vfs_uatu::load_engine;
use ltx_vfs_uatu::soak::soak_r2_faults;
use ltx_vfs_uatu::soak::SoakConfig;
use ltx_vfs_uatu::soak::SOAK_ENV;
use ltx_vfs_uatu::soak_run::run_soak;
use ltx_vfs_uatu::soak_run::SoakArgs;
use ltx_vfs_uatu::target::default_r2_faults;
use ltx_vfs_uatu::target::LtxVfsTarget;
use ltx_vfs_uatu::GUEST_WASM_PATH;
use std::path::Path;
use std::process::ExitCode;
use uatu_cf::R2FaultConfig;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    if args.get(1).map(String::as_str) == Some("soak") {
        let soak_args = match SoakArgs::parse(&args[2..]) {
            Ok(a) => a,
            Err(e) => {
                eprintln!("{e}");
                return ExitCode::FAILURE;
            }
        };
        let engine = match load_engine() {
            Ok(e) => e,
            Err(e) => {
                eprintln!("failed to load ltx-vfs guest: {e}");
                return ExitCode::FAILURE;
            }
        };
        return run_soak(&engine, &soak_args);
    }

    let soak = std::env::var(SOAK_ENV).is_ok_and(|v| v == "1");
    uatu::cli::run_target(
        "ltx-vfs",
        Path::new(GUEST_WASM_PATH),
        |faults_enabled| match (soak, faults_enabled) {
            (true, true) => LtxVfsTarget::soak(soak_r2_faults(), SoakConfig::default()),
            (true, false) => LtxVfsTarget::soak(R2FaultConfig::none(), SoakConfig::default()),
            (false, true) => LtxVfsTarget::new(default_r2_faults()),
            (false, false) => LtxVfsTarget::new(R2FaultConfig::none()),
        },
    )
}
