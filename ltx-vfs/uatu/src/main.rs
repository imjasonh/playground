//! CLI entry point for `ltx-vfs`'s `uatu` deterministic simulation harness.

use ltx_vfs_uatu::target::default_r2_faults;
use ltx_vfs_uatu::target::LtxVfsTarget;
use ltx_vfs_uatu::GUEST_WASM_PATH;
use std::path::Path;
use std::process::ExitCode;
use uatu_cf::R2FaultConfig;

fn main() -> ExitCode {
    uatu::cli::run_target("ltx-vfs", Path::new(GUEST_WASM_PATH), |faults_enabled| {
        if faults_enabled {
            LtxVfsTarget::new(default_r2_faults())
        } else {
            LtxVfsTarget::new(R2FaultConfig::none())
        }
    })
}
