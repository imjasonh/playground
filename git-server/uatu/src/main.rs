//! Entry point for `git-server`'s `uatu` harness (invoked directly or
//! discovered automatically by the top-level `uatu` CLI).

use git_server_uatu::services::FaultConfig;
use git_server_uatu::target::GitServerTarget;
use git_server_uatu::GUEST_WASM_PATH;
use std::path::Path;
use std::process::ExitCode;

fn main() -> ExitCode {
    uatu::cli::run_target("git-server", Path::new(GUEST_WASM_PATH), |faults_enabled| {
        if faults_enabled {
            GitServerTarget::new(FaultConfig::default())
        } else {
            GitServerTarget::new(FaultConfig::none())
        }
    })
}
