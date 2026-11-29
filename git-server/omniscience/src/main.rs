//! Entry point for `git-server`'s `omniscience` harness (invoked directly or
//! discovered automatically by the top-level `omniscience` CLI).

use git_server_omniscience::load_engine;
use git_server_omniscience::services::FaultConfig;
use git_server_omniscience::target::GitServerTarget;
use std::process::ExitCode;

fn main() -> ExitCode {
    let engine = match load_engine() {
        Ok(e) => e,
        Err(e) => {
            eprintln!("failed to initialize git-server guest engine: {e}");
            return ExitCode::FAILURE;
        }
    };
    omniscience::cli::run_target("git-server", engine, |faults_enabled| {
        if faults_enabled {
            GitServerTarget::new(FaultConfig::default())
        } else {
            GitServerTarget::new(FaultConfig::none())
        }
    })
}
