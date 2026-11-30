//! Entry point for `rails-server`'s `uatu` harness (invoked directly or
//! discovered automatically by the top-level `uatu` CLI).

use rails_server_uatu::services::FaultConfig;
use rails_server_uatu::target::RailsServerTarget;
use rails_server_uatu::GUEST_WASM_PATH;
use std::path::Path;
use std::process::ExitCode;

fn main() -> ExitCode {
    uatu::cli::run_target(
        "rails-server",
        Path::new(GUEST_WASM_PATH),
        |faults_enabled| {
            if faults_enabled {
                RailsServerTarget::new(FaultConfig::default())
            } else {
                RailsServerTarget::new(FaultConfig::none())
            }
        },
    )
}
