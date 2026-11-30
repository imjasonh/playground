//! Entry point for `rails-server`'s `uatu` harness (invoked directly or
//! discovered automatically by the top-level `uatu` CLI).

use rails_server_uatu::load_engine;
use rails_server_uatu::services::FaultConfig;
use rails_server_uatu::target::RailsServerTarget;
use std::process::ExitCode;

fn main() -> ExitCode {
    let engine = match load_engine() {
        Ok(e) => e,
        Err(e) => {
            eprintln!("failed to initialize rails-server guest engine: {e}");
            return ExitCode::FAILURE;
        }
    };
    uatu::cli::run_target("rails-server", engine, |faults_enabled| {
        if faults_enabled {
            RailsServerTarget::new(FaultConfig::default())
        } else {
            RailsServerTarget::new(FaultConfig::none())
        }
    })
}
