//! CLI runner for Tier 1 offline `autoresearch` fixed-budget trials.
//!
//! Usage:
//!   cargo run --release --bin autoresearch-offline -- --budget-secs 300

use std::time::Duration;

#[path = "../../autoresearch/config.rs"]
mod autoresearch_config;
#[path = "../../autoresearch/eval.rs"]
mod autoresearch_eval;

fn main() {
    let mut budget_secs = 300u64;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg == "--budget-secs" {
            if let Some(val) = args.next() {
                budget_secs = val.parse().unwrap_or(300);
            }
        }
    }

    let prod_cfg = autoresearch_config::candidate_production_model();
    let proxy_cfg = autoresearch_config::candidate_proxy_model();
    let recipe = autoresearch_config::candidate_recipe();

    match autoresearch_eval::run_fixed_budget_trial(
        &prod_cfg,
        &proxy_cfg,
        &recipe,
        Duration::from_secs(budget_secs),
    ) {
        Ok(report) => {
            println!(
                "{}",
                serde_json::to_string_pretty(&report).expect("serialize report")
            );
            if !report.passed_vram_gate {
                std::process::exit(2);
            }
        }
        Err(err) => {
            eprintln!("trial failed: {err}");
            std::process::exit(1);
        }
    }
}
