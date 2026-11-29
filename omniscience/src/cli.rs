//! Reusable CLI runner for any target harness crate (`<app>/omniscience/`).
//!
//! A target's `src/main.rs` only needs to load its compiled guest `.wasm` and
//! call [`run_target`]; all argument parsing, exploration reporting, replay,
//! and determinism checking are provided here.

use crate::explorer::{explore, ExploreConfig};
use crate::sim::{ReplayRecipe, Universe};
use crate::target::{Target, VmFaultConfig};
use crate::vm::DetEngine;
use std::env;
use std::process::ExitCode;

fn print_usage(target_name: &str) {
    eprintln!(
        "Usage ({target_name} omniscience harness):
  explore [--seed N] [--branches N] [--steps N] [--workers N] [--no-faults] [--stop-first] [--save-recipe PATH]
  replay <recipe.json>
  check-determinism [--seed N] [--steps N]"
    );
}

/// Entry point for a target harness binary. `make_target(faults_enabled)`
/// constructs a fresh [`Target`] instance for each run/replay.
pub fn run_target<T, F>(target_name: &str, engine: DetEngine, make_target: F) -> ExitCode
where
    T: Target,
    F: Fn(bool) -> T,
{
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        print_usage(target_name);
        return ExitCode::from(2);
    }

    match args[0].as_str() {
        "explore" => cmd_explore(target_name, &engine, &make_target, &args[1..]),
        "replay" => cmd_replay(&engine, &make_target, &args[1..]),
        "check-determinism" => cmd_check_det(&engine, &make_target, &args[1..]),
        "-h" | "--help" | "help" => {
            print_usage(target_name);
            ExitCode::SUCCESS
        }
        other => {
            eprintln!("unknown subcommand: {other}");
            print_usage(target_name);
            ExitCode::from(2)
        }
    }
}

fn cmd_explore<T, F>(
    target_name: &str,
    engine: &DetEngine,
    make_target: &F,
    args: &[String],
) -> ExitCode
where
    T: Target,
    F: Fn(bool) -> T,
{
    let mut cfg = ExploreConfig::default();
    let mut faults_enabled = true;
    let mut save_recipe: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--seed" => {
                i += 1;
                cfg.root_seed = args
                    .get(i)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(cfg.root_seed);
            }
            "--branches" => {
                i += 1;
                cfg.branches = args
                    .get(i)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(cfg.branches);
            }
            "--steps" => {
                i += 1;
                cfg.steps_per_branch = args
                    .get(i)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(cfg.steps_per_branch);
            }
            "--workers" => {
                i += 1;
                cfg.max_workers = args
                    .get(i)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(cfg.max_workers);
            }
            "--no-faults" => {
                cfg.vm_faults = VmFaultConfig::none();
                faults_enabled = false;
            }
            "--stop-first" => {
                cfg.stop_on_first_violation = true;
            }
            "--save-recipe" => {
                i += 1;
                save_recipe = args.get(i).cloned();
            }
            other => {
                eprintln!("unknown flag: {other}");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    println!(
        "omniscience: exploring target={target_name} (seed={}, branches={}, steps/branch={}, workers={}, cov_sites={})",
        cfg.root_seed, cfg.branches, cfg.steps_per_branch, cfg.max_workers, engine.num_cov_sites
    );

    let target = make_target(faults_enabled);
    let report = match explore(engine, &target, &cfg) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("exploration error: {e}");
            return ExitCode::FAILURE;
        }
    };

    println!("\n=== Exploration Summary ===");
    println!("branches run:      {}", report.branches_run);
    println!("total ticks:       {}", report.total_steps);
    println!("snapshots taken:   {}", report.snapshots_taken);
    println!(
        "Wasm edges hit:    {} (from {} instrumented sites)",
        report.unique_edges_hit, report.total_cov_sites
    );

    println!("\n=== ALWAYS Properties ===");
    for (name, (pass, fail)) in &report.ledger.always {
        let mark = if *fail == 0 { "PASS" } else { "FAIL" };
        println!("  [{mark}] {name:<34} pass={pass:<6} fail={fail}");
    }

    println!("\n=== SOMETIMES Properties ===");
    for (name, hits) in &report.ledger.sometimes {
        let mark = if *hits > 0 { "HIT " } else { "MISS" };
        println!("  [{mark}] {name:<34} hits={hits}");
    }

    if report.findings.is_empty() {
        println!("\nNo invariant violations found.");
        return ExitCode::SUCCESS;
    }

    println!("\n=== VIOLATIONS FOUND ({}) ===", report.findings.len());
    for (idx, f) in report.findings.iter().enumerate() {
        println!(
            "\n--- Finding #{} [{}] at step {} ---",
            idx + 1,
            f.violation.property,
            f.violation.step
        );
        println!("detail: {}", f.violation.detail);
        println!("branch_path: {:?}", f.recipe.branch_path);
        println!("trace tail:");
        for line in &f.trace_tail {
            println!("  {line}");
        }
        if idx == 0 {
            if let Some(path) = &save_recipe {
                if let Ok(json) = serde_json::to_string_pretty(&f.recipe) {
                    let _ = std::fs::write(path, json);
                    println!("saved replay recipe to {path}");
                }
            }
        }
    }

    ExitCode::FAILURE
}

fn cmd_replay<T, F>(engine: &DetEngine, make_target: &F, args: &[String]) -> ExitCode
where
    T: Target,
    F: Fn(bool) -> T,
{
    let Some(path) = args.first() else {
        eprintln!("replay requires a <recipe.json> path");
        return ExitCode::from(2);
    };
    let raw = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("failed to read {path}: {e}");
            return ExitCode::FAILURE;
        }
    };
    let recipe: ReplayRecipe = match serde_json::from_str(&raw) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("invalid recipe json: {e}");
            return ExitCode::FAILURE;
        }
    };
    let faults_enabled = recipe.vm_faults != VmFaultConfig::none();
    match Universe::replay(engine.clone(), make_target(faults_enabled), &recipe) {
        Ok(u) => {
            println!("replayed {} steps: {}", u.step, u.state_fingerprint());
            for line in &u.trace {
                println!("  {line}");
            }
            if u.ledger.has_violations() {
                println!("\nViolations reproduced ({}):", u.ledger.violations.len());
                for v in &u.ledger.violations {
                    println!("  [step {}] {}: {}", v.step, v.property, v.detail);
                }
                ExitCode::FAILURE
            } else {
                println!("\nNo violations reproduced.");
                ExitCode::SUCCESS
            }
        }
        Err(e) => {
            eprintln!("replay error: {e}");
            ExitCode::FAILURE
        }
    }
}

fn cmd_check_det<T, F>(engine: &DetEngine, make_target: &F, args: &[String]) -> ExitCode
where
    T: Target,
    F: Fn(bool) -> T,
{
    let mut seed: u64 = 12345;
    let mut steps: u64 = 120;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--seed" => {
                i += 1;
                seed = args.get(i).and_then(|s| s.parse().ok()).unwrap_or(seed);
            }
            "--steps" => {
                i += 1;
                steps = args.get(i).and_then(|s| s.parse().ok()).unwrap_or(steps);
            }
            _ => {}
        }
        i += 1;
    }

    let run = || {
        let mut u = Universe::new(
            engine.clone(),
            make_target(true),
            seed,
            3,
            VmFaultConfig::default(),
        );
        for _ in 0..steps {
            u.tick().expect("tick");
        }
        (u.state_fingerprint(), u.trace)
    };

    let (fp1, t1) = run();
    let (fp2, t2) = run();
    if fp1 == fp2 && t1 == t2 {
        println!("DETERMINISM OK (seed={seed}, steps={steps}): {fp1}");
        ExitCode::SUCCESS
    } else {
        eprintln!("DETERMINISM FAILED!\nrun1: {fp1}\nrun2: {fp2}");
        ExitCode::FAILURE
    }
}
