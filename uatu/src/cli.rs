//! Reusable CLI runner for any target harness crate (`<app>/uatu/`).
//!
//! A target's `src/main.rs` only needs to load its compiled guest `.wasm` and
//! call [`run_target`]; all argument parsing, exploration reporting, replay,
//! and determinism checking are provided here.

use crate::explorer::{explore, ExploreConfig};
use crate::sim::{ReplayRecipe, SimConfig, Topology, Universe};
use crate::target::{Target, VmFaultConfig};
use crate::vm::DetEngine;
use std::env;
use std::process::ExitCode;

fn print_usage(target_name: &str) {
    eprintln!(
        "Usage ({target_name} uatu harness):
  explore [--seed N] [--branches N] [--steps N] [--workers N | --nodes N] [--no-faults] [--quiet N] [--stop-first] [--save-recipe PATH] [--cov-report] [--cov-filter SUBSTR]
  replay <recipe.json>
  check-determinism [--seed N] [--steps N] [--nodes N]"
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
    let mut workers: Option<usize> = None;
    let mut nodes: Option<usize> = None;
    let mut save_recipe: Option<String> = None;
    let mut cov_report = false;
    let mut cov_filter: Option<String> = None;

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
                workers = args.get(i).and_then(|s| s.parse().ok());
            }
            "--nodes" => {
                i += 1;
                nodes = args.get(i).and_then(|s| s.parse().ok());
            }
            "--no-faults" => {
                faults_enabled = false;
            }
            "--quiet" => {
                i += 1;
                cfg.quiet_ticks = args
                    .get(i)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(cfg.quiet_ticks);
            }
            "--stop-first" => {
                cfg.stop_on_first_violation = true;
            }
            "--save-recipe" => {
                i += 1;
                save_recipe = args.get(i).cloned();
            }
            "--cov-report" => {
                cov_report = true;
            }
            "--cov-filter" => {
                i += 1;
                cov_filter = args.get(i).cloned();
                cov_report = true;
            }
            other => {
                eprintln!("unknown flag: {other}");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    cfg.sim = match sim_config(workers, nodes, faults_enabled) {
        Ok(sim) => sim,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::from(2);
        }
    };

    println!(
        "uatu: exploring target={target_name} (seed={}, branches={}, steps/branch={}, quiet={}, {}, cov_sites={})",
        cfg.root_seed,
        cfg.branches,
        cfg.steps_per_branch,
        cfg.quiet_ticks,
        describe_topology(&cfg.sim.topology),
        engine.num_cov_sites
    );

    let target = make_target(faults_enabled);
    let report = match explore(engine, &target, &cfg) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("exploration error: {e}");
            return ExitCode::FAILURE;
        }
    };

    let site_pct = if report.total_cov_sites > 0 {
        (report.unique_sites_hit as f64) * 100.0 / (report.total_cov_sites as f64)
    } else {
        0.0
    };
    println!("\n=== Exploration Summary ===");
    println!("branches run:      {}", report.branches_run);
    println!("total ticks:       {}", report.total_steps);
    println!("snapshots taken:   {}", report.snapshots_taken);
    println!(
        "Wasm sites hit:    {} / {} ({site_pct:.1}%)",
        report.unique_sites_hit, report.total_cov_sites
    );
    println!("Wasm edges hit:    {}", report.unique_edges_hit);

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

    println!("\n=== EVENTUALLY Properties ===");
    for (name, st) in &report.ledger.eventually {
        let mark = if st.failed > 0 {
            "FAIL"
        } else if st.inconclusive > 0 {
            "OPEN"
        } else {
            "PASS"
        };
        println!(
            "  [{mark}] {name:<34} opened={:<6} discharged={:<6} failed={} inconclusive={}",
            st.opened, st.discharged, st.failed, st.inconclusive
        );
    }

    if cov_report {
        print_cov_report(&report.func_coverage, cov_filter.as_deref());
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
    let faults_enabled = recipe.sim.faults != VmFaultConfig::none();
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
    let mut nodes: Option<usize> = None;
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
            "--nodes" => {
                i += 1;
                nodes = args.get(i).and_then(|s| s.parse().ok());
            }
            _ => {}
        }
        i += 1;
    }

    let sim = match sim_config(None, nodes, true) {
        Ok(sim) => sim,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::from(2);
        }
    };
    let run = || -> Result<(String, Vec<String>), String> {
        let mut u = Universe::new(engine.clone(), make_target(true), seed, sim.clone())?;
        for _ in 0..steps {
            u.tick()?;
        }
        Ok((u.state_fingerprint(), u.trace))
    };

    let (r1, r2) = (run(), run());
    let ((fp1, t1), (fp2, t2)) = match (r1, r2) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(e), _) | (_, Err(e)) => {
            eprintln!("simulation error: {e}");
            return ExitCode::FAILURE;
        }
    };
    if fp1 == fp2 && t1 == t2 {
        println!("DETERMINISM OK (seed={seed}, steps={steps}): {fp1}");
        ExitCode::SUCCESS
    } else {
        eprintln!("DETERMINISM FAILED!\nrun1: {fp1}\nrun2: {fp2}");
        ExitCode::FAILURE
    }
}

fn sim_config(
    workers: Option<usize>,
    nodes: Option<usize>,
    faults_enabled: bool,
) -> Result<SimConfig, String> {
    let sim = match (workers, nodes) {
        (Some(_), Some(_)) => return Err("--workers and --nodes are exclusive".to_string()),
        (_, Some(n)) => SimConfig::nodes(n),
        (Some(w), None) => SimConfig::request_scoped(w),
        (None, None) => SimConfig::default(),
    };
    Ok(if faults_enabled {
        sim
    } else {
        sim.with_faults(VmFaultConfig::none())
    })
}

fn describe_topology(t: &Topology) -> String {
    match t {
        Topology::RequestScoped {
            max_concurrent,
            warm_pool,
        } => format!("workers={max_concurrent}, warm_pool={warm_pool}"),
        Topology::Nodes { count } => format!("nodes={count}"),
    }
}

fn print_cov_report(funcs: &[crate::explorer::FuncCoverage], filter: Option<&str>) {
    let matched: Vec<&crate::explorer::FuncCoverage> = funcs
        .iter()
        .filter(|f| match filter {
            None => true,
            Some(sub) => {
                if let Some(prefix) = sub.strip_prefix('^') {
                    f.name.starts_with(prefix)
                        || f.name
                            .strip_prefix('<')
                            .is_some_and(|s| s.starts_with(prefix))
                } else {
                    f.name.contains(sub)
                }
            }
        })
        .collect();

    let total_funcs = matched.len();
    let hit_funcs = matched.iter().filter(|f| f.sites_hit > 0).count();
    let total_sites: u32 = matched.iter().map(|f| f.sites_total).sum();
    let hit_sites: u32 = matched.iter().map(|f| f.sites_hit).sum();
    let pct = if total_sites > 0 {
        (hit_sites as f64) * 100.0 / (total_sites as f64)
    } else {
        0.0
    };

    let heading = match filter {
        Some(sub) => format!("Function Coverage (filter: {sub})"),
        None => "Function Coverage (all functions)".to_string(),
    };
    println!("\n=== {heading} ===");
    println!("  functions hit: {hit_funcs} / {total_funcs}");
    println!("  sites hit:     {hit_sites} / {total_sites} ({pct:.1}%)");

    let mut unhit: Vec<&crate::explorer::FuncCoverage> = matched
        .iter()
        .copied()
        .filter(|f| f.sites_hit == 0 && f.sites_total > 0)
        .collect();
    unhit.sort_by(|a, b| b.sites_total.cmp(&a.sites_total).then(a.name.cmp(&b.name)));

    if !unhit.is_empty() {
        println!(
            "\n  Unhit functions ({} total, showing top 30 by sites):",
            unhit.len()
        );
        for f in unhit.iter().take(30) {
            println!("    0/{:<3}  {}", f.sites_total, f.name);
        }
    }

    let mut partial: Vec<&crate::explorer::FuncCoverage> = matched
        .iter()
        .copied()
        .filter(|f| f.sites_hit > 0 && f.sites_hit < f.sites_total)
        .collect();
    partial.sort_by(|a, b| {
        (b.sites_total - b.sites_hit)
            .cmp(&(a.sites_total - a.sites_hit))
            .then(a.name.cmp(&b.name))
    });

    if !partial.is_empty() {
        println!(
            "\n  Partially hit functions ({} total, showing top 30 by missed sites):",
            partial.len()
        );
        for f in partial.iter().take(30) {
            let missed = f.sites_total - f.sites_hit;
            println!(
                "    {:<3}/{:<3} (-{:<2})  {}",
                f.sites_hit, f.sites_total, missed, f.name
            );
        }
    }
}
