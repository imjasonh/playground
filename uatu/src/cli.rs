//! Reusable CLI runner for any target harness crate (`<app>/uatu/`).
//!
//! A target's `src/main.rs` only needs to call [`run_target`] with the path of
//! its compiled guest `.wasm`; argument parsing, guest loading, exploration
//! reporting, replay, shrinking, and determinism checking are provided here.

use crate::db;
use crate::explorer::{explore, ExploreConfig};
use crate::shrink::shrink;
use crate::sim::{ReplayRecipe, SimConfig, Topology, Universe};
use crate::target::{Target, VmFaultConfig};
use crate::vm::DetEngine;
use std::env;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

/// Replays a shrink may run unless `--runs` or `--shrink-runs` says otherwise.
const DEFAULT_SHRINK_RUNS: usize = 500;

/// Environment variable that names a guest `.wasm` to load in place of the
/// harness's default. `--guest PATH` takes precedence.
pub const GUEST_ENV: &str = "UATU_GUEST";

fn print_usage(target_name: &str) {
    eprintln!(
        "Usage ({target_name} uatu harness) [--guest PATH]:
  explore [--seed N] [--branches N] [--steps N] [--workers N | --nodes N] [--no-faults] [--quiet N] [--stop-first] [--shrink] [--shrink-runs N] [--db DIR] [--save-recipe PATH] [--cov-report] [--cov-filter SUBSTR]
  replay <recipe.json>
  shrink <recipe.json> [--property NAME] [--runs N] [--out PATH]
  check-determinism [--seed N] [--steps N] [--nodes N]

--guest PATH (or {GUEST_ENV}=PATH) loads that .wasm in place of the harness's
build. A module that `uatu instrument` already instrumented loads as is."
    );
}

/// Entry point for a target harness binary. It loads the guest from
/// `--guest PATH`, then [`GUEST_ENV`], then `default_guest`.
/// `make_target(faults_enabled)` constructs a fresh [`Target`] instance for
/// each run/replay.
pub fn run_target<T, F>(target_name: &str, default_guest: &Path, make_target: F) -> ExitCode
where
    T: Target,
    F: Fn(bool) -> T,
{
    let mut args: Vec<String> = env::args().skip(1).collect();
    let mut guest = env::var_os(GUEST_ENV).map(PathBuf::from);
    if let Some(i) = args.iter().position(|a| a == "--guest") {
        let Some(path) = args.get(i + 1).cloned() else {
            eprintln!("--guest requires a path");
            return ExitCode::from(2);
        };
        guest = Some(PathBuf::from(path));
        args.drain(i..i + 2);
    }
    let guest = guest.unwrap_or_else(|| default_guest.to_path_buf());
    run_target_args(target_name, &guest, args, make_target)
}

/// [`run_target`] with the guest and the arguments, starting at the
/// subcommand, already chosen.
pub fn run_target_args<T, F>(
    target_name: &str,
    guest: &Path,
    args: Vec<String>,
    make_target: F,
) -> ExitCode
where
    T: Target,
    F: Fn(bool) -> T,
{
    if args.is_empty() {
        print_usage(target_name);
        return ExitCode::from(2);
    }
    if matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage(target_name);
        return ExitCode::SUCCESS;
    }

    let engine = match DetEngine::from_wasm_file(guest) {
        Ok(e) => e,
        Err(e) => {
            eprintln!(
                "failed to load {target_name} guest {}: {e}",
                guest.display()
            );
            return ExitCode::FAILURE;
        }
    };

    match args[0].as_str() {
        "explore" => cmd_explore(target_name, &engine, &make_target, &args[1..]),
        "replay" => cmd_replay(&engine, &make_target, &args[1..]),
        "shrink" => cmd_shrink(&engine, &make_target, &args[1..]),
        "check-determinism" => cmd_check_det(&engine, &make_target, &args[1..]),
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
    let mut shrink_runs: Option<usize> = None;
    let mut db_dir: Option<PathBuf> = None;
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
            "--shrink" => {
                shrink_runs.get_or_insert(DEFAULT_SHRINK_RUNS);
            }
            "--shrink-runs" => {
                i += 1;
                shrink_runs = args.get(i).and_then(|s| s.parse().ok());
            }
            "--db" => {
                i += 1;
                db_dir = args.get(i).map(PathBuf::from);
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
    let mut regressions = 0;
    if let Some(dir) = &db_dir {
        match replay_db(engine, make_target, dir) {
            Ok(n) => regressions = n,
            Err(e) => {
                eprintln!("{e}");
                return ExitCode::FAILURE;
            }
        }
    }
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
        if regressions > 0 {
            println!("\nNo new violations found; {regressions} saved recipes still fail.");
            return ExitCode::FAILURE;
        }
        println!("\nNo invariant violations found.");
        return ExitCode::SUCCESS;
    }

    println!("\n=== VIOLATIONS FOUND ({}) ===", report.findings.len());
    for (idx, f) in report.findings.iter().enumerate() {
        let mut violation = f.violation.clone();
        let mut recipe = f.recipe.clone();
        let mut trace_tail = f.trace_tail.clone();
        if let Some(runs) = shrink_runs {
            match shrink(engine, &target, &recipe, Some(&violation.property), runs) {
                Ok(r) => {
                    println!(
                        "\nshrunk finding #{} from {} choices over {} ticks to {} choices over {} ticks in {} runs",
                        idx + 1,
                        r.original_choices,
                        r.original_steps,
                        r.recipe.choices.as_ref().map_or(0, Vec::len),
                        r.recipe.total_steps,
                        r.runs
                    );
                    violation = r.violation;
                    recipe = r.recipe;
                    let tail_start = r.trace.len().saturating_sub(30);
                    trace_tail = r.trace[tail_start..].to_vec();
                }
                Err(e) => eprintln!("shrink error for finding #{}: {e}", idx + 1),
            }
        }
        println!(
            "\n--- Finding #{} [{}] at step {} ---",
            idx + 1,
            violation.property,
            violation.step
        );
        println!("detail: {}", violation.detail);
        println!("branch_path: {:?}", recipe.branch_path);
        println!("trace tail:");
        for line in &trace_tail {
            println!("  {line}");
        }
        if idx == 0 {
            if let Some(path) = &save_recipe {
                match write_recipe(Path::new(path), &recipe) {
                    Ok(()) => println!("saved replay recipe to {path}"),
                    Err(e) => eprintln!("{e}"),
                }
            }
        }
        if let Some(dir) = &db_dir {
            match db::save(dir, &violation.property, &recipe) {
                Ok(p) => println!("saved to {}", p.display()),
                Err(e) => eprintln!("{e}"),
            }
        }
    }

    ExitCode::FAILURE
}

/// Replays every recipe in `dir` and returns how many still fail.
fn replay_db<T, F>(engine: &DetEngine, make_target: &F, dir: &Path) -> Result<usize, String>
where
    T: Target,
    F: Fn(bool) -> T,
{
    let recipes = db::load(dir)?;
    if recipes.is_empty() {
        return Ok(0);
    }
    println!("\n=== SAVED RECIPES ({}) ===", recipes.len());
    let mut failing = 0;
    for (path, recipe) in recipes {
        let target = make_target(faults_enabled(&recipe));
        let u = Universe::replay(engine.clone(), target, &recipe)
            .map_err(|e| format!("replay {}: {e}", path.display()))?;
        match u.ledger.violations.first() {
            Some(v) => {
                failing += 1;
                println!(
                    "  [FAIL] {} [{}] at step {}: {}",
                    path.display(),
                    v.property,
                    v.step,
                    v.detail
                );
            }
            None => println!("  [PASS] {}", path.display()),
        }
    }
    Ok(failing)
}

fn cmd_shrink<T, F>(engine: &DetEngine, make_target: &F, args: &[String]) -> ExitCode
where
    T: Target,
    F: Fn(bool) -> T,
{
    let mut path: Option<&String> = None;
    let mut property: Option<String> = None;
    let mut runs = DEFAULT_SHRINK_RUNS;
    let mut out: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--property" => {
                i += 1;
                property = args.get(i).cloned();
            }
            "--runs" => {
                i += 1;
                runs = args.get(i).and_then(|s| s.parse().ok()).unwrap_or(runs);
            }
            "--out" => {
                i += 1;
                out = args.get(i).map(PathBuf::from);
            }
            flag if flag.starts_with("--") => {
                eprintln!("unknown flag: {flag}");
                return ExitCode::from(2);
            }
            _ => path = Some(&args[i]),
        }
        i += 1;
    }
    let Some(path) = path else {
        eprintln!("shrink requires a <recipe.json> path");
        return ExitCode::from(2);
    };
    let recipe = match read_recipe(Path::new(path)) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };
    let target = make_target(faults_enabled(&recipe));
    let report = match shrink(engine, &target, &recipe, property.as_deref(), runs) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("shrink error: {e}");
            return ExitCode::FAILURE;
        }
    };
    println!(
        "shrunk {} from {} choices over {} ticks to {} choices over {} ticks in {} runs",
        report.violation.property,
        report.original_choices,
        report.original_steps,
        report.recipe.choices.as_ref().map_or(0, Vec::len),
        report.recipe.total_steps,
        report.runs
    );
    for line in &report.trace {
        println!("  {line}");
    }
    println!(
        "\n[step {}] {}: {}",
        report.violation.step, report.violation.property, report.violation.detail
    );
    let out = out.unwrap_or_else(|| Path::new(path).with_extension("shrunk.json"));
    match write_recipe(&out, &report.recipe) {
        Ok(()) => {
            println!("saved shrunk recipe to {}", out.display());
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

fn read_recipe(path: &Path) -> Result<ReplayRecipe, String> {
    let raw = std::fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    serde_json::from_str(&raw).map_err(|e| format!("invalid recipe {}: {e}", path.display()))
}

fn write_recipe(path: &Path, recipe: &ReplayRecipe) -> Result<(), String> {
    let json = serde_json::to_string_pretty(recipe).map_err(|e| e.to_string())?;
    std::fs::write(path, json).map_err(|e| format!("write {}: {e}", path.display()))
}

/// Reports whether `recipe` ran with VM faults, which the harness's target
/// should match.
fn faults_enabled(recipe: &ReplayRecipe) -> bool {
    recipe.sim.faults != VmFaultConfig::none()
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
    let recipe = match read_recipe(Path::new(path)) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };
    match Universe::replay(
        engine.clone(),
        make_target(faults_enabled(&recipe)),
        &recipe,
    ) {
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
