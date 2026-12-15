//! The `soak` subcommand: forks many short branches, each with its own fault
//! seed, off long trunk runs of the soak-scale target, and runs jobs in
//! parallel child processes with `--jobs`.
//!
//! A trunk takes thousands of ticks to seed `main`, prepare a branch, and
//! copy 50,000 rows beside 20 writers, so independent runs from the start
//! would spend nearly all their ticks getting there. Instead, a trunk stops
//! every `--checkpoint` ticks, snapshots, and runs forks of `--fork-ticks`
//! ticks from the snapshot. Each fork draws its faults from a new salt.
//! Checkpoints taken while a deploy or a revert is in flight get
//! `--forks-per-checkpoint` forks, and the others a quarter as many.

use crate::soak::soak_r2_faults;
use crate::soak::soak_sim_config;
use crate::soak::SoakConfig;
use crate::soak::SOAK_ENV;
use crate::target::LtxVfsTarget;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::Command;
use std::process::ExitCode;
use std::time::Duration;
use std::time::Instant;
use uatu::db;
use uatu::properties::PropertyLedger;
use uatu::properties::Violation;
use uatu::sim::Universe;
use uatu::vm::DetEngine;

/// Flags of `soak`.
#[derive(Debug, Clone)]
pub struct SoakArgs {
    /// The root seed. Trunk `k` of a job runs from `seed + k * stride`.
    pub seed: u64,
    /// Seed distance between a job's trunks. Job `j` of `--jobs n` runs
    /// with seed `seed + j` and stride `n`, so no two jobs share a trunk.
    pub stride: u64,
    /// Forks to run across every job.
    pub forks: usize,
    /// Ticks in each trunk.
    pub trunk_ticks: u64,
    /// Ticks between a trunk's checkpoints.
    pub checkpoint: u64,
    /// Ticks in each fork.
    pub fork_ticks: u64,
    /// Forks from a checkpoint taken while a deploy or a revert is in flight.
    pub forks_per_checkpoint: usize,
    /// Child processes that run in parallel.
    pub jobs: usize,
    /// Where to save the recipe of each violation.
    pub db: Option<PathBuf>,
    /// Stops at the first violation.
    pub stop_first: bool,
}

impl Default for SoakArgs {
    fn default() -> Self {
        Self {
            seed: 1,
            stride: 1,
            forks: 1_000,
            trunk_ticks: 40_000,
            checkpoint: 1_000,
            fork_ticks: 300,
            forks_per_checkpoint: 20,
            jobs: 1,
            db: None,
            stop_first: false,
        }
    }
}

const USAGE: &str = "usage: ltx-vfs-uatu soak [--seed N] [--forks N] [--trunk-ticks N] \
[--checkpoint N] [--fork-ticks N] [--forks-per-checkpoint N] [--jobs N] [--db DIR] [--stop-first]";

impl SoakArgs {
    /// Parses the flags that follow `soak`.
    pub fn parse(args: &[String]) -> Result<Self, String> {
        let mut out = Self::default();
        let mut it = args.iter();
        while let Some(flag) = it.next() {
            if flag == "--stop-first" {
                out.stop_first = true;
                continue;
            }
            let value = it
                .next()
                .ok_or_else(|| format!("{flag} needs a value\n{USAGE}"))?;
            let bad = |e: std::num::ParseIntError| format!("{flag} {value}: {e}");
            match flag.as_str() {
                "--seed" => out.seed = value.parse().map_err(bad)?,
                "--stride" => out.stride = value.parse::<u64>().map_err(bad)?.max(1),
                "--forks" => out.forks = value.parse().map_err(bad)?,
                "--trunk-ticks" => out.trunk_ticks = value.parse::<u64>().map_err(bad)?.max(1),
                "--checkpoint" => out.checkpoint = value.parse::<u64>().map_err(bad)?.max(1),
                "--fork-ticks" => out.fork_ticks = value.parse::<u64>().map_err(bad)?.max(1),
                "--forks-per-checkpoint" => {
                    out.forks_per_checkpoint = value.parse::<usize>().map_err(bad)?.max(1)
                }
                "--jobs" => out.jobs = value.parse::<usize>().map_err(bad)?.max(1),
                "--db" => out.db = Some(PathBuf::from(value)),
                _ => return Err(format!("unknown flag {flag}\n{USAGE}")),
            }
        }
        Ok(out)
    }
}

/// What one job has seen so far.
#[derive(Default)]
struct Totals {
    always: BTreeMap<String, (u64, u64)>,
    sometimes: BTreeMap<String, u64>,
    violations: usize,
    reported: BTreeSet<String>,
    forks: usize,
    ticks: u64,
}

impl Totals {
    /// Adds what `ledger` recorded past `base`, the ledger it forked from.
    fn add_delta(&mut self, ledger: &PropertyLedger, base: Option<&PropertyLedger>) {
        for (name, (pass, fail)) in &ledger.always {
            let (bp, bf) = base
                .and_then(|b| b.always.get(name).copied())
                .unwrap_or_default();
            let e = self.always.entry(name.clone()).or_default();
            e.0 += pass - bp;
            e.1 += fail - bf;
        }
        for (name, hits) in &ledger.sometimes {
            let bh = base
                .and_then(|b| b.sometimes.get(name).copied())
                .unwrap_or_default();
            *self.sometimes.entry(name.clone()).or_default() += hits - bh;
        }
    }

    /// Prints each violation in `found`, and saves the recipe of the first
    /// one of each property to `db`.
    fn report(
        &mut self,
        found: Vec<Violation>,
        universe: &Universe<LtxVfsTarget>,
        db: Option<&PathBuf>,
    ) {
        for v in found {
            self.violations += 1;
            println!(
                "\nsoak: VIOLATION [{}] at step {}: {}",
                v.property, v.step, v.detail
            );
            if !self.reported.insert(v.property.clone()) {
                continue;
            }
            if let Some(dir) = db {
                match db::save(dir, &v.property, &universe.recipe()) {
                    Ok(p) => println!(
                        "saved to {}; replay with {SOAK_ENV}=1 cargo run --release -- replay {}",
                        p.display(),
                        p.display()
                    ),
                    Err(e) => eprintln!("{e}"),
                }
            }
        }
    }
}

/// Mixes a trunk seed, a checkpoint, and a fork index into a fork salt.
fn fork_salt(trunk_seed: u64, tick: u64, fork: usize) -> u64 {
    let mut z = trunk_seed
        ^ tick.wrapping_mul(0x9e37_79b9_7f4a_7c15)
        ^ (fork as u64).wrapping_mul(0xc2b2_ae3d_27d4_eb4f);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Runs `soak` with `args` against the guest in `engine`.
pub fn run_soak(engine: &DetEngine, args: &SoakArgs) -> ExitCode {
    if args.jobs > 1 {
        return run_jobs(args);
    }
    let start = Instant::now();
    let target = LtxVfsTarget::soak(soak_r2_faults(), SoakConfig::default());
    println!(
        "soak: seed={} forks={} trunk={} ticks, checkpoint every {} ticks, forks of {} ticks, \
         writers={} rows={}",
        args.seed,
        args.forks,
        args.trunk_ticks,
        args.checkpoint,
        args.fork_ticks,
        soak_sim_config().max_concurrent - 1,
        SoakConfig::default().rows,
    );

    let mut totals = Totals::default();
    let mut last_progress = Instant::now();
    let mut trunk_idx = 0u64;
    'trunks: while totals.forks < args.forks {
        let trunk_seed = args.seed.wrapping_add(trunk_idx.wrapping_mul(args.stride));
        trunk_idx += 1;
        let mut trunk = match Universe::new(
            engine.clone(),
            target.clone(),
            trunk_seed,
            soak_sim_config(),
        ) {
            Ok(u) => u,
            Err(e) => {
                eprintln!("soak: start trunk {trunk_seed}: {e}");
                return ExitCode::FAILURE;
            }
        };
        for tick in 1..=args.trunk_ticks {
            if let Err(e) = trunk.tick() {
                eprintln!("soak: trunk {trunk_seed} tick {tick}: {e}");
                return ExitCode::FAILURE;
            }
            totals.ticks += 1;
            let found = trunk.ledger.take_recent_violations();
            totals.report(found, &trunk, args.db.as_ref());
            if args.stop_first && totals.violations > 0 {
                break 'trunks;
            }
            if tick % args.checkpoint != 0 {
                continue;
            }

            let deploying = trunk
                .target
                .soak
                .as_ref()
                .is_some_and(|s| s.deploy_in_flight());
            let forks = if deploying {
                args.forks_per_checkpoint
            } else {
                (args.forks_per_checkpoint / 4).max(1)
            };
            let snap = trunk.snapshot();
            for i in 0..forks {
                if totals.forks >= args.forks {
                    break 'trunks;
                }
                let mut fork = match Universe::fork_from(
                    engine.clone(),
                    &snap,
                    fork_salt(trunk_seed, tick, i),
                ) {
                    Ok(u) => u,
                    Err(e) => {
                        eprintln!("soak: fork trunk {trunk_seed} at tick {tick}: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                for _ in 0..args.fork_ticks {
                    if let Err(e) = fork.tick() {
                        eprintln!("soak: fork of trunk {trunk_seed} at tick {tick}: {e}");
                        return ExitCode::FAILURE;
                    }
                    totals.ticks += 1;
                    let found = fork.ledger.take_recent_violations();
                    totals.report(found, &fork, args.db.as_ref());
                }
                totals.forks += 1;
                totals.add_delta(&fork.ledger, Some(&trunk.ledger));
                if args.stop_first && totals.violations > 0 {
                    break 'trunks;
                }
            }
            if last_progress.elapsed() >= Duration::from_secs(30) {
                last_progress = Instant::now();
                println!(
                    "soak: seed={} {}/{} forks, trunk {trunk_seed} at tick {tick}, {} ticks, \
                     {} violations, {:.0}s",
                    args.seed,
                    totals.forks,
                    args.forks,
                    totals.ticks,
                    totals.violations,
                    start.elapsed().as_secs_f64()
                );
            }
        }
        totals.add_delta(&trunk.ledger, None);
    }

    println!(
        "soak: seed={} done: {} forks off {trunk_idx} trunks, {} ticks, {} violations, {:.0}s",
        args.seed,
        totals.forks,
        totals.ticks,
        totals.violations,
        start.elapsed().as_secs_f64()
    );
    println!("\n=== Soak ALWAYS properties (seed {}) ===", args.seed);
    for (name, (pass, fail)) in &totals.always {
        let mark = if *fail == 0 { "PASS" } else { "FAIL" };
        println!("  [{mark}] {name:<40} pass={pass:<9} fail={fail}");
    }
    println!("\n=== Soak SOMETIMES properties (seed {}) ===", args.seed);
    for (name, hits) in &totals.sometimes {
        let mark = if *hits > 0 { "HIT " } else { "MISS" };
        println!("  [{mark}] {name:<40} hits={hits}");
    }
    if totals.violations > 0 || totals.always.values().any(|(_, fail)| *fail > 0) {
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}

/// Splits the forks across `args.jobs` child processes and waits for them.
fn run_jobs(args: &SoakArgs) -> ExitCode {
    let exe = match std::env::current_exe() {
        Ok(p) => p,
        Err(e) => {
            eprintln!("soak: find own executable: {e}");
            return ExitCode::FAILURE;
        }
    };
    let mut children = Vec::new();
    for job in 0..args.jobs {
        let forks = args.forks / args.jobs + usize::from(job < args.forks % args.jobs);
        let mut cmd = Command::new(&exe);
        cmd.arg("soak")
            .arg("--seed")
            .arg(args.seed.wrapping_add(job as u64).to_string())
            .arg("--stride")
            .arg(args.jobs.to_string())
            .arg("--forks")
            .arg(forks.to_string())
            .arg("--trunk-ticks")
            .arg(args.trunk_ticks.to_string())
            .arg("--checkpoint")
            .arg(args.checkpoint.to_string())
            .arg("--fork-ticks")
            .arg(args.fork_ticks.to_string())
            .arg("--forks-per-checkpoint")
            .arg(args.forks_per_checkpoint.to_string());
        if let Some(dir) = &args.db {
            cmd.arg("--db").arg(dir);
        }
        if args.stop_first {
            cmd.arg("--stop-first");
        }
        match cmd.spawn() {
            Ok(child) => children.push((job, forks, child)),
            Err(e) => {
                eprintln!("soak: start job {job}: {e}");
                return ExitCode::FAILURE;
            }
        }
    }
    let mut failed = 0;
    let mut total = 0;
    for (job, forks, mut child) in children {
        total += forks;
        match child.wait() {
            Ok(status) if status.success() => {}
            Ok(status) => {
                eprintln!("soak: job {job} exited with {status}");
                failed += 1;
            }
            Err(e) => {
                eprintln!("soak: wait for job {job}: {e}");
                failed += 1;
            }
        }
    }
    println!(
        "\nsoak: {} jobs ran {total} forks; {failed} jobs failed",
        args.jobs
    );
    if failed > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}
