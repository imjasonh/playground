//! `uatu exec`: runs a WASI program, such as a Go or Rust test binary, many
//! times in the simulator, and shrinks the first failing run.
//!
//! The program draws values with `uatu.draw` and reports properties with
//! `uatu.assert`, usually through the Go SDK in `uatu/go` or the Rust SDK
//! in `uatu/rust`. Each run is one operation of a fresh universe with a new
//! seed, so each run of the program sees different draws, a different
//! `random_get` stream, and a different start time. A run fails when the
//! program fails an `always` assertion, exits nonzero, or a Go test prints
//! `--- FAIL`. uatu then shrinks the run's choices toward zero and prints
//! the shrunk run's output, so the draws the program logged are the
//! smaller ones.
//!
//! `go test -exec 'uatu exec'` runs a test binary as
//! `uatu exec pkg.test -test.paniconexit0 -test.timeout=10m0s ...` in the
//! package's directory. For a Go test binary, uatu lists the tests and runs
//! each one on its own, so that one test's draws don't change another's.
//! It skips examples, which need a temporary file that the WASI shim can't
//! provide, and benchmarks, which can't time anything because the guest's
//! clock stands still during a run. It stops searching a test once 90% of
//! `-test.timeout` has passed.
//!
//! Cargo runs a `wasm32-wasip1` test binary as `uatu exec test.wasm
//! [args...]` in the package's directory when `uatu exec` is the target's
//! runner. For a binary built with libtest, uatu lists the tests that the
//! arguments select and runs each one on its own with `--exact
//! --nocapture`, keeping `--ignored` and `--include-ignored`.
//!
//! Environment variables:
//!
//! - `UATU_RUNS`: runs for each test (default 100). A test that draws
//!   nothing runs once.
//! - `UATU_SEED`: the first run's seed (default random). Run `i` uses the
//!   seed plus `i`.
//! - `UATU_SEEDS`: a campaign's seeds, `a..b` (`b` excluded) or `a..=b`
//!   (`b` included), in place of `UATU_SEED` and `UATU_RUNS`. A campaign
//!   runs each test once for each seed and keeps going past failures. It
//!   shrinks the first 10 failing runs of each property, groups the ones
//!   that shrink to the same choices, and saves one recipe for each group.
//!   It then prints one summary for each test: the runs, each property's
//!   failures with the seeds that hit each distinct one, and how many runs
//!   each `sometimes` held in. A test fails if any run failed, a saved
//!   recipe still fails, or a `sometimes` never held.
//! - `UATU_FUEL`: Wasm fuel for one run of the program (default 1e11,
//!   about half a minute). A run that uses it all fails as a hang.
//! - `UATU_SHRINK_RUNS`: replays the shrinker may spend (default 300).
//!   Each replay may make 10 times the failing run's draws and use 10
//!   times its fuel, or 1000 draws and 1e9 fuel if more. A replay that
//!   passes either limit counts as not failing, and uatu reports how many
//!   did, since a generator that loops on draws is the usual cause.
//! - `UATU_DB`: the failure database, a directory of recipes (default
//!   `uatu` in the temporary directory). uatu writes the recipe of each
//!   failing run there, one file for each distinct shrunk failure. When
//!   the variable is set, uatu first replays the recipes there for the
//!   same program and test, and a test whose saved recipe still fails
//!   fails without a search. A campaign reports such recipes and searches
//!   anyway.
//! - `UATU_REPLAY`: a recipe to replay instead of searching. The replay
//!   uses the arguments and environment the recipe saved.
//! - `UATU_GUEST_ENV`: a comma-separated list of variable names to copy
//!   into the program's environment, which is otherwise empty. A name that
//!   isn't set is left out. Every run gets them, including the one that
//!   lists the tests, and recipes save them, so a replay sees the values
//!   of the run it replays, not the values set when it replays.
//! - `UATU_EXPORT`: a directory. With `UATU_REPLAY`, uatu writes the values
//!   the program's draws returned in the replay to `<recipe>.choices` there,
//!   one per line. For a libtest test, it also writes `<recipe>.rs`, a
//!   `#[test]` that runs the test natively under `uatu::replay` with those
//!   values, so the failure becomes a regression test that plain `cargo
//!   test` runs. The SDKs also read the file from `UATU_CHOICES`.
//!
//! A relative path in `UATU_DB`, `UATU_REPLAY`, or `UATU_EXPORT` is
//! resolved from the package's directory, where `go test` and `cargo test`
//! run the binary.

use crate::command::{failure_detail, CommandTarget, Mode};
use crate::db;
use crate::properties::{PropertyLedger, Violation};
use crate::rng::{fnv, FNV_OFFSET};
use crate::shrink::shrink;
use crate::sim::{ReplayRecipe, ScheduleConfig, SimConfig, Universe};
use crate::target::VmFaultConfig;
use crate::vm::{CommandOutput, DetEngine};
use std::collections::BTreeMap;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const DEFAULT_RUNS: u64 = 100;
const DEFAULT_FUEL: u64 = 100_000_000_000;
const DEFAULT_SHRINK_RUNS: usize = 300;

struct Settings {
    runs: u64,
    seed: u64,
    fuel: u64,
    shrink_runs: usize,
    db: Option<PathBuf>,
    replay: Option<PathBuf>,
    /// The guest's environment, as `NAME=VALUE` entries.
    env: Vec<String>,
    /// A campaign's seeds, from `UATU_SEEDS`.
    seeds: Option<Range<u64>>,
    export: Option<PathBuf>,
}

/// Parses `a..b` (`b` excluded) or `a..=b` (`b` included).
fn parse_seeds(v: &str) -> Result<Range<u64>, String> {
    let err = || format!("UATU_SEEDS={v} is not a range such as 0..1000 or 0..=999");
    let (start, end) = if let Some((a, b)) = v.split_once("..=") {
        let b: u64 = b.trim().parse().map_err(|_| err())?;
        (a, b.checked_add(1).ok_or_else(err)?)
    } else if let Some((a, b)) = v.split_once("..") {
        (a, b.trim().parse().map_err(|_| err())?)
    } else {
        return Err(err());
    };
    let start: u64 = start.trim().parse().map_err(|_| err())?;
    if end <= start {
        return Err(format!("UATU_SEEDS={v} holds no seeds"));
    }
    Ok(start..end)
}

/// Reads the variables that `spec`, a comma-separated list of names,
/// names, as `NAME=VALUE` entries. A name that isn't set is left out.
fn guest_env(
    spec: &str,
    lookup: impl Fn(&str) -> Option<std::ffi::OsString>,
) -> Result<Vec<String>, String> {
    let mut env = Vec::new();
    for name in spec.split(',').map(str::trim).filter(|n| !n.is_empty()) {
        if name.contains('=') {
            return Err(format!("UATU_GUEST_ENV: {name:?} is not a variable name"));
        }
        let Some(value) = lookup(name) else { continue };
        let value = value
            .into_string()
            .map_err(|_| format!("UATU_GUEST_ENV: the value of {name} is not UTF-8"))?;
        env.push(format!("{name}={value}"));
    }
    Ok(env)
}

/// The largest whole number that an `f64` holds below `u64::MAX`.
const MAX_F64_U64: f64 = 18_446_744_073_709_549_568.0;

/// Reads a whole number from `name`, written as digits or as `4e9`.
fn env_num(name: &str) -> Result<Option<u64>, String> {
    let Some(v) = std::env::var(name).ok().filter(|v| !v.is_empty()) else {
        return Ok(None);
    };
    v.parse::<u64>()
        .ok()
        .or_else(|| {
            v.parse::<f64>()
                .ok()
                .filter(|f| (0.0..=MAX_F64_U64).contains(f) && f.fract() == 0.0)
                .map(|f| f as u64)
        })
        .map(Some)
        .ok_or_else(|| format!("{name}={v} is not a whole number"))
}

impl Settings {
    fn from_env() -> Result<Self, String> {
        let seeds = match std::env::var("UATU_SEEDS").ok().filter(|v| !v.is_empty()) {
            Some(v) => {
                if env_num("UATU_SEED")?.is_some() || env_num("UATU_RUNS")?.is_some() {
                    return Err("set UATU_SEEDS, or UATU_SEED and UATU_RUNS, not both".into());
                }
                Some(parse_seeds(&v)?)
            }
            None => None,
        };
        let seed = match env_num("UATU_SEED")? {
            Some(s) => s,
            None => {
                let nanos = SystemTime::now()
                    .duration_since(UNIX_EPOCH)
                    .map(|d| d.as_nanos() as u64)
                    .unwrap_or(0);
                fnv(FNV_OFFSET, &nanos.to_le_bytes()) & 0xffff_ffff
            }
        };
        Ok(Self {
            runs: env_num("UATU_RUNS")?.unwrap_or(DEFAULT_RUNS).max(1),
            seed,
            fuel: env_num("UATU_FUEL")?.unwrap_or(DEFAULT_FUEL),
            shrink_runs: env_num("UATU_SHRINK_RUNS")?.map_or(DEFAULT_SHRINK_RUNS, |n| n as usize),
            db: std::env::var_os("UATU_DB")
                .filter(|d| !d.is_empty())
                .map(|d| absolute(PathBuf::from(d))),
            replay: std::env::var_os("UATU_REPLAY")
                .filter(|p| !p.is_empty())
                .map(|p| absolute(PathBuf::from(p))),
            env: guest_env(
                &std::env::var("UATU_GUEST_ENV").unwrap_or_default(),
                |name| std::env::var_os(name),
            )?,
            seeds,
            export: std::env::var_os("UATU_EXPORT")
                .filter(|p| !p.is_empty())
                .map(|p| absolute(PathBuf::from(p))),
        })
    }

    fn save_dir(&self) -> PathBuf {
        self.db
            .clone()
            .unwrap_or_else(|| std::env::temp_dir().join("uatu"))
    }

    fn sim(&self) -> SimConfig {
        SimConfig {
            max_concurrent: 1,
            warm_pool: 0,
            faults: VmFaultConfig::none(),
            schedule: ScheduleConfig {
                spawn_permille: 1000,
                poll_fuel: self.fuel,
                ..ScheduleConfig::default()
            },
        }
    }
}

/// `path` made absolute, so that a printed path works from any directory.
fn absolute(path: PathBuf) -> PathBuf {
    std::path::absolute(&path).unwrap_or(path)
}

/// Parses a Go duration such as `10m0s` or `1h30m`. Returns `None` for a
/// zero duration, which means no timeout.
fn go_duration(s: &str) -> Option<Duration> {
    let mut total = 0f64;
    let mut rest = s;
    while !rest.is_empty() {
        let num_len = rest
            .find(|c: char| !c.is_ascii_digit() && c != '.')
            .unwrap_or(rest.len());
        let n: f64 = rest[..num_len].parse().ok()?;
        rest = &rest[num_len..];
        let unit_len = rest
            .find(|c: char| c.is_ascii_digit() || c == '.')
            .unwrap_or(rest.len());
        let secs = match &rest[..unit_len] {
            "h" => 3600.0,
            "m" => 60.0,
            "s" => 1.0,
            "ms" => 1e-3,
            "us" | "µs" => 1e-6,
            "ns" => 1e-9,
            _ => return None,
        };
        rest = &rest[unit_len..];
        total += n * secs;
    }
    (total > 0.0).then(|| Duration::from_secs_f64(total))
}

/// The test framework that built a program, which decides how uatu lists
/// and runs its tests.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Harness {
    /// A Go test binary, run by `go test -exec`.
    Go,
    /// A Rust test binary built with libtest, run by Cargo's target runner.
    Libtest,
    /// Any other program, run as a whole.
    Plain,
}

impl Harness {
    fn detect(raw: &[u8], args: &[String]) -> Self {
        if args.iter().any(|a| a.starts_with("-test.")) {
            Harness::Go
        } else if is_libtest(raw) {
            Harness::Libtest
        } else {
            Harness::Plain
        }
    }
}

/// Reports whether a module holds libtest's usage text. Cargo runs a test
/// binary with no arguments, so the module is the only sign of libtest.
fn is_libtest(raw: &[u8]) -> bool {
    const USAGE: &[u8] = b"Run ignored and not ignored tests";
    raw.windows(USAGE.len()).any(|w| w == USAGE)
}

/// The libtest flags that pick which tests run, to pass on when running
/// one test.
const LIBTEST_RUN_FLAGS: [&str; 2] = ["--ignored", "--include-ignored"];

/// The value of `-test.<name>` in `args`, in either `-x=v` or `-x v` form.
fn flag_value<'a>(args: &'a [String], name: &str) -> Option<&'a str> {
    let flag = format!("-test.{name}");
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if let Some(v) = a.strip_prefix(&flag).and_then(|r| r.strip_prefix('=')) {
            return Some(v);
        }
        if *a == flag {
            return it.next().map(String::as_str);
        }
    }
    None
}

/// `args` with `-test.<name>` removed and `-test.<name>=value` added.
fn with_flag(args: &[String], name: &str, value: &str) -> Vec<String> {
    let mut out = without_flag(args, name);
    out.push(format!("-test.{name}={value}"));
    out
}

/// `args` with `-test.<name>` removed, in either `-x=v` or `-x v` form.
fn without_flag(args: &[String], name: &str) -> Vec<String> {
    let flag = format!("-test.{name}");
    let mut out = Vec::with_capacity(args.len());
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if *a == flag {
            it.next();
            continue;
        }
        if a.strip_prefix(&flag).is_some_and(|r| r.starts_with('=')) {
            continue;
        }
        out.push(a.clone());
    }
    out
}

/// Reports whether boolean flag `-test.<name>` is set in `args`.
fn bool_flag(args: &[String], name: &str) -> bool {
    let flag = format!("-test.{name}");
    args.iter()
        .any(|a| *a == flag || a.strip_prefix(&flag) == Some("=true"))
}

/// Quotes `s` for a POSIX shell when it needs it.
fn sh_quote(s: &str) -> String {
    if !s.is_empty()
        && s.chars()
            .all(|c| c.is_ascii_alphanumeric() || "-_./=:,+@%".contains(c))
    {
        s.to_string()
    } else {
        format!("'{}'", s.replace('\'', r"'\''"))
    }
}

/// Escapes regular expression metacharacters in a Go test name.
fn quote_meta(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    for c in name.chars() {
        if r"\.+*?()|[]{}^$".contains(c) {
            out.push('\\');
        }
        out.push(c);
    }
    out
}

struct Runner {
    compiled: DetEngine,
    /// The program's file name, which is its `argv[0]`.
    program: String,
    /// The program's absolute path.
    wasm: PathBuf,
    harness: Harness,
    settings: Settings,
    /// When to stop searching for failures, from `-test.timeout`.
    deadline: Option<Instant>,
}

/// A failing run after shrinking.
struct Shrunk {
    recipe: ReplayRecipe,
    violation: Violation,
    output: Option<CommandOutput>,
}

/// The failures of one property in a campaign.
#[derive(Default)]
struct PropertyFailures {
    /// Distinct shrunk failures, each with its saved recipe and the seeds
    /// whose runs shrank to it.
    distinct: Vec<(Shrunk, PathBuf, Vec<u64>)>,
    /// Seeds of failing runs past [`CAMPAIGN_SHRINKS`], or past the
    /// deadline, which weren't shrunk.
    unshrunk: Vec<u64>,
}

impl PropertyFailures {
    fn shrunk_runs(&self) -> usize {
        self.distinct.iter().map(|(_, _, s)| s.len()).sum()
    }

    fn runs(&self) -> usize {
        self.shrunk_runs() + self.unshrunk.len()
    }
}

/// The most failing runs of one property that a campaign shrinks for each
/// test. Shrinking costs up to `UATU_SHRINK_RUNS` replays, and runs of the
/// same property usually shrink to a few distinct failures.
const CAMPAIGN_SHRINKS: usize = 10;

/// Lists `seeds`, eliding all but the first few.
fn seed_list(seeds: &[u64]) -> String {
    const SHOWN: usize = 8;
    let mut s = seeds
        .iter()
        .take(SHOWN)
        .map(u64::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    if seeds.len() > SHOWN {
        s += &format!(" and {} more", seeds.len() - SHOWN);
    }
    s
}

/// One finished universe.
struct RunResult {
    universe: Universe<CommandTarget>,
    /// Why the run failed, if it did.
    failure: Option<Violation>,
}

impl Runner {
    fn argv(&self, args: &[String]) -> Vec<String> {
        let mut argv = vec![self.program.clone()];
        argv.extend_from_slice(args);
        argv
    }

    /// An engine that runs the program with `args` and the environment
    /// from `UATU_GUEST_ENV`.
    fn engine(&self, args: &[String]) -> DetEngine {
        self.engine_with_env(args, &self.settings.env)
    }

    fn engine_with_env(&self, args: &[String], env: &[String]) -> DetEngine {
        self.compiled
            .clone()
            .with_args(&self.argv(args))
            .with_env(env)
    }

    fn judge(universe: Universe<CommandTarget>) -> RunResult {
        let failure = universe.ledger.violations.first().cloned().or_else(|| {
            universe.target.last.is_none().then(|| Violation {
                property: "program_finishes".to_string(),
                step: universe.step,
                detail: format!(
                    "the program did not finish; it ran out of fuel or trapped. \
                     Raise UATU_FUEL to give it more. Trace: {}",
                    universe.trace.join(" | ")
                ),
            })
        });
        RunResult { universe, failure }
    }

    fn run_seed(&self, engine: &DetEngine, seed: u64) -> Result<RunResult, String> {
        let mut u = Universe::new(
            engine.clone(),
            CommandTarget::new(Mode::Exec),
            seed,
            self.settings.sim(),
        )?;
        u.tick()?;
        Ok(Self::judge(u))
    }

    /// Prints a run's output. For one Go test of several, drops the
    /// binary's closing `PASS` or `FAIL` line, and drops the test's own
    /// `--- PASS` line when uatu fails it. For one libtest test, drops the
    /// output of a passing test, as libtest's capture does, and libtest's
    /// own lines around a failing one, since uatu prints its own.
    fn print_output(&self, out: Option<&CommandOutput>, test: Option<&str>, failed: bool) {
        let Some(out) = out else { return };
        let mut stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        let mut stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        match (self.harness, test) {
            (Harness::Go, Some(t)) => {
                if let Some(s) = stdout
                    .strip_suffix("PASS\n")
                    .or_else(|| stdout.strip_suffix("FAIL\n"))
                {
                    stdout = s.to_string();
                }
                if failed {
                    let pass = format!("--- PASS: {t} ");
                    stdout = stdout
                        .split_inclusive('\n')
                        .filter(|l| !l.starts_with(&pass))
                        .collect();
                }
            }
            (Harness::Libtest, Some(_)) if !failed => {
                stdout.clear();
                stderr.clear();
            }
            (Harness::Libtest, Some(t)) => {
                let name = format!("test {t} ... ");
                stdout = stdout
                    .split_inclusive('\n')
                    .map(|l| l.strip_prefix(&name).unwrap_or(l))
                    .filter(|l| {
                        !l.trim().is_empty()
                            && !l.starts_with("running 1 test")
                            && !l.starts_with("test result: ")
                    })
                    .collect();
            }
            _ => {}
        }
        print!("{stdout}");
        eprint!("{stderr}");
    }

    fn replay_hint(&self, test: Option<&str>, path: &Path, export: Option<&str>) -> String {
        let me = std::env::args()
            .next()
            .unwrap_or_else(|| "uatu".to_string());
        let me = std::fs::canonicalize(&me)
            .map(|p| p.display().to_string())
            .unwrap_or(me);
        let cwd = std::env::current_dir()
            .map(|d| format!("cd {} && ", sh_quote(&d.display().to_string())))
            .unwrap_or_default();
        let mut replay = format!("UATU_REPLAY={}", sh_quote(&path.display().to_string()));
        if let Some(dir) = export {
            replay = format!("UATU_EXPORT={} {replay}", sh_quote(dir));
        }
        if self.harness != Harness::Go {
            return format!(
                "{cwd}{replay} {} exec {}",
                sh_quote(&me),
                sh_quote(&self.wasm.display().to_string())
            );
        }
        let run = test
            .map(|t| format!(" -run {}", sh_quote(&format!("^{}$", quote_meta(t)))))
            .unwrap_or_default();
        format!(
            "{cwd}{replay} GOOS=wasip1 GOARCH=wasm go test -count=1 -exec {}{run} .",
            sh_quote(&format!("{me} exec")),
        )
    }

    /// Searches seeds for a failing run of the program with `args`, and
    /// shrinks the first one it finds. Returns the first run's output when
    /// every run passed, and `None` when one failed.
    fn search(&self, test: Option<&str>, args: &[String]) -> Result<Option<CommandOutput>, String> {
        if let Some(seeds) = &self.settings.seeds {
            return self.campaign(test, args, seeds.clone());
        }
        if !self.replay_saved(test)? {
            return Ok(None);
        }
        let engine = self.engine(args);
        let label = test.unwrap_or(&self.program);
        let mut sometimes = PropertyLedger::default();
        let mut first: Option<CommandOutput> = None;
        let mut runs = 0;
        let mut out_of_time = false;
        for i in 0..self.settings.runs {
            let seed = self.settings.seed.wrapping_add(i);
            let RunResult { universe, failure } = self.run_seed(&engine, seed)?;
            runs += 1;
            if let Some(v) = failure {
                return self
                    .report_failure(test, args, universe, v, seed, runs)
                    .map(|()| None);
            }
            sometimes.merge_from(&universe.ledger);
            if first.is_none() {
                first = universe.target.last.clone();
            }
            if universe.guest_draws == 0 {
                break;
            }
            if self.deadline.is_some_and(|d| Instant::now() >= d) {
                out_of_time = runs < self.settings.runs;
                break;
            }
        }
        let never: Vec<&String> = sometimes
            .sometimes
            .iter()
            .filter(|(_, &n)| n == 0)
            .map(|(name, _)| name)
            .collect();
        self.print_output(first.as_ref(), test, !never.is_empty());
        if out_of_time {
            eprintln!("uatu: {label}: stopped after {runs} runs to leave time in -test.timeout");
        }
        if !never.is_empty() {
            eprintln!(
                "uatu: {label}: sometimes never held in {runs} runs (seeds {}..={}): {}",
                self.settings.seed,
                self.settings.seed.wrapping_add(runs - 1),
                never
                    .iter()
                    .map(|s| s.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            if test.is_some() && self.harness == Harness::Go {
                println!("--- FAIL: {label}");
            }
            return Ok(None);
        }
        eprintln!(
            "uatu: {label}: {runs} runs passed (seeds {}..={})",
            self.settings.seed,
            self.settings.seed.wrapping_add(runs - 1)
        );
        Ok(first)
    }

    /// Runs the program once for each seed in `seeds`, past failures, and
    /// prints one summary. Returns the first passing run's output when
    /// nothing failed and every `sometimes` held, and `None` otherwise.
    fn campaign(
        &self,
        test: Option<&str>,
        args: &[String],
        seeds: Range<u64>,
    ) -> Result<Option<CommandOutput>, String> {
        let label = test.unwrap_or(&self.program);
        let saved = self.saved_failures(test, false)?;
        let engine = self.engine(args);
        let dir = self.settings.save_dir();
        let mut failures: BTreeMap<String, PropertyFailures> = BTreeMap::new();
        let mut held: BTreeMap<String, u64> = BTreeMap::new();
        let mut first: Option<CommandOutput> = None;
        let mut runs = 0u64;
        let mut out_of_time = false;
        for seed in seeds.clone() {
            let RunResult { universe, failure } = self.run_seed(&engine, seed)?;
            runs += 1;
            for (name, &n) in &universe.ledger.sometimes {
                *held.entry(name.clone()).or_insert(0) += u64::from(n > 0);
            }
            let draws = universe.guest_draws;
            match failure {
                Some(v) => {
                    let f = failures.entry(v.property.clone()).or_default();
                    let late = self.deadline.is_some_and(|d| Instant::now() >= d);
                    if late || f.shrunk_runs() >= CAMPAIGN_SHRINKS {
                        f.unshrunk.push(seed);
                    } else {
                        // Save as soon as a failure shrinks, so a campaign
                        // that go test kills still leaves its recipes.
                        let shrunk = self.shrink_failure(test, args, universe, v)?;
                        let path = db::save(&dir, &shrunk.violation.property, &shrunk.recipe)?;
                        match f.distinct.iter_mut().find(|(_, p, _)| *p == path) {
                            Some((_, _, s)) => s.push(seed),
                            None => f.distinct.push((shrunk, path, vec![seed])),
                        }
                    }
                }
                None if first.is_none() => first = universe.target.last.clone(),
                None => {}
            }
            if draws == 0 {
                break;
            }
            if self.deadline.is_some_and(|d| Instant::now() >= d) {
                out_of_time = runs < seeds.end - seeds.start;
                break;
            }
        }

        let failed_runs: usize = failures.values().map(PropertyFailures::runs).sum();
        let never: Vec<&String> = held
            .iter()
            .filter(|(_, &n)| n == 0)
            .map(|(name, _)| name)
            .collect();
        let ok = saved == 0 && failed_runs == 0 && never.is_empty();
        if failed_runs == 0 {
            self.print_output(first.as_ref(), test, !ok);
        }
        for f in failures.values() {
            for (shrunk, _, _) in &f.distinct {
                self.print_output(shrunk.output.as_ref(), test, true);
            }
        }
        if out_of_time {
            eprintln!("uatu: {label}: stopped after {runs} runs to leave time in -test.timeout");
        }
        eprintln!(
            "uatu: {label}: {runs} runs (seeds {}..{}), {failed_runs} failed",
            seeds.start,
            seeds.start + runs
        );
        for (property, f) in &failures {
            eprintln!(
                "uatu: {label}: {property} failed in {} runs, {} distinct after shrinking",
                f.runs(),
                f.distinct.len()
            );
            for (i, (shrunk, path, hit)) in f.distinct.iter().enumerate() {
                eprintln!(
                    "uatu:   {}. seeds {}: {}",
                    i + 1,
                    seed_list(hit),
                    shrunk.violation.detail
                );
                eprintln!("uatu:      recipe: {}", path.display());
                eprintln!("uatu:      replay: {}", self.replay_hint(test, path, None));
            }
            if !f.unshrunk.is_empty() {
                eprintln!(
                    "uatu:   not shrunk, past the first {CAMPAIGN_SHRINKS} or the deadline: seeds {}",
                    seed_list(&f.unshrunk)
                );
            }
        }
        for (name, n) in &held {
            if *n == 0 {
                eprintln!("uatu: {label}: sometimes {name} never held in {runs} runs");
            } else {
                eprintln!("uatu: {label}: sometimes {name} held in {n} of {runs} runs");
            }
        }
        if saved > 0 {
            eprintln!("uatu: {label}: {saved} saved recipes still fail");
        }
        if !ok && failed_runs == 0 && test.is_some() && self.harness == Harness::Go {
            println!("--- FAIL: {label}");
        }
        Ok(if ok { first } else { None })
    }

    fn report_failure(
        &self,
        test: Option<&str>,
        args: &[String],
        universe: Universe<CommandTarget>,
        violation: Violation,
        seed: u64,
        runs: u64,
    ) -> Result<(), String> {
        let label = test.unwrap_or(&self.program);
        eprintln!(
            "uatu: {label} failed {} on run {runs} (seed {seed}) after {} draws",
            violation.property, universe.guest_draws
        );
        let shrunk = self.shrink_failure(test, args, universe, violation)?;
        self.print_output(shrunk.output.as_ref(), test, true);
        let path = db::save(
            &self.settings.save_dir(),
            &shrunk.violation.property,
            &shrunk.recipe,
        )?;
        self.print_violation(test, &shrunk.violation, &path);
        Ok(())
    }

    /// Shrinks a failing run, when it finished and drew, and returns the
    /// recipe of the smallest failing run with its argv, env, and test set.
    fn shrink_failure(
        &self,
        test: Option<&str>,
        args: &[String],
        universe: Universe<CommandTarget>,
        violation: Violation,
    ) -> Result<Shrunk, String> {
        let engine = &self.engine(args);
        let finished = universe.target.last.is_some();
        let mut recipe = universe.recipe();
        let mut output = universe.target.last.clone();
        let mut violation = violation;
        if finished && universe.guest_draws > 0 {
            match shrink(
                engine,
                &CommandTarget::new(Mode::Exec),
                &recipe,
                Some(&violation.property),
                self.settings.shrink_runs,
            ) {
                Ok(report) => {
                    eprintln!(
                        "uatu: shrank {} choices to {} in {} replays; the shrunk run made {} draws",
                        report.original_choices,
                        report.recipe.choices.as_ref().map_or(0, Vec::len),
                        report.runs,
                        report.draws
                    );
                    for note in report.limit_notes() {
                        eprintln!("uatu: {}: {note}", test.unwrap_or(&self.program));
                    }
                    recipe = report.recipe;
                    violation = report.violation;
                    output =
                        Universe::replay(engine.clone(), CommandTarget::new(Mode::Exec), &recipe)?
                            .target
                            .last;
                }
                Err(e) => {
                    eprintln!("uatu: shrinking failed: {e}");
                    recipe.choices = Some(universe.choices.record().to_vec());
                }
            }
        } else {
            recipe.choices = Some(universe.choices.record().to_vec());
        }
        recipe.argv = Some(self.argv(args));
        recipe.env = self.settings.env.clone();
        recipe.test = test.map(str::to_string);
        Ok(Shrunk {
            recipe,
            violation,
            output,
        })
    }

    fn print_violation(&self, test: Option<&str>, violation: &Violation, path: &Path) {
        eprintln!("uatu: {}: {}", violation.property, violation.detail);
        eprintln!("uatu: recipe: {}", path.display());
        eprintln!("uatu: replay: {}", self.replay_hint(test, path, None));
        let dir = match self.harness {
            Harness::Go => "testdata/uatu",
            Harness::Libtest | Harness::Plain => "tests/uatu",
        };
        eprintln!(
            "uatu: export the draws for a native regression test: {}",
            self.replay_hint(test, path, Some(dir))
        );
    }

    /// Replays the recipes in `UATU_DB` that ran this program and `test`.
    /// Returns whether they all passed.
    fn replay_saved(&self, test: Option<&str>) -> Result<bool, String> {
        Ok(self.saved_failures(test, true)? == 0)
    }

    /// Replays the recipes in `UATU_DB` that ran this program and `test`,
    /// reports each that still fails, and returns how many did. Stops at
    /// the first when `stop_at_first` is set.
    fn saved_failures(&self, test: Option<&str>, stop_at_first: bool) -> Result<usize, String> {
        let Some(dir) = &self.settings.db else {
            return Ok(0);
        };
        let mut failures = 0;
        for (path, recipe) in db::load(dir)? {
            let Some(argv) = &recipe.argv else { continue };
            if argv.first() != Some(&self.program) || recipe.test.as_deref() != test {
                continue;
            }
            let args: Vec<String> = argv.iter().skip(1).cloned().collect();
            let result = Self::judge(Universe::replay(
                self.engine_with_env(&args, &recipe.env),
                CommandTarget::new(Mode::Exec),
                &recipe,
            )?);
            if let Some(v) = result.failure {
                eprintln!(
                    "uatu: {}: a saved recipe still fails {}",
                    test.unwrap_or(&self.program),
                    v.property
                );
                self.print_output(result.universe.target.last.as_ref(), test, true);
                self.print_violation(test, &v, &path);
                failures += 1;
                if stop_at_first {
                    break;
                }
            }
        }
        Ok(failures)
    }

    fn replay(&self, path: &Path, args: &[String]) -> Result<bool, String> {
        let text =
            std::fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
        let recipe: ReplayRecipe =
            serde_json::from_str(&text).map_err(|e| format!("parse {}: {e}", path.display()))?;
        let args = match (&recipe.argv, &recipe.test) {
            (Some(argv), _) => argv.iter().skip(1).cloned().collect(),
            (None, Some(t)) => with_flag(args, "run", &format!("^{}$", quote_meta(t))),
            (None, None) => args.to_vec(),
        };
        let engine = self.engine_with_env(&args, &recipe.env);
        let export = self.settings.export.is_some();
        let result = Self::judge(Universe::replay_with(
            engine,
            CommandTarget::new(Mode::Exec),
            &recipe,
            |u| {
                if export {
                    u.draw_log = Some(Vec::new());
                }
            },
            |_| false,
        )?);
        let out = result.universe.target.last.as_ref();
        self.print_output(out, None, false);
        if out.is_some_and(|o| {
            String::from_utf8_lossy(&o.stderr).contains("testing: warning: no tests to run")
                || String::from_utf8_lossy(&o.stdout).contains("\nrunning 0 tests\n")
        }) {
            return Err(format!(
                "{} ran no tests; was {} renamed?",
                path.display(),
                recipe.test.as_deref().unwrap_or("the test")
            ));
        }
        if let (Some(dir), Some(drawn)) = (&self.settings.export, &result.universe.draw_log) {
            self.export(dir, path, recipe.test.as_deref(), drawn)?;
        }
        match result.failure {
            Some(v) => {
                eprintln!("uatu: replay failed {}: {}", v.property, v.detail);
                Ok(false)
            }
            None => {
                eprintln!("uatu: replay passed");
                Ok(true)
            }
        }
    }

    /// Writes the values a replay of the recipe at `recipe` drew to `dir`,
    /// and for a libtest test, a test that replays them natively.
    fn export(
        &self,
        dir: &Path,
        recipe: &Path,
        test: Option<&str>,
        drawn: &[u64],
    ) -> Result<(), String> {
        std::fs::create_dir_all(dir).map_err(|e| format!("create {}: {e}", dir.display()))?;
        let stem = recipe
            .file_stem()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_else(|| "replay".to_string());
        let choices = dir.join(format!("{stem}.choices"));
        let name = recipe.file_name().map(|n| n.to_string_lossy().into_owned());
        let text = choices_text(test, name.as_deref().unwrap_or(&stem), drawn);
        std::fs::write(&choices, text).map_err(|e| format!("write {}: {e}", choices.display()))?;
        eprintln!("uatu: wrote {} draws to {}", drawn.len(), choices.display());
        let Some(test) = test.filter(|_| self.harness == Harness::Libtest) else {
            return Ok(());
        };
        let manifest = std::env::current_dir().unwrap_or_default();
        let from_manifest = |p: &Path| match p.strip_prefix(&manifest) {
            Ok(rel) => {
                let rel: Vec<String> = rel
                    .components()
                    .map(|c| c.as_os_str().to_string_lossy().into_owned())
                    .collect();
                format!(
                    "concat!(env!(\"CARGO_MANIFEST_DIR\"), {:?})",
                    format!("/{}", rel.join("/"))
                )
            }
            Err(_) => format!("{:?}", p.display().to_string()),
        };
        let stub = dir.join(format!("{stem}.rs"));
        let text = libtest_stub(test, &stem, &from_manifest(&choices), &from_manifest(&stub));
        std::fs::write(&stub, text).map_err(|e| format!("write {}: {e}", stub.display()))?;
        eprintln!(
            "uatu: wrote {}; include it in the module that defines {test}",
            stub.display()
        );
        Ok(())
    }

    /// Lists the Go tests, examples, and fuzz targets that `args` selects.
    /// Benchmarks are left out: they run only with `-test.bench`.
    fn list_tests(&self, args: &[String]) -> Result<Vec<String>, String> {
        let pattern = flag_value(args, "run").unwrap_or(".");
        let engine = self.engine(&[format!("-test.list={pattern}")]);
        let out = self
            .run_seed(&engine, self.settings.seed)?
            .universe
            .target
            .last
            .ok_or("listing the tests did not finish; raise UATU_FUEL")?;
        if out.exit_code != 0 {
            return Err(format!(
                "listing the tests failed: {}",
                failure_detail(&out)
            ));
        }
        Ok(String::from_utf8_lossy(&out.stdout)
            .lines()
            .map(str::trim)
            .filter(|l| l.starts_with("Test") || l.starts_with("Example") || l.starts_with("Fuzz"))
            .map(str::to_string)
            .collect())
    }

    /// Runs the program once and prints its output.
    fn run_once(&self, args: &[String]) -> Result<bool, String> {
        let result = self.run_seed(&self.engine(args), self.settings.seed)?;
        self.print_output(result.universe.target.last.as_ref(), None, false);
        if let Some(v) = &result.failure {
            eprintln!("uatu: {}: {}", v.property, v.detail);
        }
        Ok(result.failure.is_none())
    }

    fn go_test(&self, args: &[String]) -> Result<bool, String> {
        if flag_value(args, "list").is_some() {
            return self.run_once(args);
        }
        let pattern = flag_value(args, "run").unwrap_or("");
        if flag_value(args, "bench").is_some_and(|b| !b.is_empty()) {
            eprintln!("uatu: skipping benchmarks: the guest's clock stands still during a run");
        }
        let test_args = without_flag(args, "bench");
        let tests = if pattern.contains('/') {
            Vec::new()
        } else {
            self.list_tests(args)?
        };
        let mut ok = true;
        if tests.is_empty() {
            ok = self.search(None, &test_args)?.is_some();
        } else {
            for t in &tests {
                if t.starts_with("Example") {
                    println!("--- SKIP: {t} (uatu can't run examples)");
                    continue;
                }
                let run_args = with_flag(&test_args, "run", &format!("^{}$", quote_meta(t)));
                ok &= self.search(Some(t), &run_args)?.is_some();
                if !ok && bool_flag(args, "failfast") {
                    break;
                }
            }
        }
        if !tests.is_empty() {
            println!("{}", if ok { "PASS" } else { "FAIL" });
        }
        Ok(ok)
    }

    /// Lists the libtest tests that `args` selects. Benchmarks are left out.
    fn list_libtest(&self, args: &[String]) -> Result<Vec<String>, String> {
        let mut list_args = args.to_vec();
        list_args.push("--list".to_string());
        let out = self
            .run_seed(&self.engine(&list_args), self.settings.seed)?
            .universe
            .target
            .last
            .ok_or("listing the tests did not finish; raise UATU_FUEL")?;
        if out.exit_code != 0 {
            return Err(format!(
                "listing the tests failed: {}",
                failure_detail(&out)
            ));
        }
        Ok(String::from_utf8_lossy(&out.stdout)
            .lines()
            .filter_map(|l| l.strip_suffix(": test"))
            .map(str::to_string)
            .collect())
    }

    /// Runs each libtest test that `args` selects on its own, as `go_test`
    /// does for Go, and prints libtest's summary lines.
    fn libtest(&self, args: &[String]) -> Result<bool, String> {
        if args.iter().any(|a| a == "--list") {
            return self.run_once(args);
        }
        let tests = self.list_libtest(args)?;
        println!(
            "\nrunning {} test{}",
            tests.len(),
            if tests.len() == 1 { "" } else { "s" }
        );
        let mut failed = Vec::new();
        let mut ignored = 0;
        for t in &tests {
            let mut run_args = vec![t.clone(), "--exact".to_string(), "--nocapture".to_string()];
            run_args.extend(
                args.iter()
                    .filter(|a| LIBTEST_RUN_FLAGS.contains(&a.as_str()))
                    .cloned(),
            );
            match self.search(Some(t), &run_args)? {
                None => {
                    println!("test {t} ... FAILED");
                    failed.push(t);
                }
                Some(out) if String::from_utf8_lossy(&out.stdout).contains("; 1 ignored;") => {
                    println!("test {t} ... ignored");
                    ignored += 1;
                }
                Some(_) => println!("test {t} ... ok"),
            }
        }
        if !failed.is_empty() {
            println!("\nfailures:");
            for t in &failed {
                println!("    {t}");
            }
        }
        println!(
            "\ntest result: {}. {} passed; {} failed; {ignored} ignored\n",
            if failed.is_empty() { "ok" } else { "FAILED" },
            tests.len() - failed.len() - ignored,
            failed.len(),
        );
        Ok(failed.is_empty())
    }
}

/// The text of a `.choices` file: a comment naming the test and recipe,
/// then one drawn value per line.
fn choices_text(test: Option<&str>, recipe: &str, drawn: &[u64]) -> String {
    let mut text = match test {
        Some(t) => format!("# uatu draws of {t}, replayed from {recipe}\n"),
        None => format!("# uatu draws, replayed from {recipe}\n"),
    };
    for v in drawn {
        text.push_str(&v.to_string());
        text.push('\n');
    }
    text
}

/// A Rust test that replays `choices` natively through libtest test
/// `test`. The paths are Rust expressions for `include_str!` and
/// `include!`.
fn libtest_stub(test: &str, stem: &str, choices: &str, stub: &str) -> String {
    let func = test.rsplit("::").next().unwrap_or(test);
    let hash = stem.rsplit('-').next().unwrap_or(stem);
    let suffix: String = hash
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .take(8)
        .collect();
    format!(
        "// Replays the draws of a uatu failure of `{test}` natively. Include this\n\
         // file in the module that defines `{func}`:\n\
         //\n\
         //     include!({stub});\n\
         #[test]\n\
         fn {func}_uatu_{suffix}() -> impl std::process::Termination {{\n\
         \x20   uatu::replay(\n\
         \x20       &uatu::parse_choices(include_str!({choices})),\n\
         \x20       {func},\n\
         \x20   )\n\
         }}\n"
    )
}

/// Runs `uatu exec <wasm> [args...]`.
pub fn run(wasm: &Path, args: Vec<String>) -> ExitCode {
    let result = Settings::from_env().and_then(|settings| {
        let raw = std::fs::read(wasm).map_err(|e| format!("read {}: {e}", wasm.display()))?;
        let deadline = flag_value(&args, "timeout")
            .and_then(go_duration)
            .map(|t| Instant::now() + t.mul_f64(0.9));
        let runner = Runner {
            compiled: DetEngine::without_coverage(&raw)?,
            program: wasm
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_else(|| "guest".to_string()),
            wasm: absolute(wasm.to_path_buf()),
            harness: Harness::detect(&raw, &args),
            settings,
            deadline,
        };
        if let Some(path) = &runner.settings.replay {
            return runner.replay(path, &args);
        }
        match runner.harness {
            Harness::Go => runner.go_test(&args),
            Harness::Libtest => runner.libtest(&args),
            Harness::Plain => runner.search(None, &args).map(|o| o.is_some()),
        }
    });
    match result {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(e) => {
            eprintln!("uatu: {e}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rewrites_flags() {
        let args: Vec<String> = [
            "-test.paniconexit0",
            "-test.run=TestA",
            "-test.v",
            "-test.run",
            "X",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        assert_eq!(flag_value(&args, "run"), Some("TestA"));
        assert_eq!(
            with_flag(&args, "run", "^TestB$"),
            vec!["-test.paniconexit0", "-test.v", "-test.run=^TestB$"]
        );
        assert_eq!(Harness::detect(b"", &args), Harness::Go);
    }

    #[test]
    fn detects_libtest() {
        let raw = b"\0asm...Run ignored and not ignored tests...";
        assert_eq!(Harness::detect(raw, &[]), Harness::Libtest);
        assert_eq!(Harness::detect(b"\0asm", &[]), Harness::Plain);
    }

    #[test]
    fn reads_flags() {
        let args: Vec<String> = ["-test.failfast", "-test.bench=.", "-test.short=false"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        assert!(bool_flag(&args, "failfast"));
        assert!(!bool_flag(&args, "short"));
        assert_eq!(
            without_flag(&args, "bench"),
            vec!["-test.failfast", "-test.short=false"]
        );
    }

    #[test]
    fn parses_go_durations() {
        assert_eq!(go_duration("10m0s"), Some(Duration::from_secs(600)));
        assert_eq!(go_duration("1h30m"), Some(Duration::from_secs(5400)));
        assert_eq!(go_duration("1.5s"), Some(Duration::from_millis(1500)));
        assert_eq!(go_duration("0s"), None);
        assert_eq!(go_duration("ten"), None);
    }

    #[test]
    fn quotes_for_the_shell() {
        assert_eq!(sh_quote("/tmp/a.json"), "/tmp/a.json");
        assert_eq!(sh_quote("^TestA$"), "'^TestA$'");
        assert_eq!(sh_quote("it's"), r"'it'\''s'");
    }

    #[test]
    fn quotes_test_names() {
        assert_eq!(quote_meta("TestA"), "TestA");
        assert_eq!(quote_meta("Example_x.y"), r"Example_x\.y");
    }

    const WASI: &str = "wasi_snapshot_preview1";

    /// Draws a value below 1000, writes it to stdout as 4 little-endian
    /// bytes, and asserts `always` that it is below `limit` and that argc
    /// is 2. Imports `path_unlink_file` twice, as Go's binaries do.
    /// A program that draws a value below `bound` (0 for any `u64`),
    /// writes it, and asserts that it is below `limit` and that argc is 2.
    fn draw_wat(bound: i64, limit: i64) -> String {
        format!(
            r#"(module
  (import "uatu" "draw" (func $draw (param i64) (result i64)))
  (import "uatu" "assert" (func $assert (param i32 i32 i32 i32 i32 i32)))
  (import "{WASI}" "args_sizes_get" (func $args_sizes_get (param i32 i32) (result i32)))
  (import "{WASI}" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "{WASI}" "path_unlink_file" (func $unlink1 (param i32 i32 i32) (result i32)))
  (import "{WASI}" "path_unlink_file" (func $unlink2 (param i32 i32 i32) (result i32)))
  (memory (export "memory") 1)
  (data (i32.const 400) "below_limit")
  (data (i32.const 420) "argc_is_2")
  (func (export "_start")
    (local $v i64)
    (local.set $v (call $draw (i64.const {bound})))
    (i64.store (i32.const 200) (local.get $v))
    (i32.store (i32.const 0) (i32.const 200))
    (i32.store (i32.const 4) (i32.const 4))
    (drop (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))
    (call $assert (i32.const 0) (i32.const 400) (i32.const 11)
      (i64.lt_u (local.get $v) (i64.const {limit})) (i32.const 0) (i32.const 0))
    (drop (call $args_sizes_get (i32.const 300) (i32.const 304)))
    (call $assert (i32.const 0) (i32.const 420) (i32.const 9)
      (i32.eq (i32.load (i32.const 300)) (i32.const 2)) (i32.const 0) (i32.const 0))))"#
        )
    }

    /// A program that draws values below 1000 until one is nonzero, as a
    /// generator that filters its draws does, writes it, and asserts that
    /// it is below `limit`. Replayed with no choices left, it loops.
    fn rejection_wat(limit: i64) -> String {
        format!(
            r#"(module
  (import "uatu" "draw" (func $draw (param i64) (result i64)))
  (import "uatu" "assert" (func $assert (param i32 i32 i32 i32 i32 i32)))
  (import "{WASI}" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (memory (export "memory") 1)
  (data (i32.const 400) "below_limit")
  (func (export "_start")
    (local $v i64)
    (loop $again
      (local.set $v (call $draw (i64.const 1000)))
      (br_if $again (i64.eqz (local.get $v))))
    (i64.store (i32.const 200) (local.get $v))
    (i32.store (i32.const 0) (i32.const 200))
    (i32.store (i32.const 4) (i32.const 4))
    (drop (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))
    (call $assert (i32.const 0) (i32.const 400) (i32.const 11)
      (i64.lt_u (local.get $v) (i64.const {limit})) (i32.const 0) (i32.const 0))))"#
        )
    }

    /// A program that holds libtest's usage text, lists one test named `t`
    /// whatever its arguments, and asserts that a drawn `u64` is below
    /// `limit` read as unsigned, so a limit of -1 almost never fails.
    fn libtest_wat(limit: i64) -> String {
        format!(
            r#"(module
  (import "uatu" "draw" (func $draw (param i64) (result i64)))
  (import "uatu" "assert" (func $assert (param i32 i32 i32 i32 i32 i32)))
  (import "{WASI}" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (memory (export "memory") 1)
  (data (i32.const 400) "below_limit")
  (data (i32.const 500) "Run ignored and not ignored tests")
  (data (i32.const 600) "t: test\n")
  (func (export "_start")
    (i32.store (i32.const 0) (i32.const 600))
    (i32.store (i32.const 4) (i32.const 8))
    (drop (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))
    (call $assert (i32.const 0) (i32.const 400) (i32.const 11)
      (i64.lt_u (call $draw (i64.const 0)) (i64.const {limit})) (i32.const 0) (i32.const 0))))"#
        )
    }

    /// A program that writes its environment block to stdout, draws a
    /// value, and asserts that it is below 600 when the environment is not
    /// empty.
    fn env_wat() -> String {
        format!(
            r#"(module
  (import "uatu" "draw" (func $draw (param i64) (result i64)))
  (import "uatu" "assert" (func $assert (param i32 i32 i32 i32 i32 i32)))
  (import "{WASI}" "environ_sizes_get" (func $sizes (param i32 i32) (result i32)))
  (import "{WASI}" "environ_get" (func $get (param i32 i32) (result i32)))
  (import "{WASI}" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (memory (export "memory") 1)
  (data (i32.const 400) "below_limit")
  (func (export "_start")
    (drop (call $sizes (i32.const 100) (i32.const 104)))
    (drop (call $get (i32.const 1000) (i32.const 2000)))
    (i32.store (i32.const 0) (i32.const 2000))
    (i32.store (i32.const 4) (i32.load (i32.const 104)))
    (drop (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))
    (call $assert (i32.const 0) (i32.const 400) (i32.const 11)
      (i32.or (i32.eqz (i32.load (i32.const 100)))
        (i64.lt_u (call $draw (i64.const 0)) (i64.const 600)))
      (i32.const 0) (i32.const 0))))"#
        )
    }

    fn runner(wat_src: &str, db: PathBuf) -> Runner {
        let raw = wat::parse_str(wat_src).unwrap();
        Runner {
            compiled: DetEngine::without_coverage(&raw).unwrap(),
            program: "prog.wasm".to_string(),
            wasm: PathBuf::from("/tmp/prog.wasm"),
            harness: Harness::detect(&raw, &[]),
            settings: Settings {
                runs: 50,
                seed: 1,
                fuel: 1_000_000_000,
                shrink_runs: 300,
                db: Some(db),
                replay: None,
                env: Vec::new(),
                seeds: None,
                export: None,
            },
            deadline: None,
        }
    }

    fn drawn(out: &CommandOutput) -> u64 {
        u64::from(u32::from_le_bytes(out.stdout[..4].try_into().unwrap()))
    }

    #[test]
    fn exec_passes_a_program_whose_assertions_hold() {
        let dir = std::env::temp_dir().join(format!("uatu-exec-pass-{}", std::process::id()));
        let r = runner(&draw_wat(1000, 1000), dir.clone());
        assert!(r.search(None, &["-x".to_string()]).unwrap().is_some());
        assert!(
            r.search(None, &[]).unwrap().is_none(),
            "argc_is_2 fails without the argument"
        );
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn exec_shrinks_a_failing_draw_to_the_boundary() {
        let dir = std::env::temp_dir().join(format!("uatu-exec-shrink-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let r = runner(&draw_wat(0, 600), dir.clone());
        let args = ["-x".to_string()];
        assert!(r.search(None, &args).unwrap().is_none());

        let entries: Vec<PathBuf> = std::fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        assert_eq!(entries.len(), 1, "one recipe: {entries:?}");
        let recipe: ReplayRecipe =
            serde_json::from_str(&std::fs::read_to_string(&entries[0]).unwrap()).unwrap();
        assert_eq!(
            recipe.argv,
            Some(vec!["prog.wasm".to_string(), "-x".to_string()])
        );
        let result = Runner::judge(
            Universe::replay(r.engine(&args), CommandTarget::new(Mode::Exec), &recipe).unwrap(),
        );
        assert_eq!(result.failure.unwrap().property, "below_limit");
        assert_eq!(drawn(result.universe.target.last.as_ref().unwrap()), 600);
        assert!(!r.replay(&entries[0], &args).unwrap());
        assert!(
            !r.replay_saved(None).unwrap(),
            "the saved recipe still fails"
        );
        assert!(r.replay_saved(Some("TestOther")).unwrap());
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn parses_seed_ranges() {
        assert_eq!(parse_seeds("0..10"), Ok(0..10));
        assert_eq!(parse_seeds("5..=5"), Ok(5..6));
        assert!(parse_seeds("3..3").is_err());
        assert!(parse_seeds("7").is_err());
        assert!(parse_seeds("a..b").is_err());
        assert!(parse_seeds(&format!("0..={}", u64::MAX)).is_err());
    }

    /// A program that draws a value below 10 and reports `sometimes` that
    /// it is zero and that it is at least `big`.
    fn sometimes_wat(big: i64) -> String {
        format!(
            r#"(module
  (import "uatu" "draw" (func $draw (param i64) (result i64)))
  (import "uatu" "assert" (func $assert (param i32 i32 i32 i32 i32 i32)))
  (memory (export "memory") 1)
  (data (i32.const 400) "is_zero")
  (data (i32.const 420) "is_big")
  (func (export "_start")
    (local $v i64)
    (local.set $v (call $draw (i64.const 10)))
    (call $assert (i32.const 1) (i32.const 400) (i32.const 7)
      (i64.eqz (local.get $v)) (i32.const 0) (i32.const 0))
    (call $assert (i32.const 1) (i32.const 420) (i32.const 6)
      (i64.ge_u (local.get $v) (i64.const {big})) (i32.const 0) (i32.const 0))))"#
        )
    }

    #[test]
    fn campaign_groups_failures_that_shrink_alike() {
        let dir = std::env::temp_dir().join(format!("uatu-exec-campaign-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let mut r = runner(&draw_wat(0, 600), dir.clone());
        r.settings.seeds = Some(1..21);
        assert!(r.search(None, &["-x".to_string()]).unwrap().is_none());
        let saved = db::load(&dir).unwrap();
        assert_eq!(saved.len(), 1, "one recipe for one distinct failure");
        let recipe = &saved[0].1;
        let result = Runner::judge(
            Universe::replay(
                r.engine(&["-x".to_string()]),
                CommandTarget::new(Mode::Exec),
                recipe,
            )
            .unwrap(),
        );
        assert_eq!(drawn(result.universe.target.last.as_ref().unwrap()), 600);

        let mut r = runner(&draw_wat(1000, 1000), dir.join("pass"));
        r.settings.seeds = Some(0..20);
        assert!(r.search(None, &["-x".to_string()]).unwrap().is_some());
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn campaign_fails_a_sometimes_that_never_held() {
        let dir = std::env::temp_dir().join(format!("uatu-exec-sometimes-{}", std::process::id()));
        let mut r = runner(&sometimes_wat(5), dir.clone());
        r.settings.seeds = Some(0..50);
        assert!(r.search(None, &[]).unwrap().is_some());
        let mut r = runner(&sometimes_wat(10), dir.clone());
        r.settings.seeds = Some(0..50);
        assert!(r.search(None, &[]).unwrap().is_none());
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn reads_the_guest_env() {
        let lookup = |name: &str| match name {
            "A" => Some("1".into()),
            "B" => Some("x=y".into()),
            _ => None,
        };
        assert_eq!(
            guest_env(" A, MISSING,,B ", lookup).unwrap(),
            vec!["A=1", "B=x=y"]
        );
        assert!(guest_env("", lookup).unwrap().is_empty());
        assert!(guest_env("A=1", lookup).is_err());
    }

    #[test]
    fn exec_passes_the_guest_env_and_replays_it_from_the_recipe() {
        let dir = std::env::temp_dir().join(format!("uatu-exec-env-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);

        let plain = runner(&env_wat(), dir.join("plain"));
        let out = plain
            .search(None, &[])
            .unwrap()
            .expect("no env, no failure");
        assert!(out.stdout.is_empty(), "empty environment: {:?}", out.stdout);

        let mut r = runner(&env_wat(), dir.join("db"));
        r.settings.env = vec!["TRACE=1".to_string()];
        assert!(r.search(None, &[]).unwrap().is_none());
        let saved = db::load(&dir.join("db")).unwrap();
        assert_eq!(saved.len(), 1);
        let (path, recipe) = &saved[0];
        assert_eq!(recipe.env, vec!["TRACE=1"]);

        // A runner without the variable still replays the recipe with it.
        let bare = runner(&env_wat(), dir.join("db"));
        let u = Universe::replay(
            bare.engine_with_env(&[], &recipe.env),
            CommandTarget::new(Mode::Exec),
            recipe,
        )
        .unwrap();
        assert_eq!(u.target.last.as_ref().unwrap().stdout, b"TRACE=1\0");
        assert!(!bare.replay(path, &[]).unwrap());
        assert!(!bare.replay_saved(None).unwrap());

        // A recipe without `env` still loads, with an empty environment.
        let mut old: serde_json::Value = serde_json::to_value(recipe).unwrap();
        old.as_object_mut().unwrap().remove("env");
        let old: ReplayRecipe = serde_json::from_value(old).unwrap();
        assert!(old.env.is_empty());
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn exec_shrinks_a_generator_that_loops_on_draws() {
        let dir = std::env::temp_dir().join(format!("uatu-exec-loop-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let r = runner(&rejection_wat(600), dir.clone());
        assert!(r.search(None, &[]).unwrap().is_none());

        let entries: Vec<PathBuf> = std::fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        assert_eq!(entries.len(), 1, "one recipe: {entries:?}");
        let recipe: ReplayRecipe =
            serde_json::from_str(&std::fs::read_to_string(&entries[0]).unwrap()).unwrap();
        let u = Universe::replay(r.engine(&[]), CommandTarget::new(Mode::Exec), &recipe).unwrap();
        assert_eq!(drawn(u.target.last.as_ref().unwrap()), 600);
        assert_eq!(u.guest_draws, 1);

        let report = shrink(
            &r.engine(&[]),
            &CommandTarget::new(Mode::Exec),
            &recipe,
            Some("below_limit"),
            50,
        )
        .unwrap();
        assert!(report.draw_limit_hits > 0, "{report:?}");
        assert_eq!(report.draws, 1);
        let mut zeroed = recipe;
        zeroed.choices = Some(Vec::new());
        let looped = Universe::replay_limited(
            r.engine(&[]),
            CommandTarget::new(Mode::Exec),
            &zeroed,
            report.limits,
            |_| false,
        )
        .unwrap();
        assert_eq!(looped.limit_hit, Some(crate::sim::LimitHit::Draws));
        assert_eq!(looped.guest_draws, report.limits.draws.unwrap());
        assert!(looped.ledger.violations.is_empty());
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn exec_runs_each_libtest_test_on_its_own() {
        let dir = std::env::temp_dir().join(format!("uatu-exec-libtest-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let r = runner(&libtest_wat(-1), dir.clone());
        assert_eq!(r.harness, Harness::Libtest);
        assert_eq!(r.list_libtest(&[]).unwrap(), vec!["t"]);
        assert!(r.libtest(&["--ignored".to_string()]).unwrap());

        let r = runner(&libtest_wat(600), dir.clone());
        assert!(!r.libtest(&["--skip".to_string(), "u".to_string()]).unwrap());
        let entries: Vec<PathBuf> = std::fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        assert_eq!(entries.len(), 1, "one recipe: {entries:?}");
        let recipe: ReplayRecipe =
            serde_json::from_str(&std::fs::read_to_string(&entries[0]).unwrap()).unwrap();
        assert_eq!(
            recipe.argv.unwrap(),
            ["prog.wasm", "t", "--exact", "--nocapture"]
        );
        assert_eq!(recipe.test.as_deref(), Some("t"));

        let mut r = r;
        let export = dir.join("export");
        r.settings.export = Some(export.clone());
        assert!(!r.replay(&entries[0], &[]).unwrap());
        let stem = entries[0].file_stem().unwrap().to_string_lossy();
        let choices = std::fs::read_to_string(export.join(format!("{stem}.choices"))).unwrap();
        let values: Vec<&str> = choices.lines().filter(|l| !l.starts_with('#')).collect();
        assert_eq!(values, ["600"], "{choices}");
        let stub = std::fs::read_to_string(export.join(format!("{stem}.rs"))).unwrap();
        assert!(stub.contains("#[test]\nfn t_uatu_"), "{stub}");
        assert!(stub.contains("uatu::parse_choices(include_str!("), "{stub}");
        let _ = std::fs::remove_dir_all(dir);
    }
}
