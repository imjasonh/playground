//! `uatu exec`: runs a WASI program, such as a Go test binary, many times
//! in the simulator, and shrinks the first failing run.
//!
//! The program draws values with `uatu.draw` and reports properties with
//! `uatu.assert`, usually through the Go SDK in `uatu/go`. Each run is one
//! operation of a fresh universe with a new seed, so each run of the program
//! sees different draws, a different `random_get` stream, and a different
//! start time. A run fails when the program fails an `always` assertion,
//! exits nonzero, or a Go test prints `--- FAIL`. uatu then shrinks the
//! run's choices toward zero and prints the shrunk run's output, so the
//! draws the program logged are the smaller ones.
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
//! Environment variables:
//!
//! - `UATU_RUNS`: runs for each test (default 100). A test that draws
//!   nothing runs once.
//! - `UATU_SEED`: the first run's seed (default random). Run `i` uses the
//!   seed plus `i`.
//! - `UATU_FUEL`: Wasm fuel for one run of the program (default 1e11,
//!   about half a minute). A run that uses it all fails as a hang.
//! - `UATU_SHRINK_RUNS`: replays the shrinker may spend (default 300).
//! - `UATU_RECIPE_DIR`: where to write the recipes of failing runs
//!   (default the temporary directory).
//! - `UATU_REPLAY`: a recipe to replay instead of searching. The replay
//!   uses the arguments the recipe saved.
//!
//! A relative path in `UATU_RECIPE_DIR` or `UATU_REPLAY` is resolved from
//! the package's directory, where `go test` runs the binary.

use crate::choices::Choices;
use crate::properties::{PropertyLedger, Violation};
use crate::shrink::shrink;
use crate::sim::{ReplayRecipe, ScheduleConfig, SimConfig, Topology, Universe};
use crate::target::{OpCtx, ReqHandled, Target, VmFaultConfig};
use crate::vm::{CommandOutput, DetEngine};
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const DEFAULT_RUNS: u64 = 100;
const DEFAULT_FUEL: u64 = 100_000_000_000;
const DEFAULT_SHRINK_RUNS: usize = 300;

/// The property that a nonzero exit fails.
pub const EXIT_ZERO: &str = "exit_zero";

/// Lines of output kept in a violation's detail.
const DETAIL_LINES: usize = 12;

/// A [`Target`] whose one operation is a run of the program with empty
/// stdin.
#[derive(Debug, Clone, Default)]
pub struct ExecTarget {
    digest: u64,
    /// The output of the last run that finished.
    pub last: Option<CommandOutput>,
}

fn fnv(mut h: u64, bytes: &[u8]) -> u64 {
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// The names of the Go tests that `stdout` reports failing.
fn failed_tests(stdout: &str) -> Vec<&str> {
    stdout
        .lines()
        .filter_map(|l| l.trim_start().strip_prefix("--- FAIL: "))
        .filter_map(|rest| rest.split_whitespace().next())
        .collect()
}

/// A short account of why a run failed: the failure and panic lines, then
/// the last lines of output.
fn failure_detail(out: &CommandOutput) -> String {
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let all: Vec<&str> = stdout
        .lines()
        .chain(stderr.lines())
        .filter(|l| !l.trim().is_empty())
        .collect();
    let mut lines: Vec<&str> = all
        .iter()
        .copied()
        .filter(|l| l.contains("--- FAIL") || l.starts_with("panic:"))
        .take(DETAIL_LINES)
        .collect();
    if lines.is_empty() {
        lines = all[all.len().saturating_sub(DETAIL_LINES)..].to_vec();
    }
    format!("exit {}: {}", out.exit_code, lines.join(" | "))
}

impl Target for ExecTarget {
    type OpMeta = ();

    fn next_op(&mut self, _choices: &mut Choices, _now_ms: i64) -> (Vec<u8>, (), String) {
        (Vec::new(), (), "run".to_string())
    }

    fn handle_req(
        &mut self,
        _meta: &mut (),
        req_bytes: &[u8],
        _ctx: &OpCtx<'_>,
        _choices: &mut Choices,
        _ledger: &mut PropertyLedger,
    ) -> ReqHandled {
        ReqHandled {
            resp_bytes: req_bytes.to_vec(),
            trace_summary: format!("call[{}]", req_bytes.len()),
            check_invariants: false,
        }
    }

    fn on_complete(
        &mut self,
        _meta: &(),
        result_bytes: &[u8],
        ctx: &OpCtx<'_>,
        ledger: &mut PropertyLedger,
    ) -> String {
        let out = match CommandOutput::decode(result_bytes) {
            Ok(out) => out,
            Err(e) => return format!("bad result: {e}"),
        };
        self.digest = fnv(self.digest, &out.exit_code.to_le_bytes());
        self.digest = fnv(self.digest, &out.stdout);
        let stdout = String::from_utf8_lossy(&out.stdout);
        for name in failed_tests(&stdout) {
            ledger.always(&format!("{name} passes"), false, ctx.step, || {
                failure_detail(&out)
            });
        }
        ledger.always(EXIT_ZERO, out.exit_code == 0, ctx.step, || {
            failure_detail(&out)
        });
        let summary = format!("exit {}", out.exit_code);
        self.last = Some(out);
        summary
    }

    fn op_label(&self, _meta: &()) -> String {
        "run".to_string()
    }

    fn check_invariants(&self, _step: u64, _ledger: &mut PropertyLedger) {}

    fn state_fingerprint(&self) -> String {
        format!("digest={:016x}", self.digest)
    }
}

/// A recipe file: the run's recipe, the Go test it ran, if any, and the
/// program's arguments, which are in its memory and so change the run.
#[derive(Debug, Serialize, Deserialize)]
struct ExecRecipe {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    test: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    args: Option<Vec<String>>,
    recipe: ReplayRecipe,
}

struct Settings {
    runs: u64,
    seed: u64,
    fuel: u64,
    shrink_runs: usize,
    recipe_dir: PathBuf,
    replay: Option<PathBuf>,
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
        let seed = match env_num("UATU_SEED")? {
            Some(s) => s,
            None => {
                let nanos = SystemTime::now()
                    .duration_since(UNIX_EPOCH)
                    .map(|d| d.as_nanos() as u64)
                    .unwrap_or(0);
                fnv(0xcbf2_9ce4_8422_2325, &nanos.to_le_bytes()) & 0xffff_ffff
            }
        };
        Ok(Self {
            runs: env_num("UATU_RUNS")?.unwrap_or(DEFAULT_RUNS).max(1),
            seed,
            fuel: env_num("UATU_FUEL")?.unwrap_or(DEFAULT_FUEL),
            shrink_runs: env_num("UATU_SHRINK_RUNS")?.map_or(DEFAULT_SHRINK_RUNS, |n| n as usize),
            recipe_dir: absolute(
                std::env::var_os("UATU_RECIPE_DIR")
                    .filter(|d| !d.is_empty())
                    .map_or_else(std::env::temp_dir, PathBuf::from),
            ),
            replay: std::env::var_os("UATU_REPLAY")
                .filter(|p| !p.is_empty())
                .map(|p| absolute(PathBuf::from(p))),
        })
    }

    fn sim(&self) -> SimConfig {
        SimConfig {
            topology: Topology::RequestScoped {
                max_concurrent: 1,
                warm_pool: 0,
            },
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

fn is_go_test(args: &[String]) -> bool {
    args.iter().any(|a| a.starts_with("-test."))
}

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
    program: String,
    settings: Settings,
    /// When to stop searching for failures, from `-test.timeout`.
    deadline: Option<Instant>,
}

/// One finished universe.
struct RunResult {
    universe: Universe<ExecTarget>,
    /// Why the run failed, if it did.
    failure: Option<Violation>,
}

impl Runner {
    fn engine(&self, args: &[String]) -> DetEngine {
        let mut argv = vec![self.program.clone()];
        argv.extend_from_slice(args);
        self.compiled.clone().with_args(&argv)
    }

    fn judge(universe: Universe<ExecTarget>) -> RunResult {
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
            ExecTarget::default(),
            seed,
            self.settings.sim(),
        )?;
        u.tick()?;
        Ok(Self::judge(u))
    }

    /// Prints a run's output. For one test of several, drops the binary's
    /// closing `PASS` or `FAIL` line, and drops the test's own `--- PASS`
    /// line when uatu fails it.
    fn print_output(out: Option<&CommandOutput>, test: Option<&str>, failed: bool) {
        let Some(out) = out else { return };
        let mut stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        if let Some(t) = test {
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
        print!("{stdout}");
        eprint!("{}", String::from_utf8_lossy(&out.stderr));
    }

    fn write_recipe(
        &self,
        test: Option<&str>,
        args: &[String],
        recipe: ReplayRecipe,
        seed: u64,
    ) -> Result<PathBuf, String> {
        let name = test.unwrap_or("run");
        let program = self.program.trim_end_matches(".wasm");
        let cwd = std::env::current_dir().unwrap_or_default();
        let dir = fnv(0xcbf2_9ce4_8422_2325, cwd.as_os_str().as_encoded_bytes()) & 0xffff_ffff;
        let path = self
            .settings
            .recipe_dir
            .join(format!("uatu-{program}-{dir:08x}-{name}-{seed}.json"));
        let file = ExecRecipe {
            test: test.map(str::to_string),
            args: Some(args.to_vec()),
            recipe,
        };
        let json = serde_json::to_string_pretty(&file).map_err(|e| e.to_string())?;
        let tmp = path.with_extension(format!("{}.tmp", std::process::id()));
        std::fs::create_dir_all(&self.settings.recipe_dir)
            .and_then(|()| std::fs::write(&tmp, json))
            .and_then(|()| std::fs::rename(&tmp, &path))
            .map_err(|e| format!("write {}: {e}", path.display()))?;
        Ok(path)
    }

    fn replay_hint(&self, test: Option<&str>, path: &Path) -> String {
        let me = std::env::args()
            .next()
            .unwrap_or_else(|| "uatu".to_string());
        let me = std::fs::canonicalize(&me)
            .map(|p| p.display().to_string())
            .unwrap_or(me);
        let run = test
            .map(|t| format!(" -run {}", sh_quote(&format!("^{}$", quote_meta(t)))))
            .unwrap_or_default();
        let cwd = std::env::current_dir()
            .map(|d| format!("cd {} && ", sh_quote(&d.display().to_string())))
            .unwrap_or_default();
        format!(
            "{cwd}UATU_REPLAY={} GOOS=wasip1 GOARCH=wasm go test -count=1 -exec {}{run} .",
            sh_quote(&path.display().to_string()),
            sh_quote(&format!("{me} exec")),
        )
    }

    /// Searches seeds for a failing run of the program with `args`, and
    /// shrinks the first one it finds. Returns whether every run passed.
    fn search(&self, test: Option<&str>, args: &[String]) -> Result<bool, String> {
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
                    .map(|()| false);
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
        Self::print_output(first.as_ref(), test, !never.is_empty());
        if out_of_time {
            eprintln!("uatu: {label}: stopped after {runs} runs to leave time in -test.timeout");
        }
        if !never.is_empty() {
            eprintln!(
                "uatu: {label}: sometimes never held in {runs} runs (seeds {}..{}): {}",
                self.settings.seed,
                self.settings.seed.wrapping_add(runs - 1),
                never
                    .iter()
                    .map(|s| s.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            if test.is_some() {
                println!("--- FAIL: {label}");
            }
            return Ok(false);
        }
        eprintln!(
            "uatu: {label}: {runs} runs passed (seeds {}..{})",
            self.settings.seed,
            self.settings.seed.wrapping_add(runs - 1)
        );
        Ok(true)
    }

    fn report_failure(
        &self,
        test: Option<&str>,
        args: &[String],
        universe: Universe<ExecTarget>,
        violation: Violation,
        seed: u64,
        runs: u64,
    ) -> Result<(), String> {
        let label = test.unwrap_or(&self.program);
        let engine = &self.engine(args);
        eprintln!(
            "uatu: {label} failed {} on run {runs} (seed {seed})",
            violation.property
        );
        let finished = universe.target.last.is_some();
        let mut recipe = universe.recipe();
        let mut output = universe.target.last.clone();
        let mut violation = violation;
        if finished && universe.guest_draws > 0 {
            match shrink(
                engine,
                &ExecTarget::default(),
                &recipe,
                Some(&violation.property),
                self.settings.shrink_runs,
            ) {
                Ok(report) => {
                    eprintln!(
                        "uatu: shrank {} choices to {} in {} replays",
                        report.original_choices,
                        report.recipe.choices.as_ref().map_or(0, Vec::len),
                        report.runs
                    );
                    recipe = report.recipe;
                    violation = report.violation;
                    output = Universe::replay(engine.clone(), ExecTarget::default(), &recipe)?
                        .target
                        .last;
                }
                Err(e) => eprintln!("uatu: shrinking failed: {e}"),
            }
        } else {
            recipe.choices = Some(universe.choices.record().to_vec());
        }
        Self::print_output(output.as_ref(), test, true);
        let path = self.write_recipe(test, args, recipe, seed)?;
        eprintln!("uatu: {}: {}", violation.property, violation.detail);
        eprintln!("uatu: recipe: {}", path.display());
        eprintln!("uatu: replay: {}", self.replay_hint(test, &path));
        Ok(())
    }

    fn replay(&self, path: &Path, args: &[String]) -> Result<bool, String> {
        let text =
            std::fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
        let file: ExecRecipe =
            serde_json::from_str(&text).map_err(|e| format!("parse {}: {e}", path.display()))?;
        let args = match (&file.args, &file.test) {
            (Some(saved), _) => saved.clone(),
            (None, Some(t)) => with_flag(args, "run", &format!("^{}$", quote_meta(t))),
            (None, None) => args.to_vec(),
        };
        let engine = self.engine(&args);
        let result = Self::judge(Universe::replay(
            engine,
            ExecTarget::default(),
            &file.recipe,
        )?);
        let out = result.universe.target.last.as_ref();
        Self::print_output(out, None, false);
        if out.is_some_and(|o| {
            String::from_utf8_lossy(&o.stderr).contains("testing: warning: no tests to run")
        }) {
            return Err(format!(
                "{} ran no tests; was {} renamed?",
                path.display(),
                file.test.as_deref().unwrap_or("the test")
            ));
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
        Self::print_output(result.universe.target.last.as_ref(), None, false);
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
            ok = self.search(None, &test_args)?;
        } else {
            for t in &tests {
                if t.starts_with("Example") {
                    println!("--- SKIP: {t} (uatu can't run examples)");
                    continue;
                }
                let run_args = with_flag(&test_args, "run", &format!("^{}$", quote_meta(t)));
                ok &= self.search(Some(t), &run_args)?;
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
            settings,
            deadline,
        };
        if let Some(path) = &runner.settings.replay {
            runner.replay(path, &args)
        } else if is_go_test(&args) {
            runner.go_test(&args)
        } else {
            runner.search(None, &args)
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
    fn finds_failed_tests() {
        let out =
            "=== RUN   TestA\n--- FAIL: TestA (0.00s)\n    --- FAIL: TestA/sub (0.00s)\nFAIL\n";
        assert_eq!(failed_tests(out), vec!["TestA", "TestA/sub"]);
    }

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
        assert!(is_go_test(&args));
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

    fn runner(wat_src: &str, recipe_dir: PathBuf) -> Runner {
        let raw = wat::parse_str(wat_src).unwrap();
        Runner {
            compiled: DetEngine::without_coverage(&raw).unwrap(),
            program: "prog.wasm".to_string(),
            settings: Settings {
                runs: 50,
                seed: 1,
                fuel: 1_000_000_000,
                shrink_runs: 300,
                recipe_dir,
                replay: None,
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
        assert!(r.search(None, &["-x".to_string()]).unwrap());
        assert!(
            !r.search(None, &[]).unwrap(),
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
        assert!(!r.search(None, &args).unwrap());

        let entries: Vec<PathBuf> = std::fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        assert_eq!(entries.len(), 1, "one recipe: {entries:?}");
        let file: ExecRecipe =
            serde_json::from_str(&std::fs::read_to_string(&entries[0]).unwrap()).unwrap();
        let result = Runner::judge(
            Universe::replay(r.engine(&args), ExecTarget::default(), &file.recipe).unwrap(),
        );
        assert_eq!(result.failure.unwrap().property, "below_limit");
        assert_eq!(drawn(result.universe.target.last.as_ref().unwrap()), 600);
        assert!(!r.replay(&entries[0], &args).unwrap());
        let _ = std::fs::remove_dir_all(dir);
    }
}
