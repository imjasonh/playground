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
//! `uatu exec pkg.test -test.paniconexit0 -test.timeout=10m0s ...`. For a
//! Go test binary, uatu lists the tests and runs each one on its own, so
//! that one test's draws don't change another's.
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
//! - `UATU_REPLAY`: a recipe to replay instead of searching.

use crate::choices::Choices;
use crate::properties::{PropertyLedger, Violation};
use crate::shrink::shrink;
use crate::sim::{ReplayRecipe, ScheduleConfig, SimConfig, Topology, Universe};
use crate::target::{OpCtx, ReqHandled, Target, VmFaultConfig};
use crate::vm::{CommandOutput, DetEngine};
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{SystemTime, UNIX_EPOCH};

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

/// A recipe file: the run's recipe and the Go test it ran, if any.
#[derive(Debug, Serialize, Deserialize)]
struct ExecRecipe {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    test: Option<String>,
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
                .filter(|f| f.is_finite() && *f >= 0.0 && f.fract() == 0.0)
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
            recipe_dir: std::env::var_os("UATU_RECIPE_DIR")
                .filter(|d| !d.is_empty())
                .map(PathBuf::from)
                .unwrap_or_else(std::env::temp_dir),
            replay: std::env::var_os("UATU_REPLAY")
                .filter(|p| !p.is_empty())
                .map(PathBuf::from),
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
    let flag = format!("-test.{name}");
    let mut out = Vec::with_capacity(args.len() + 1);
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
    out.push(format!("{flag}={value}"));
    out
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

    fn print_output(out: Option<&CommandOutput>, strip_pass: bool) {
        let Some(out) = out else { return };
        let mut stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        if strip_pass {
            if let Some(s) = stdout.strip_suffix("PASS\n") {
                stdout = s.to_string();
            }
        }
        print!("{stdout}");
        eprint!("{}", String::from_utf8_lossy(&out.stderr));
    }

    fn write_recipe(
        &self,
        test: Option<&str>,
        recipe: ReplayRecipe,
        seed: u64,
    ) -> Result<PathBuf, String> {
        let name = test.unwrap_or("run");
        let path = self
            .settings
            .recipe_dir
            .join(format!("uatu-{name}-{seed}.json"));
        let file = ExecRecipe {
            test: test.map(str::to_string),
            recipe,
        };
        let json = serde_json::to_string_pretty(&file).map_err(|e| e.to_string())?;
        std::fs::create_dir_all(&self.settings.recipe_dir)
            .and_then(|()| std::fs::write(&path, json))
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
            .map(|t| format!(" -run '^{}$'", quote_meta(t)))
            .unwrap_or_default();
        format!(
            "UATU_REPLAY={} GOOS=wasip1 GOARCH=wasm go test -exec '{me} exec'{run} .",
            path.display()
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
        for i in 0..self.settings.runs {
            let seed = self.settings.seed.wrapping_add(i);
            let RunResult { universe, failure } = self.run_seed(&engine, seed)?;
            runs += 1;
            if let Some(v) = failure {
                return self
                    .report_failure(&engine, test, universe, v, seed, runs)
                    .map(|()| false);
            }
            sometimes.merge_from(&universe.ledger);
            if first.is_none() {
                first = universe.target.last.clone();
            }
            if universe.guest_draws == 0 {
                break;
            }
        }
        Self::print_output(first.as_ref(), test.is_some());
        let never: Vec<&String> = sometimes
            .sometimes
            .iter()
            .filter(|(_, &n)| n == 0)
            .map(|(name, _)| name)
            .collect();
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
        engine: &DetEngine,
        test: Option<&str>,
        universe: Universe<ExecTarget>,
        violation: Violation,
        seed: u64,
        runs: u64,
    ) -> Result<(), String> {
        let label = test.unwrap_or(&self.program);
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
        Self::print_output(output.as_ref(), false);
        let path = self.write_recipe(test, recipe, seed)?;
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
        let args = match &file.test {
            Some(t) => with_flag(args, "run", &format!("^{}$", quote_meta(t))),
            None => args.to_vec(),
        };
        let engine = self.engine(&args);
        let result = Self::judge(Universe::replay(
            engine,
            ExecTarget::default(),
            &file.recipe,
        )?);
        Self::print_output(result.universe.target.last.as_ref(), false);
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

    fn go_test(&self, args: &[String]) -> Result<bool, String> {
        let pattern = flag_value(args, "run").unwrap_or("");
        if pattern.contains('/') {
            return self.search(None, args);
        }
        let tests = self.list_tests(args)?;
        if tests.is_empty() {
            return self.search(None, args);
        }
        let mut ok = true;
        for t in &tests {
            let run_args = with_flag(args, "run", &format!("^{}$", quote_meta(t)));
            ok &= self.search(Some(t), &run_args)?;
        }
        println!("{}", if ok { "PASS" } else { "FAIL" });
        Ok(ok)
    }
}

/// Runs `uatu exec <wasm> [args...]`.
pub fn run(wasm: &Path, args: Vec<String>) -> ExitCode {
    let result = Settings::from_env().and_then(|settings| {
        let raw = std::fs::read(wasm).map_err(|e| format!("read {}: {e}", wasm.display()))?;
        let runner = Runner {
            compiled: DetEngine::without_coverage(&raw)?,
            program: wasm
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_else(|| "guest".to_string()),
            settings,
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
