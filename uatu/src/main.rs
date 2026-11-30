//! `uatu` dispatcher CLI.
//!
//! Discovers and runs `<target>/uatu/Cargo.toml` harnesses without
//! coupling `uatu` to any specific application in the repository.

use std::env;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use uatu::command::CommandTarget;
use uatu::instrument::{instrument_wasm, is_instrumented};

fn print_usage() {
    eprintln!(
        "Usage:
  uatu list [root-dir]
  uatu instrument <in.wasm> <out.wasm>
  uatu fuzz <guest.wasm> <explore|replay|shrink|check-determinism> [flags]
  uatu exec <program.wasm> [args]   (go test -exec 'uatu exec'; see UATU_* in the README)
  uatu explore <target-dir> [explore flags; see the harness's help]
  uatu replay <target-dir> <recipe.json>
  uatu shrink <target-dir> <recipe.json> [--property NAME] [--runs N] [--out PATH]
  uatu check-determinism <target-dir> [--seed N] [--steps N] [--nodes N]
  uatu test <target-dir>"
    );
}

/// The name `go test` looks for on `PATH` to run a `GOOS=wasip1` binary.
const GO_WASIP1_EXEC: &str = "go_wasip1_wasm_exec";

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let invoked_as = env::args().next().unwrap_or_default();
    if Path::new(&invoked_as)
        .file_name()
        .is_some_and(|n| n == GO_WASIP1_EXEC)
    {
        let Some(program) = args.first() else {
            eprintln!("{GO_WASIP1_EXEC} requires a <program.wasm>");
            return ExitCode::from(2);
        };
        return uatu::exec::run(Path::new(program), args[1..].to_vec());
    }
    if args.is_empty() {
        print_usage();
        return ExitCode::from(2);
    }

    match args[0].as_str() {
        "list" => cmd_list(args.get(1).map(Path::new)),
        "instrument" => {
            let (Some(input), Some(output)) = (args.get(1), args.get(2)) else {
                eprintln!("instrument requires <in.wasm> <out.wasm>");
                print_usage();
                return ExitCode::from(2);
            };
            cmd_instrument(Path::new(input), Path::new(output))
        }
        "fuzz" => {
            let Some(guest) = args.get(1) else {
                eprintln!("fuzz requires a <guest.wasm>");
                print_usage();
                return ExitCode::from(2);
            };
            uatu::cli::run_target_args("wasi", Path::new(guest), args[2..].to_vec(), |_| {
                CommandTarget::default()
            })
        }
        "exec" => {
            let Some(program) = args.get(1) else {
                eprintln!("exec requires a <program.wasm>");
                print_usage();
                return ExitCode::from(2);
            };
            uatu::exec::run(Path::new(program), args[2..].to_vec())
        }
        "explore" | "replay" | "shrink" | "check-determinism" => {
            let Some(target) = args.get(1) else {
                eprintln!("{} requires a <target-dir>", args[0]);
                print_usage();
                return ExitCode::from(2);
            };
            let manifest = match resolve_harness_manifest(Path::new(target)) {
                Ok(m) => m,
                Err(e) => {
                    eprintln!("{e}");
                    return ExitCode::from(2);
                }
            };
            run_cargo_harness(&manifest, &args[0], &args[2..])
        }
        "test" => {
            let Some(target) = args.get(1) else {
                eprintln!("test requires a <target-dir>");
                print_usage();
                return ExitCode::from(2);
            };
            let manifest = match resolve_harness_manifest(Path::new(target)) {
                Ok(m) => m,
                Err(e) => {
                    eprintln!("{e}");
                    return ExitCode::from(2);
                }
            };
            let status = Command::new("cargo")
                .arg("test")
                .arg("--manifest-path")
                .arg(&manifest)
                .arg("--release")
                .args(&args[2..])
                .status();
            match status {
                Ok(s) if s.success() => ExitCode::SUCCESS,
                Ok(s) => ExitCode::from(s.code().unwrap_or(1) as u8),
                Err(e) => {
                    eprintln!("failed to invoke cargo: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        "-h" | "--help" | "help" => {
            print_usage();
            ExitCode::SUCCESS
        }
        other => {
            eprintln!("unknown subcommand: {other}");
            print_usage();
            ExitCode::from(2)
        }
    }
}

/// Resolve `<dir>/uatu/Cargo.toml` (or `<dir>/Cargo.toml` if `<dir>` is
/// already an `uatu/` harness directory).
fn resolve_harness_manifest(dir: &Path) -> Result<PathBuf, String> {
    let nested = dir.join("uatu/Cargo.toml");
    if nested.is_file() {
        return Ok(nested);
    }
    let direct = dir.join("Cargo.toml");
    if dir.file_name().is_some_and(|n| n == "uatu") && direct.is_file() {
        return Ok(direct);
    }
    Err(format!(
        "no uatu harness found under {} (expected {})",
        dir.display(),
        nested.display()
    ))
}

fn cmd_list(root: Option<&Path>) -> ExitCode {
    let root = root.unwrap_or_else(|| Path::new("."));
    let entries = match std::fs::read_dir(root) {
        Ok(e) => e,
        Err(e) => {
            eprintln!("failed to read {}: {e}", root.display());
            return ExitCode::FAILURE;
        }
    };
    let mut found = Vec::new();
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() && path.join("uatu/Cargo.toml").is_file() {
            if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
                found.push(name.to_string());
            }
        }
    }
    found.sort();
    if found.is_empty() {
        println!(
            "No uatu harnesses found under {} (looking for <app>/uatu/Cargo.toml).",
            root.display()
        );
    } else {
        for name in found {
            println!("{name}");
        }
    }
    ExitCode::SUCCESS
}

fn cmd_instrument(input: &Path, output: &Path) -> ExitCode {
    let raw = match std::fs::read(input) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("failed to read {}: {e}", input.display());
            return ExitCode::FAILURE;
        }
    };
    let already = match is_instrumented(&raw) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("{}: {e}", input.display());
            return ExitCode::FAILURE;
        }
    };
    let inst = match instrument_wasm(&raw) {
        Ok(i) => i,
        Err(e) => {
            eprintln!("{}: {e}", input.display());
            return ExitCode::FAILURE;
        }
    };
    if let Err(e) = std::fs::write(output, &inst.bytes) {
        eprintln!("failed to write {}: {e}", output.display());
        return ExitCode::FAILURE;
    }
    let note = if already {
        " (already instrumented)"
    } else {
        ""
    };
    println!(
        "{} -> {}: {} coverage sites in {} functions{note}",
        input.display(),
        output.display(),
        inst.num_sites,
        inst.funcs.len()
    );
    ExitCode::SUCCESS
}

fn run_cargo_harness(manifest: &Path, subcmd: &str, extra_args: &[String]) -> ExitCode {
    let status = Command::new("cargo")
        .arg("run")
        .arg("--manifest-path")
        .arg(manifest)
        .arg("--release")
        .arg("--")
        .arg(subcmd)
        .args(extra_args)
        .status();
    match status {
        Ok(s) if s.success() => ExitCode::SUCCESS,
        Ok(s) => ExitCode::from(s.code().unwrap_or(1) as u8),
        Err(e) => {
            eprintln!("failed to invoke cargo: {e}");
            ExitCode::FAILURE
        }
    }
}
