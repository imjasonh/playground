//! `omniscience` dispatcher CLI.
//!
//! Discovers and runs `<target>/omniscience/Cargo.toml` harnesses without
//! coupling `omniscience` to any specific application in the repository.

use std::env;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

fn print_usage() {
    eprintln!(
        "Usage:
  omniscience list [root-dir]
  omniscience explore <target-dir> [--seed N] [--branches N] [--steps N] [--workers N] [--no-faults] [--save-recipe PATH]
  omniscience replay <target-dir> <recipe.json>
  omniscience check-determinism <target-dir> [--seed N] [--steps N]
  omniscience test <target-dir>"
    );
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        print_usage();
        return ExitCode::from(2);
    }

    match args[0].as_str() {
        "list" => cmd_list(args.get(1).map(Path::new)),
        "explore" | "replay" | "check-determinism" => {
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
            let cargo = env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
            let status = Command::new(cargo)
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

/// Resolve `<dir>/omniscience/Cargo.toml` (or `<dir>/Cargo.toml` if `<dir>` is
/// already an `omniscience/` harness directory).
fn resolve_harness_manifest(dir: &Path) -> Result<PathBuf, String> {
    let nested = dir.join("omniscience/Cargo.toml");
    if nested.is_file() {
        return Ok(nested);
    }
    let direct = dir.join("Cargo.toml");
    if dir.file_name().is_some_and(|n| n == "omniscience") && direct.is_file() {
        return Ok(direct);
    }
    Err(format!(
        "no omniscience harness found under {} (expected {})",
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
        if path.is_dir() && path.join("omniscience/Cargo.toml").is_file() {
            if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
                found.push(name.to_string());
            }
        }
    }
    found.sort();
    if found.is_empty() {
        println!(
            "No omniscience harnesses found under {} (looking for <app>/omniscience/Cargo.toml).",
            root.display()
        );
    } else {
        for name in found {
            println!("{name}");
        }
    }
    ExitCode::SUCCESS
}

fn run_cargo_harness(manifest: &Path, subcmd: &str, extra_args: &[String]) -> ExitCode {
    let cargo = env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
    let status = Command::new(cargo)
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
