//! The `uatu` command: instrument or check a guest, fuzz a WASI program, or run a
//! Go test binary. A harness crate in `<app>/uatu/` is its own binary.

use clap::{Parser, Subcommand};
use std::env;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use uatu::cli::HarnessCommand;
use uatu::command::{CommandTarget, Mode};
use uatu::instrument::{instrument_wasm, is_instrumented};

#[derive(Parser)]
#[command(name = "uatu")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Adds edge coverage to a Wasm module.
    Instrument { input: PathBuf, output: PathBuf },
    /// Lists the imports of a Wasm module that uatu doesn't implement, such
    /// as WASI calls that return ENOSYS. Exits 1 when there are any.
    Check { wasm: PathBuf },
    /// Explores a WASI program with drawn stdin, like a harness explores its
    /// target.
    Fuzz {
        guest: PathBuf,
        #[command(subcommand)]
        command: HarnessCommand,
    },
    /// Runs a WASI program, or each test of a Go test binary, in fresh
    /// universes (`go test -exec 'uatu exec'`; see UATU_* in the README).
    Exec {
        program: PathBuf,
        #[arg(trailing_var_arg = true, allow_hyphen_values = true)]
        args: Vec<String>,
    },
}

/// The name `go test` looks for on `PATH` to run a `GOOS=wasip1` binary.
const GO_WASIP1_EXEC: &str = "go_wasip1_wasm_exec";

fn main() -> ExitCode {
    let invoked_as = env::args().next().unwrap_or_default();
    if Path::new(&invoked_as)
        .file_name()
        .is_some_and(|n| n == GO_WASIP1_EXEC)
    {
        let args: Vec<String> = env::args().skip(1).collect();
        let Some(program) = args.first() else {
            eprintln!("{GO_WASIP1_EXEC} requires a <program.wasm>");
            return ExitCode::from(2);
        };
        return uatu::exec::run(Path::new(program), args[1..].to_vec());
    }
    match Cli::parse().command {
        Command::Instrument { input, output } => cmd_instrument(&input, &output),
        Command::Check { wasm } => cmd_check(&wasm),
        Command::Fuzz { guest, command } => {
            uatu::cli::run_target_command("wasi", &guest, command, |_| {
                CommandTarget::new(Mode::Fuzz)
            })
        }
        Command::Exec { program, args } => uatu::exec::run(&program, args),
    }
}

fn cmd_check(wasm: &Path) -> ExitCode {
    let raw = match std::fs::read(wasm) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("failed to read {}: {e}", wasm.display());
            return ExitCode::FAILURE;
        }
    };
    let (gaps, total) = match uatu::check::unsupported_imports(&raw) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("{}: {e}", wasm.display());
            return ExitCode::FAILURE;
        }
    };
    if gaps.is_empty() {
        println!("{}: uatu implements all {total} imports", wasm.display());
        return ExitCode::SUCCESS;
    }
    println!(
        "{}: uatu doesn't implement {} of {total} imports:",
        wasm.display(),
        gaps.len()
    );
    for g in gaps {
        println!("  {}.{}: {}", g.module, g.name, g.gap);
    }
    ExitCode::FAILURE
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
