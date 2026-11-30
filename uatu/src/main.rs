//! The `uatu` command: instrument a guest, fuzz a WASI program, or run a
//! Go test binary. A harness crate in `<app>/uatu/` is its own binary.

use std::env;
use std::path::Path;
use std::process::ExitCode;
use uatu::command::{CommandTarget, Mode};
use uatu::instrument::{instrument_wasm, is_instrumented};

fn print_usage() {
    eprintln!(
        "Usage:
  uatu instrument <in.wasm> <out.wasm>
  uatu fuzz <guest.wasm> <explore|replay|shrink|check-determinism> [flags]
  uatu exec <program.wasm> [args]   (go test -exec 'uatu exec'; see UATU_* in the README)"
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
                CommandTarget::new(Mode::Fuzz)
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
