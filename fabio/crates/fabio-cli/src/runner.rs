//! Thin incremental runner that compiles and executes user-authored `.rs`
//! model files (defining `pub fn build() -> BuildOutput`) against the
//! workspace's precompiled `fabio` crate.
//!
//! Exit code contract:
//! - `0`: pass
//! - `1`: solver / geometric / invariant failure
//! - `2`: Rust compile error
//! - `3`: internal / IO error

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

/// Locates the `fabio` facade crate directory so generated runner harnesses can
/// depend on it directly without network access.
pub fn resolve_fabio_crate_dir() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let sibling = manifest_dir.parent().map(|p| p.join("fabio"));
    if let Some(dir) = sibling
        && dir.join("Cargo.toml").is_file()
    {
        return dir;
    }
    manifest_dir
}

/// Returns true when `model` refers to an existing `.rs` source file on disk.
pub fn is_external_rs_file(model: &str) -> bool {
    let p = Path::new(model);
    p.is_file() && p.extension().and_then(|e| e.to_str()) == Some("rs")
}

/// Builds and runs an external `.rs` model file that defines
/// `pub fn build() -> BuildOutput`, forwarding CLI action arguments.
pub fn run_external_model_file(rs_path: &Path, action_args: &[String]) -> ExitCode {
    let abs_rs = match std::fs::canonicalize(rs_path) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: cannot read model file {}: {e}", rs_path.display());
            return ExitCode::from(3);
        }
    };
    let source = match std::fs::read_to_string(&abs_rs) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: failed reading {}: {e}", abs_rs.display());
            return ExitCode::from(3);
        }
    };

    let fabio_dir = resolve_fabio_crate_dir();
    let fabio_workspace = fabio_dir
        .parent()
        .and_then(|p| p.parent())
        .unwrap_or(&fabio_dir);
    let shared_target = fabio_workspace.join("target");

    let mut hasher = DefaultHasher::new();
    abs_rs.hash(&mut hasher);
    let key = format!("{:016x}", hasher.finish());
    let runner_dir = std::env::temp_dir().join(format!("fabio-runner-{key}"));
    let src_dir = runner_dir.join("src");
    if let Err(e) = std::fs::create_dir_all(&src_dir) {
        eprintln!("error: failed creating runner directory: {e}");
        return ExitCode::from(3);
    }

    let fabio_path_str = fabio_dir.to_string_lossy().replace('\\', "\\\\");
    let cargo_toml = format!(
        r#"[package]
name = "fabio-user-runner"
version = "0.1.0"
edition = "2024"

[dependencies]
fabio = {{ path = "{fabio_path_str}" }}
serde_json = "1.0"

[profile.dev]
opt-level = 0

[profile.dev.package."*"]
opt-level = 2
"#
    );

    let main_rs = r#"#[allow(dead_code)]
mod user_model;

use fabio::prelude::*;
use std::path::PathBuf;
use std::process::ExitCode;

fn parse_choices(raw: Option<&str>) -> Vec<usize> {
    let Some(s) = raw else {
        return Vec::new();
    };
    s.split(',')
        .filter_map(|p| p.trim().parse::<usize>().ok())
        .collect()
}

fn parse_cutaway(raw: Option<&str>) -> Option<fabio::render::CutPlane> {
    let s = raw?;
    let (axis_s, val_s) = s.split_once('=')?;
    let axis = match axis_s.trim().to_ascii_lowercase().as_str() {
        "x" => 0,
        "y" => 1,
        "z" => 2,
        _ => return None,
    };
    let value = val_s.trim().parse::<f64>().ok()?;
    Some(fabio::render::CutPlane { axis, value })
}

fn flag_val(args: &[String], flag: &str) -> Option<String> {
    args.windows(2)
        .find(|w| w[0] == flag)
        .map(|w| w[1].clone())
}

fn has_flag(args: &[String], flag: &str) -> bool {
    args.iter().any(|a| a == flag)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(cmd) = args.first().map(String::as_str) else {
        eprintln!("error: missing subcommand");
        return ExitCode::from(3);
    };
    let rest = &args[1..];
    let target_name = flag_val(rest, "--target").unwrap_or_else(|| "fdm-0.4mm".to_string());
    let Some(printer) = fdm::by_name(&target_name) else {
        eprintln!("error: unknown target profile `{target_name}`");
        return ExitCode::from(3);
    };
    let json = has_flag(rest, "--json");
    let choices = parse_choices(flag_val(rest, "--choice").as_deref());

    match cmd {
        "check" => {
            let built = with_printer(printer.clone(), || BuildOutput::eval(choices, user_model::build));
            let rep = verify_build(&built, &printer);
            if json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap_or_default());
            } else {
                print!("{}", rep.format_human(&built.provenance));
            }
            if rep.passed { ExitCode::SUCCESS } else { ExitCode::from(1) }
        }
        "verify" => {
            let budget = flag_val(rest, "--budget")
                .and_then(|s| s.parse::<usize>().ok())
                .unwrap_or(2000);
            let corners_only = has_flag(rest, "--corners-only");
            let p_clone = printer.clone();
            let rep = fabio::verify::verify_procedural(
                move || with_printer(p_clone.clone(), user_model::build),
                &printer,
                budget,
                corners_only,
            );
            if json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap_or_default());
            } else {
                println!(
                    "verify {:?} passed={} states_verified={}/{}",
                    rep.mode, rep.passed, rep.states_verified, rep.estimated_cardinality
                );
                if let Some((name, margin, unit)) = &rep.worst_margin {
                    println!("  worst margin: {name} {margin:+.3} {unit}");
                }
                if let Some(fail) = &rep.first_failure {
                    println!(
                        "  first failure choices={:?} ({})",
                        fail.choices,
                        fail.labels.join(", ")
                    );
                }
            }
            if rep.passed { ExitCode::SUCCESS } else { ExitCode::from(1) }
        }
        "inspect" => {
            let built = with_printer(printer, || BuildOutput::eval(choices, user_model::build));
            let z_slice = flag_val(rest, "--z-slice").and_then(|s| s.parse::<f64>().ok());
            let part = flag_val(rest, "--part");
            let dist = flag_val(rest, "--distance");
            let pair = dist.as_deref().and_then(|s| s.split_once(','));
            let rep = fabio::verify::inspect_build_filtered(&built, part.as_deref(), z_slice, pair);
            if json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap_or_default());
            } else {
                println!(
                    "parts={} shells={} tris={} size={:.2}x{:.2}x{:.2} mm vol={:.2} mm³ area={:.2} mm² com=({:.2},{:.2},{:.2})",
                    rep.part_count, rep.shell_count, rep.triangle_count,
                    rep.size_mm[0], rep.size_mm[1], rep.size_mm[2],
                    rep.volume_mm3, rep.surface_area_mm2,
                    rep.center_of_mass_mm[0], rep.center_of_mass_mm[1], rep.center_of_mass_mm[2]
                );
            }
            ExitCode::SUCCESS
        }
        "render" => {
            let out_path = PathBuf::from(flag_val(rest, "--out").unwrap_or_else(|| "render.png".to_string()));
            let size = flag_val(rest, "--size").and_then(|s| s.parse::<u32>().ok()).unwrap_or(1024);
            let sheet = has_flag(rest, "--sheet");
            let highlight_failures = has_flag(rest, "--highlight-failures");
            let cutaway_raw = flag_val(rest, "--cutaway");
            if let Some(n_str) = flag_val(rest, "--seed-grid")
                && let Ok(n) = n_str.parse::<usize>()
            {
                let mut variants = Vec::new();
                for i in 0..n.max(1) {
                    let built = with_printer(printer.clone(), || {
                        BuildOutput::eval(vec![i], user_model::build)
                    });
                    let rep = Some(verify_build(&built, &printer));
                    let lbl = format!("VAR {}", i + 1);
                    variants.push((lbl, built, rep));
                }
                match fabio::render::render_seed_grid(&variants, (size / 3).max(160), &out_path) {
                    Ok(meta) => {
                        if json {
                            println!("{}", serde_json::to_string_pretty(&meta).unwrap_or_default());
                        } else {
                            println!("rendered seed grid {} ({}x{}, {} tiles)", out_path.display(), meta.width, meta.height, meta.tile_count);
                        }
                        return ExitCode::SUCCESS;
                    }
                    Err(e) => {
                        eprintln!("error: {e}");
                        return ExitCode::from(3);
                    }
                }
            }
            let built = with_printer(printer.clone(), || BuildOutput::eval(choices, user_model::build));
            let rep = if highlight_failures || cutaway_raw.as_deref() == Some("auto-fail") {
                Some(verify_build(&built, &printer))
            } else {
                None
            };
            let cut = if cutaway_raw.as_deref() == Some("auto-fail") {
                rep.as_ref()
                    .and_then(|r| r.worst_failure_region())
                    .map(|r| fabio::render::CutPlane { axis: 1, value: r.center()[1] })
            } else {
                parse_cutaway(cutaway_raw.as_deref())
            };
            let res = if sheet {
                fabio::render::render_sheet(&built, rep.as_ref(), cut, size, &out_path)
            } else {
                fabio::render::render_single(&built, rep.as_ref(), fabio::render::ViewKind::Iso, cut, size, &out_path)
            };
            match res {
                Ok(meta) => {
                    if json {
                        println!("{}", serde_json::to_string_pretty(&meta).unwrap_or_default());
                    } else {
                        println!("rendered {} ({}x{}, {} tiles)", out_path.display(), meta.width, meta.height, meta.tile_count);
                    }
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("error: {e}");
                    ExitCode::from(3)
                }
            }
        }
        "export" => {
            let out_path = PathBuf::from(flag_val(rest, "--out").unwrap_or_else(|| "model.3mf".to_string()));
            let paranoid = has_flag(rest, "--paranoid");
            let slice_check = has_flag(rest, "--slice-check");
            let slicer_profile = flag_val(rest, "--slicer-profile").map(PathBuf::from);
            let built = with_printer(printer, || BuildOutput::eval(choices, user_model::build));
            let is_stl = out_path.extension().and_then(|e| e.to_str()).is_some_and(|e| e.eq_ignore_ascii_case("stl"));
            let res = if is_stl {
                fabio::export::export_stl(&built.plate, &out_path)
            } else {
                let level = if paranoid {
                    fabio::export::ValidationLevel::Paranoid
                } else {
                    fabio::export::ValidationLevel::Strict
                };
                fabio::export::export_3mf(&built.plate, &out_path, level)
            };
            match res {
                Ok(mut rep) => {
                    if slice_check && !is_stl {
                        rep.slicer_check = fabio::export::run_slicer_check(&rep.path, slicer_profile.as_deref());
                    }
                    if json {
                        println!("{}", serde_json::to_string_pretty(&rep).unwrap_or_default());
                    } else {
                        println!("exported {} ({} bytes, {} tris)", rep.path.display(), rep.bytes, rep.triangle_count);
                    }
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("error: {e}");
                    ExitCode::from(1)
                }
            }
        }
        other => {
            eprintln!("error: unknown subcommand `{other}`");
            ExitCode::from(3)
        }
    }
}
"#;

    // Only rewrite Cargo.toml/main.rs if changed so incremental builds stay fast.
    let write_if_changed = |path: PathBuf, content: &str| -> std::io::Result<()> {
        if std::fs::read_to_string(&path).ok().as_deref() != Some(content) {
            std::fs::write(path, content)?;
        }
        Ok(())
    };
    if let Err(e) = write_if_changed(runner_dir.join("Cargo.toml"), &cargo_toml)
        .and_then(|()| write_if_changed(src_dir.join("main.rs"), main_rs))
        .and_then(|()| write_if_changed(src_dir.join("user_model.rs"), &source))
    {
        eprintln!("error: failed writing runner sources: {e}");
        return ExitCode::from(3);
    }

    let ws_lock = fabio_workspace.join("Cargo.lock");
    let runner_lock = runner_dir.join("Cargo.lock");
    if ws_lock.is_file() && !runner_lock.is_file() {
        let _ = std::fs::copy(&ws_lock, &runner_lock);
    }

    let mut build_cmd = Command::new("cargo");
    build_cmd
        .arg("build")
        .arg("--manifest-path")
        .arg(runner_dir.join("Cargo.toml"))
        .arg("--quiet")
        .env("CARGO_TARGET_DIR", &shared_target);
    match build_cmd.status() {
        Ok(status) if status.success() => {}
        Ok(_) => return ExitCode::from(2), // Rust compile error
        Err(e) => {
            eprintln!("error: failed invoking cargo: {e}");
            return ExitCode::from(3);
        }
    }

    let bin_path = shared_target.join("debug").join("fabio-user-runner");
    match Command::new(&bin_path).args(action_args).status() {
        Ok(status) => match status.code() {
            Some(0) => ExitCode::SUCCESS,
            Some(code) => ExitCode::from(code as u8),
            None => ExitCode::from(3),
        },
        Err(e) => {
            eprintln!("error: failed executing {}: {e}", bin_path.display());
            ExitCode::from(3)
        }
    }
}
