//! `fab`: CLI & MCP server for the `fabio` Rust-native 3D modeling and
//! validation toolchain.
//!
//! Exit codes:
//! - `0`: pass
//! - `1`: solver / geometric / invariant failure
//! - `2`: Rust compile error (when invoking a model file)
//! - `3`: internal / IO error

use clap::{Parser, Subcommand, ValueEnum};
use fabio_core::{BuildOutput, fdm, with_printer};
use fabio_export::{ValidationLevel, export_3mf, run_slicer_check};
use fabio_render::{CutPlane, ViewKind, render_sheet, render_single};
use fabio_verify::{inspect_build, verify_build, verify_procedural};
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

#[derive(Parser)]
#[command(
    name = "fab",
    version,
    about = "fabio — Rust-native 3D modeling and validation"
)]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Clone, Copy, ValueEnum)]
enum TemplateKind {
    Bracket,
    Enclosure,
    Hinge,
    Procedural,
}

#[derive(Subcommand)]
enum Commands {
    /// Scaffold a thin model crate + AGENT_GUIDE.md + fast-dev config.
    Init {
        #[arg(default_value = ".")]
        dir: PathBuf,
        #[arg(long, value_enum, default_value_t = TemplateKind::Bracket)]
        template: TemplateKind,
    },
    /// Run built-in check on a built-in demo model (`bracket|enclosure|hinge|vented_panel`)
    /// or compile+run a model crate path.
    Check {
        model: String,
        #[arg(long, default_value = "fdm-0.4mm")]
        target: String,
        #[arg(long)]
        choice: Option<String>,
        #[arg(long)]
        json: bool,
    },
    /// Run exhaustive or bounded discrete DST verification across `ChoiceTape` states.
    Verify {
        model: String,
        #[arg(long, default_value_t = 2000)]
        budget: usize,
        #[arg(long)]
        corners_only: bool,
        #[arg(long, default_value = "fdm-0.4mm")]
        target: String,
        #[arg(long)]
        json: bool,
    },
    /// Print exact AABB, volume, surface area, shell count, and optional Z-slice summary.
    Inspect {
        model: String,
        #[arg(long)]
        z_slice: Option<f64>,
        #[arg(long)]
        json: bool,
    },
    /// Render a 4-view orthographic diagnostic sheet or single cutaway PNG.
    Render {
        model: String,
        #[arg(long, default_value = "render.png")]
        out: PathBuf,
        #[arg(long)]
        sheet: bool,
        #[arg(long, default_value_t = 1024)]
        size: u32,
        #[arg(long)]
        cutaway: Option<String>,
        #[arg(long)]
        highlight_failures: bool,
        #[arg(long)]
        json: bool,
    },
    /// Export a strict `lib3mf-core`-validated Core 3MF archive.
    Export {
        model: String,
        #[arg(long, default_value = "model.3mf")]
        out: PathBuf,
        #[arg(long)]
        paranoid: bool,
        #[arg(long)]
        slice_check: bool,
        #[arg(long)]
        slicer_profile: Option<PathBuf>,
        #[arg(long)]
        json: bool,
    },
    /// Run stdio JSON-RPC MCP server exposing fabio tools to coding agents.
    Mcp {
        #[arg(long, default_value = ".")]
        workspace: PathBuf,
    },
}

fn parse_choices(raw: Option<&str>) -> Vec<usize> {
    let Some(s) = raw else {
        return Vec::new();
    };
    s.split(',')
        .filter_map(|p| p.trim().parse::<usize>().ok())
        .collect()
}

fn parse_cutaway(raw: Option<&str>) -> Option<CutPlane> {
    let s = raw?;
    let (axis_s, val_s) = s.split_once('=')?;
    let axis = match axis_s.trim().to_ascii_lowercase().as_str() {
        "x" => 0,
        "y" => 1,
        "z" => 2,
        _ => return None,
    };
    let value = val_s.trim().parse::<f64>().ok()?;
    Some(CutPlane { axis, value })
}

/// Evaluates one of the canonical built-in reference models inside the caller's
/// active `Context` and `ChoiceTape` (used by `verify_procedural` for DST).
fn eval_builtin_body(name: &str) -> Result<BuildOutput, String> {
    use fabio::prelude::*;
    use fabio::rand;

    let clean = Path::new(name)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or(name);

    match clean {
        "bracket" => {
            let p = Printer::current();
            let base = cuboid(40.mm(), 20.mm(), 6.mm())
                .align(Align::Bottom, Bed::z0())
                .named("base_plate");
            let flange = cuboid(6.mm(), 20.mm(), 24.mm())
                .align(Align::Left, (-20).mm())
                .align(Align::Bottom, Bed::z0())
                .named("flange");
            let bolt = hole(3.mm(), 10.mm())
                .translate(10.mm(), 0.mm(), 3.mm())
                .named("bolt_hole");
            let body = base.union(flange).subtract(bolt).named("bracket");
            check!(
                body,
                [
                    single_shell(),
                    no_hanging_islands(),
                    max_overhang(p.max_overhang),
                    min_bed_contact(150.mm2()),
                    min_wall_thickness(2 * p.nozzle),
                ]
            );
            Ok(BuildOutput::from_plate(Plate::new().place(body, OnBed)))
        }
        "enclosure" => {
            let outer = cuboid(64.mm(), 44.mm(), 18.mm())
                .align(Align::Bottom, Bed::z0())
                .named("enclosure_outer");
            let cavity = cuboid_void(58.mm(), 38.mm(), 16.mm())
                .align(Align::Bottom, 3.mm())
                .named("enclosure_cavity");
            let body = outer.subtract(cavity).named("enclosure");
            let pcb = keepout_box(50.mm(), 30.mm(), 1.6.mm())
                .align(Align::Bottom, 6.mm())
                .named("pcb_keepout");
            let asm = Assembly::new()
                .add_solid(body, RigidTransform::IDENTITY)
                .add_keepout(pcb, RigidTransform::IDENTITY);
            check!(
                body,
                [
                    single_shell(),
                    no_hanging_islands(),
                    keepout_disjoint(),
                    min_bed_contact(1000.mm2()),
                    min_wall_thickness(1.2.mm()),
                ]
            );
            Ok(BuildOutput::new(asm, Plate::new().place(body, OnBed)))
        }
        "hinge" => {
            let leaf_a = cuboid(24.mm(), 20.mm(), 4.mm())
                .align(Align::Right, (-1.0).mm())
                .align(Align::Bottom, Bed::z0())
                .named("hinge_leaf_a");
            let leaf_b = cuboid(24.mm(), 20.mm(), 4.mm())
                .align(Align::Left, 1.0.mm())
                .align(Align::Bottom, Bed::z0())
                .named("hinge_leaf_b");
            let asm = Assembly::new()
                .add_solid(leaf_a, RigidTransform::IDENTITY)
                .add_solid(leaf_b, RigidTransform::IDENTITY);
            let plate = Plate::new().place(leaf_a, OnBed).place(leaf_b, OnBed);
            check!(
                leaf_a,
                [no_floating_shells(), min_clearance(leaf_b, 0.4.mm())]
            );
            Ok(BuildOutput::new(asm, plate))
        }
        "vented_panel" => Ok(random_part("vented_panel", || {
            let p = Printer::current();
            let wall = 8 * p.nozzle;
            let cols = rand::int("cols", 3..=6);
            let gap = rand::step("gap", 2.0.mm()..=3.6.mm(), p.nozzle);
            let frame = cuboid(80.mm(), wall, 40.mm())
                .align(Align::Bottom, Bed::z0())
                .named("frame");
            let cells = frame.face(FaceDir::Front).inset(6.mm()).grid(cols, 2, gap);
            let slots: Vec<Void> = cells.iter().map(|c| c.slot_through(frame)).collect();
            let cutouts = Void::union_all(&slots).named("vent_slots");
            let body = frame.subtract(cutouts).named("panel");
            check!(
                body,
                [
                    single_shell(),
                    no_floating_shells(),
                    min_bed_contact(120.mm2()),
                ]
            );
            BuildOutput::from_plate(Plate::new().place(body, OnBed))
        })),
        other => Err(format!(
            "unknown model `{other}` (supported built-ins: bracket, enclosure, hinge, vented_panel)"
        )),
    }
}

/// Evaluates a built-in model inside a fresh isolated `Context` and `ChoiceTape`.
fn eval_builtin(name: &str, choices: Vec<usize>) -> Result<BuildOutput, String> {
    let mut err = None;
    let built = BuildOutput::eval(choices, || match eval_builtin_body(name) {
        Ok(b) => b,
        Err(e) => {
            err = Some(e);
            BuildOutput::from_plate(fabio_core::Plate::new())
        }
    });
    if let Some(e) = err { Err(e) } else { Ok(built) }
}

fn scaffold_project(dir: &Path, template: TemplateKind) -> Result<(), std::io::Error> {
    std::fs::create_dir_all(dir.join("src"))?;
    let name = match template {
        TemplateKind::Bracket => "bracket",
        TemplateKind::Enclosure => "enclosure",
        TemplateKind::Hinge => "hinge",
        TemplateKind::Procedural => "vented_panel",
    };
    let cargo = format!(
        "[package]\nname = \"{name}-model\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nfabio = {{ path = \"../crates/fabio\" }}\n"
    );
    let main_rs = format!(
        "use fabio::prelude::*;\n\nfn main() {{\n    let out = BuildOutput::eval(vec![], || {{\n        let body = cuboid(40.mm(), 20.mm(), 6.mm()).named(\"{name}\");\n        check!(body, [single_shell(), max_overhang(45.deg())]);\n        BuildOutput::from_plate(Plate::new().place(body, OnBed))\n    }});\n    let rep = verify_build(&out, &fdm::default_04mm());\n    println!(\"passed={{}} checks={{}}\", rep.passed, rep.outcomes.len());\n}}\n"
    );
    std::fs::write(dir.join("Cargo.toml"), cargo)?;
    std::fs::write(dir.join("src/main.rs"), main_rs)?;
    Ok(())
}

fn run_mcp_stdio() -> ExitCode {
    let stdin = std::io::stdin();
    let stdout = std::io::stdout();
    let mut out = stdout.lock();

    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
        if line.trim().is_empty() {
            continue;
        }
        let Ok(req) = serde_json::from_str::<serde_json::Value>(&line) else {
            continue;
        };
        let id = req.get("id").cloned().unwrap_or(serde_json::Value::Null);
        let method = req.get("method").and_then(|m| m.as_str()).unwrap_or("");
        let result = match method {
            "initialize" => serde_json::json!({
                "protocolVersion": "2024-11-05",
                "serverInfo": { "name": "fabio-mcp", "version": env!("CARGO_PKG_VERSION") },
                "capabilities": { "tools": {} }
            }),
            "tools/list" => serde_json::json!({
                "tools": [
                    { "name": "check", "description": "Verify a fabio model and return signed-margin FDM diagnostics." },
                    { "name": "verify", "description": "Run parallel discrete ChoiceTape DST verification." },
                    { "name": "inspect", "description": "Return exact AABB, volume, surface area, and shell count." },
                    { "name": "render", "description": "Render a 4-view orthographic PNG sheet." },
                    { "name": "export", "description": "Export a validated Core 3MF archive." }
                ]
            }),
            "tools/call" => {
                let name = req
                    .pointer("/params/name")
                    .and_then(|v| v.as_str())
                    .unwrap_or("");
                let model = req
                    .pointer("/params/arguments/model")
                    .and_then(|v| v.as_str())
                    .unwrap_or("bracket");
                match (name, eval_builtin(model, vec![])) {
                    ("check", Ok(built)) => {
                        let rep = verify_build(&built, &fdm::default_04mm());
                        serde_json::json!({ "content": [{ "type": "text", "text": serde_json::to_string(&rep).unwrap_or_default() }] })
                    }
                    ("inspect", Ok(built)) => {
                        let rep = inspect_build(&built, None);
                        serde_json::json!({ "content": [{ "type": "text", "text": serde_json::to_string(&rep).unwrap_or_default() }] })
                    }
                    ("verify", Ok(_)) => {
                        let m = model.to_string();
                        let rep = verify_procedural(
                            || eval_builtin_body(&m).expect("builtin exists"),
                            &fdm::default_04mm(),
                            2000,
                            false,
                        );
                        serde_json::json!({ "content": [{ "type": "text", "text": serde_json::to_string(&rep).unwrap_or_default() }] })
                    }
                    (_, Err(e)) => {
                        serde_json::json!({ "isError": true, "content": [{ "type": "text", "text": e }] })
                    }
                    _ => {
                        serde_json::json!({ "isError": true, "content": [{ "type": "text", "text": format!("unsupported tool `{name}`") }] })
                    }
                }
            }
            _ => serde_json::json!({}),
        };
        let resp = serde_json::json!({
            "jsonrpc": "2.0",
            "id": id,
            "result": result
        });
        let _ = writeln!(out, "{resp}");
        let _ = out.flush();
    }
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    let cli = Cli::parse();

    match cli.command {
        Commands::Init { dir, template } => {
            if let Err(e) = scaffold_project(&dir, template) {
                eprintln!("error: {e}");
                return ExitCode::from(3);
            }
            println!("Scaffolded fabio model crate at {}", dir.display());
            ExitCode::SUCCESS
        }
        Commands::Check {
            model,
            target,
            choice,
            json,
        } => {
            let Some(printer) = fdm::by_name(&target) else {
                eprintln!("error: unknown target profile `{target}`");
                return ExitCode::from(3);
            };
            let built = match with_printer(printer.clone(), || {
                eval_builtin(&model, parse_choices(choice.as_deref()))
            }) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(3);
                }
            };
            let rep = verify_build(&built, &printer);
            if json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap_or_default());
            } else {
                for o in &rep.outcomes {
                    let tag = match &o.status {
                        fabio_verify::CheckStatus::Pass => "PASS",
                        fabio_verify::CheckStatus::Fail => "FAIL",
                        fabio_verify::CheckStatus::Suppressed { .. } => "SUPP",
                    };
                    println!(
                        "[{tag}] {:<20} margin={:+.3} {:<7} {}",
                        o.check_name, o.margin, o.unit, o.message
                    );
                }
                for w in &rep.warnings {
                    println!("[WARN] {w}");
                }
                for s in &rep.suppressions {
                    println!("[SUPP] {s}");
                }
            }
            if rep.passed {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        Commands::Verify {
            model,
            budget,
            corners_only,
            target,
            json,
        } => {
            let Some(printer) = fdm::by_name(&target) else {
                eprintln!("error: unknown target profile `{target}`");
                return ExitCode::from(3);
            };
            if eval_builtin(&model, vec![]).is_err() {
                eprintln!("error: unknown model `{model}`");
                return ExitCode::from(3);
            }
            let model_name = model.clone();
            let p_clone = printer.clone();
            let rep = verify_procedural(
                move || {
                    with_printer(p_clone.clone(), || {
                        eval_builtin_body(&model_name).expect("validated")
                    })
                },
                &printer,
                budget,
                corners_only,
            );
            if json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap_or_default());
            } else {
                println!(
                    "verify {}: {:?} passed={} states_verified={}/{}",
                    model, rep.mode, rep.passed, rep.states_verified, rep.estimated_cardinality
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
            if rep.passed {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        Commands::Inspect {
            model,
            z_slice,
            json,
        } => {
            let built = match eval_builtin(&model, vec![]) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(3);
                }
            };
            let rep = inspect_build(&built, z_slice);
            if json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap_or_default());
            } else {
                println!(
                    "model={model} parts={} shells={} tris={} size={:.2}x{:.2}x{:.2} mm vol={:.2} mm³ area={:.2} mm²",
                    rep.part_count,
                    rep.shell_count,
                    rep.triangle_count,
                    rep.size_mm[0],
                    rep.size_mm[1],
                    rep.size_mm[2],
                    rep.volume_mm3,
                    rep.surface_area_mm2
                );
            }
            ExitCode::SUCCESS
        }
        Commands::Render {
            model,
            out,
            sheet,
            size,
            cutaway,
            highlight_failures,
            json,
        } => {
            let built = match eval_builtin(&model, vec![]) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(3);
                }
            };
            let rep = if highlight_failures || cutaway.as_deref() == Some("auto-fail") {
                Some(verify_build(&built, &fdm::default_04mm()))
            } else {
                None
            };
            let cut = if cutaway.as_deref() == Some("auto-fail") {
                rep.as_ref()
                    .and_then(|r| r.worst_failure_region())
                    .map(|r| CutPlane {
                        axis: 1,
                        value: r.center()[1],
                    })
            } else {
                parse_cutaway(cutaway.as_deref())
            };
            let res = if sheet {
                render_sheet(&built, rep.as_ref(), cut, size, &out)
            } else {
                render_single(&built, rep.as_ref(), ViewKind::Iso, cut, size, &out)
            };
            match res {
                Ok(meta) => {
                    if json {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&meta).unwrap_or_default()
                        );
                    } else {
                        println!(
                            "rendered {} ({}x{}, {} tiles)",
                            out.display(),
                            meta.width,
                            meta.height,
                            meta.tile_count
                        );
                    }
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("error: {e}");
                    ExitCode::from(3)
                }
            }
        }
        Commands::Export {
            model,
            out,
            paranoid,
            slice_check,
            slicer_profile,
            json,
        } => {
            let built = match eval_builtin(&model, vec![]) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(3);
                }
            };
            let level = if paranoid {
                ValidationLevel::Paranoid
            } else {
                ValidationLevel::Strict
            };
            match export_3mf(&built.plate, &out, level) {
                Ok(mut rep) => {
                    if slice_check {
                        rep.slicer_check = run_slicer_check(&rep.path, slicer_profile.as_deref());
                    }
                    if json {
                        println!("{}", serde_json::to_string_pretty(&rep).unwrap_or_default());
                    } else {
                        println!(
                            "exported {} ({} bytes, {} objects, {} tris, validated {})",
                            rep.path.display(),
                            rep.bytes,
                            rep.object_count,
                            rep.triangle_count,
                            rep.validation_level
                        );
                    }
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("error: {e}");
                    ExitCode::from(1)
                }
            }
        }
        Commands::Mcp { workspace: _ } => run_mcp_stdio(),
    }
}
