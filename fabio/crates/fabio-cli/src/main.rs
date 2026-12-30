//! `fab`: CLI & MCP server for the `fabio` Rust-native 3D modeling and
//! validation toolchain.
//!
//! Exit codes:
//! - `0`: pass
//! - `1`: solver / geometric / invariant failure
//! - `2`: Rust compile error (when invoking an external `.rs` model file)
//! - `3`: internal / IO error

mod runner;

use clap::{Parser, Subcommand, ValueEnum};
use fabio_core::{BuildOutput, fdm, with_printer};
use fabio_export::{ValidationLevel, export_3mf, export_stl, run_slicer_check};
use fabio_render::{CutPlane, ViewKind, render_seed_grid, render_sheet, render_single};
use fabio_verify::{inspect_build_filtered, verify_build, verify_procedural};
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const AGENT_GUIDE_MD: &str = include_str!("../../../docs/AGENT_GUIDE.md");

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
    /// Run checks on a built-in demo (`bracket|enclosure|hinge|vented_panel`)
    /// or compile+run an external `.rs` model file defining `pub fn build() -> BuildOutput`.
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
    /// Print exact AABB, volume, surface area, volumetric CoM, shell count,
    /// per-part summaries, optional Z-slice, and optional pairwise distance.
    Inspect {
        model: String,
        #[arg(long)]
        part: Option<String>,
        #[arg(long)]
        z_slice: Option<f64>,
        /// Pairwise distance between two named parts (`part_a,part_b`).
        #[arg(long)]
        distance: Option<String>,
        #[arg(long)]
        choice: Option<String>,
        #[arg(long)]
        json: bool,
    },
    /// Render a 4-view orthographic diagnostic sheet, single cutaway, or `--seed-grid` PNG.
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
        /// Render an N-tile isometric variant contact sheet.
        #[arg(long)]
        seed_grid: Option<usize>,
        #[arg(long)]
        choice: Option<String>,
        #[arg(long)]
        highlight_failures: bool,
        #[arg(long)]
        json: bool,
    },
    /// Export a strict `lib3mf-core`-validated Core 3MF (or `.stl`) archive.
    Export {
        model: String,
        #[arg(long, default_value = "model.3mf")]
        out: PathBuf,
        #[arg(long, default_value = "fdm-0.4mm")]
        target: String,
        #[arg(long)]
        choice: Option<String>,
        #[arg(long)]
        paranoid: bool,
        #[arg(long)]
        slice_check: bool,
        #[arg(long)]
        slicer_profile: Option<PathBuf>,
        #[arg(long)]
        json: bool,
    },
    /// Run stdio JSON-RPC MCP server exposing fabio tools and AGENT_GUIDE.md.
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
            let bolt = hole(3.mm().rad(), 10.mm())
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
            "unknown model `{other}` (pass a path to a `.rs` file defining `pub fn build() -> BuildOutput`, or a built-in: bracket, enclosure, hinge, vented_panel)"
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

fn template_source(template: TemplateKind) -> (&'static str, &'static str) {
    match template {
        TemplateKind::Bracket => (
            "bracket",
            r#"use fabio::prelude::*;

pub fn build() -> BuildOutput {
    let p = Printer::current();
    let base = cuboid(40.mm(), 20.mm(), 6.mm())
        .align(Align::Bottom, Bed::z0())
        .named("base_plate");
    let flange = cuboid(6.mm(), 20.mm(), 24.mm())
        .align(Align::Left, (-20).mm())
        .align(Align::Bottom, Bed::z0())
        .named("flange");
    let bolt = hole(3.mm().rad(), 10.mm())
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
    BuildOutput::from_plate(Plate::new().place(body, OnBed))
}

fn main() {
    let out = BuildOutput::eval(vec![], build);
    let rep = verify_build(&out, &fdm::default_04mm());
    print!("{}", rep.format_human(&out.provenance));
}
"#,
        ),
        TemplateKind::Enclosure => (
            "enclosure",
            r#"use fabio::prelude::*;

pub fn build() -> BuildOutput {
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
    BuildOutput::new(asm, Plate::new().place(body, OnBed))
}

fn main() {
    let out = BuildOutput::eval(vec![], build);
    let rep = verify_build(&out, &fdm::default_04mm());
    print!("{}", rep.format_human(&out.provenance));
}
"#,
        ),
        TemplateKind::Hinge => (
            "hinge",
            r#"use fabio::prelude::*;

pub fn build() -> BuildOutput {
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
    check!(leaf_a, [no_floating_shells(), min_clearance(leaf_b, 0.4.mm())]);
    BuildOutput::new(asm, plate)
}

fn main() {
    let out = BuildOutput::eval(vec![], build);
    let rep = verify_build(&out, &fdm::default_04mm());
    print!("{}", rep.format_human(&out.provenance));
}
"#,
        ),
        TemplateKind::Procedural => (
            "vented_panel",
            r#"use fabio::prelude::*;
use fabio::rand;

pub fn build() -> BuildOutput {
    random_part("vented_panel", || {
        let p = Printer::current();
        let wall = 8 * p.nozzle;
        let cols = rand::int("cols", 3..=6);
        let gap = rand::step("gap", 2.0.mm()..=3.6.mm(), p.nozzle);
        let frame = cuboid(80.mm(), wall, 40.mm())
            .align(Align::Bottom, Bed::z0())
            .named("frame");
        let cells = frame.face(FaceDir::Front).inset(6.mm()).grid(cols, 2, gap);
        let slots: Vec<Void> = cells.iter().map(|c| c.slot_through(frame)).collect();
        let body = frame.subtract(Void::union_all(&slots).named("vent_slots")).named("panel");
        check!(body, [single_shell(), no_floating_shells(), min_bed_contact(120.mm2())]);
        BuildOutput::from_plate(Plate::new().place(body, OnBed))
    })
}

fn main() {
    let rep = fabio::verify::verify_procedural(build, &fdm::default_04mm(), 2000, false);
    println!("verify {:?} passed={} states={}", rep.mode, rep.passed, rep.states_verified);
}
"#,
        ),
    }
}

fn scaffold_project(dir: &Path, template: TemplateKind) -> Result<(), std::io::Error> {
    std::fs::create_dir_all(dir.join("src"))?;
    let (name, main_rs) = template_source(template);
    let fabio_path = runner::resolve_fabio_crate_dir()
        .to_string_lossy()
        .replace('\\', "\\\\");
    let cargo = format!(
        "[package]\nname = \"{name}-model\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nfabio = {{ path = \"{fabio_path}\" }}\n\n[profile.dev]\nopt-level = 0\n\n[profile.dev.package.\"*\"]\nopt-level = 2\n"
    );
    std::fs::write(dir.join("Cargo.toml"), cargo)?;
    std::fs::write(dir.join("src/main.rs"), main_rs)?;
    std::fs::write(dir.join("AGENT_GUIDE.md"), AGENT_GUIDE_MD)?;
    Ok(())
}

/// Handles a single JSON-RPC 2.0 MCP message. Returns `None` for notifications
/// (messages without an `"id"` field, per JSON-RPC 2.0).
fn handle_mcp_request(req: &serde_json::Value) -> Option<serde_json::Value> {
    let id = req.get("id")?.clone();
    let method = req.get("method").and_then(|m| m.as_str()).unwrap_or("");

    let result = match method {
        "initialize" => serde_json::json!({
            "protocolVersion": "2024-11-05",
            "serverInfo": { "name": "fabio-mcp", "version": env!("CARGO_PKG_VERSION") },
            "capabilities": {
                "tools": {},
                "resources": {}
            }
        }),
        "resources/list" => serde_json::json!({
            "resources": [{
                "uri": "fabio://docs/AGENT_GUIDE.md",
                "name": "fabio Agent Guide",
                "description": "Concise eDSL, FDM invariant, solver, and CLI reference for fabio.",
                "mimeType": "text/markdown"
            }]
        }),
        "resources/read" => {
            let uri = req
                .pointer("/params/uri")
                .and_then(|v| v.as_str())
                .unwrap_or("");
            if uri == "fabio://docs/AGENT_GUIDE.md" {
                serde_json::json!({
                    "contents": [{
                        "uri": uri,
                        "mimeType": "text/markdown",
                        "text": AGENT_GUIDE_MD
                    }]
                })
            } else {
                return Some(serde_json::json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "error": { "code": -32602, "message": format!("unknown resource `{uri}`") }
                }));
            }
        }
        "tools/list" => serde_json::json!({
            "tools": [
                {
                    "name": "check",
                    "description": "Verify a fabio model and return signed-margin FDM diagnostics.",
                    "inputSchema": {
                        "type": "object",
                        "properties": {
                            "model": { "type": "string", "description": "Built-in model name (bracket|enclosure|hinge|vented_panel)" },
                            "target": { "type": "string", "default": "fdm-0.4mm" },
                            "choice": { "type": "string", "description": "Optional comma-separated ChoiceTape indices" }
                        },
                        "required": ["model"]
                    }
                },
                {
                    "name": "verify",
                    "description": "Run parallel discrete ChoiceTape DST verification.",
                    "inputSchema": {
                        "type": "object",
                        "properties": {
                            "model": { "type": "string" },
                            "budget": { "type": "integer", "default": 2000 },
                            "corners_only": { "type": "boolean", "default": false },
                            "target": { "type": "string", "default": "fdm-0.4mm" }
                        },
                        "required": ["model"]
                    }
                },
                {
                    "name": "inspect",
                    "description": "Return exact AABB, volume, surface area, volumetric CoM, per-part stats, Z-slice, and pairwise distance.",
                    "inputSchema": {
                        "type": "object",
                        "properties": {
                            "model": { "type": "string" },
                            "part": { "type": "string" },
                            "z_slice": { "type": "number" },
                            "distance": { "type": "string", "description": "part_a,part_b" }
                        },
                        "required": ["model"]
                    }
                },
                {
                    "name": "render",
                    "description": "Render a 4-view orthographic PNG sheet or single cutaway PNG.",
                    "inputSchema": {
                        "type": "object",
                        "properties": {
                            "model": { "type": "string" },
                            "out": { "type": "string", "default": "render.png" },
                            "sheet": { "type": "boolean", "default": true },
                            "size": { "type": "integer", "default": 512 },
                            "cutaway": { "type": "string" }
                        },
                        "required": ["model"]
                    }
                },
                {
                    "name": "export",
                    "description": "Export a validated Core 3MF (or binary STL) archive.",
                    "inputSchema": {
                        "type": "object",
                        "properties": {
                            "model": { "type": "string" },
                            "out": { "type": "string", "default": "model.3mf" },
                            "paranoid": { "type": "boolean", "default": false }
                        },
                        "required": ["model"]
                    }
                }
            ]
        }),
        "tools/call" => {
            let name = req
                .pointer("/params/name")
                .and_then(|v| v.as_str())
                .unwrap_or("");
            let args = req.pointer("/params/arguments");
            let model = args
                .and_then(|a| a.get("model"))
                .and_then(|v| v.as_str())
                .unwrap_or("bracket");
            let target = args
                .and_then(|a| a.get("target"))
                .and_then(|v| v.as_str())
                .unwrap_or("fdm-0.4mm");
            let choice = args.and_then(|a| a.get("choice")).and_then(|v| v.as_str());
            let printer = fdm::by_name(target).unwrap_or_else(fdm::default_04mm);

            match (
                name,
                with_printer(printer.clone(), || {
                    eval_builtin(model, parse_choices(choice))
                }),
            ) {
                ("check", Ok(built)) => {
                    let rep = verify_build(&built, &printer);
                    serde_json::json!({ "content": [{ "type": "text", "text": serde_json::to_string(&rep).unwrap_or_default() }] })
                }
                ("inspect", Ok(built)) => {
                    let part = args.and_then(|a| a.get("part")).and_then(|v| v.as_str());
                    let z_slice = args.and_then(|a| a.get("z_slice")).and_then(|v| v.as_f64());
                    let dist = args
                        .and_then(|a| a.get("distance"))
                        .and_then(|v| v.as_str());
                    let pair = dist.and_then(|s| s.split_once(','));
                    let rep = inspect_build_filtered(&built, part, z_slice, pair);
                    serde_json::json!({ "content": [{ "type": "text", "text": serde_json::to_string(&rep).unwrap_or_default() }] })
                }
                ("verify", Ok(_)) => {
                    let budget = args
                        .and_then(|a| a.get("budget"))
                        .and_then(|v| v.as_u64())
                        .unwrap_or(2000) as usize;
                    let corners_only = args
                        .and_then(|a| a.get("corners_only"))
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false);
                    let m = model.to_string();
                    let p_clone = printer.clone();
                    let rep = verify_procedural(
                        move || {
                            with_printer(p_clone.clone(), || {
                                eval_builtin_body(&m).expect("builtin exists")
                            })
                        },
                        &printer,
                        budget,
                        corners_only,
                    );
                    serde_json::json!({ "content": [{ "type": "text", "text": serde_json::to_string(&rep).unwrap_or_default() }] })
                }
                ("render", Ok(built)) => {
                    let out_path = PathBuf::from(
                        args.and_then(|a| a.get("out"))
                            .and_then(|v| v.as_str())
                            .unwrap_or("render.png"),
                    );
                    let sheet = args
                        .and_then(|a| a.get("sheet"))
                        .and_then(|v| v.as_bool())
                        .unwrap_or(true);
                    let size = args
                        .and_then(|a| a.get("size"))
                        .and_then(|v| v.as_u64())
                        .unwrap_or(512) as u32;
                    let cutaway_raw = args.and_then(|a| a.get("cutaway")).and_then(|v| v.as_str());
                    let rep = Some(verify_build(&built, &printer));
                    let cut = if cutaway_raw == Some("auto-fail") {
                        rep.as_ref()
                            .and_then(|r| r.worst_failure_region())
                            .map(|r| CutPlane {
                                axis: 1,
                                value: r.center()[1],
                            })
                    } else {
                        parse_cutaway(cutaway_raw)
                    };
                    let res = if sheet {
                        render_sheet(&built, rep.as_ref(), cut, size, &out_path)
                    } else {
                        render_single(&built, rep.as_ref(), ViewKind::Iso, cut, size, &out_path)
                    };
                    match res {
                        Ok(meta) => {
                            serde_json::json!({ "content": [{ "type": "text", "text": serde_json::to_string(&meta).unwrap_or_default() }] })
                        }
                        Err(e) => {
                            serde_json::json!({ "isError": true, "content": [{ "type": "text", "text": e.to_string() }] })
                        }
                    }
                }
                ("export", Ok(built)) => {
                    let out_path = PathBuf::from(
                        args.and_then(|a| a.get("out"))
                            .and_then(|v| v.as_str())
                            .unwrap_or("model.3mf"),
                    );
                    let paranoid = args
                        .and_then(|a| a.get("paranoid"))
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false);
                    let is_stl = out_path
                        .extension()
                        .and_then(|e| e.to_str())
                        .is_some_and(|e| e.eq_ignore_ascii_case("stl"));
                    let res = if is_stl {
                        export_stl(&built.plate, &out_path)
                    } else {
                        let level = if paranoid {
                            ValidationLevel::Paranoid
                        } else {
                            ValidationLevel::Strict
                        };
                        export_3mf(&built.plate, &out_path, level)
                    };
                    match res {
                        Ok(rep) => {
                            serde_json::json!({ "content": [{ "type": "text", "text": serde_json::to_string(&rep).unwrap_or_default() }] })
                        }
                        Err(e) => {
                            serde_json::json!({ "isError": true, "content": [{ "type": "text", "text": e.to_string() }] })
                        }
                    }
                }
                (_, Err(e)) => {
                    serde_json::json!({ "isError": true, "content": [{ "type": "text", "text": e }] })
                }
                _ => {
                    serde_json::json!({ "isError": true, "content": [{ "type": "text", "text": format!("unsupported tool `{name}`") }] })
                }
            }
        }
        other => {
            return Some(serde_json::json!({
                "jsonrpc": "2.0",
                "id": id,
                "error": { "code": -32601, "message": format!("method not found: {other}") }
            }));
        }
    };

    Some(serde_json::json!({
        "jsonrpc": "2.0",
        "id": id,
        "result": result
    }))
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
        if let Some(resp) = handle_mcp_request(&req) {
            let _ = writeln!(out, "{resp}");
            let _ = out.flush();
        }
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
            if runner::is_external_rs_file(&model) {
                let mut args = vec!["check".to_string(), "--target".to_string(), target];
                if let Some(c) = choice {
                    args.push("--choice".to_string());
                    args.push(c);
                }
                if json {
                    args.push("--json".to_string());
                }
                return runner::run_external_model_file(Path::new(&model), &args);
            }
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
                print!("{}", rep.format_human(&built.provenance));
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
            if runner::is_external_rs_file(&model) {
                let mut args = vec![
                    "verify".to_string(),
                    "--budget".to_string(),
                    budget.to_string(),
                    "--target".to_string(),
                    target,
                ];
                if corners_only {
                    args.push("--corners-only".to_string());
                }
                if json {
                    args.push("--json".to_string());
                }
                return runner::run_external_model_file(Path::new(&model), &args);
            }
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
            part,
            z_slice,
            distance,
            choice,
            json,
        } => {
            if runner::is_external_rs_file(&model) {
                let mut args = vec!["inspect".to_string()];
                if let Some(p) = part {
                    args.push("--part".to_string());
                    args.push(p);
                }
                if let Some(z) = z_slice {
                    args.push("--z-slice".to_string());
                    args.push(z.to_string());
                }
                if let Some(d) = distance {
                    args.push("--distance".to_string());
                    args.push(d);
                }
                if let Some(c) = choice {
                    args.push("--choice".to_string());
                    args.push(c);
                }
                if json {
                    args.push("--json".to_string());
                }
                return runner::run_external_model_file(Path::new(&model), &args);
            }
            let built = match eval_builtin(&model, parse_choices(choice.as_deref())) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(3);
                }
            };
            let pair = distance.as_deref().and_then(|s| s.split_once(','));
            let rep = inspect_build_filtered(&built, part.as_deref(), z_slice, pair);
            if json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap_or_default());
            } else {
                println!(
                    "model={model} parts={} shells={} tris={} size={:.2}x{:.2}x{:.2} mm vol={:.2} mm³ area={:.2} mm² com=({:.2},{:.2},{:.2})",
                    rep.part_count,
                    rep.shell_count,
                    rep.triangle_count,
                    rep.size_mm[0],
                    rep.size_mm[1],
                    rep.size_mm[2],
                    rep.volume_mm3,
                    rep.surface_area_mm2,
                    rep.center_of_mass_mm[0],
                    rep.center_of_mass_mm[1],
                    rep.center_of_mass_mm[2],
                );
                if let Some(pd) = &rep.pairwise_distance {
                    println!(
                        "  distance({}, {}) = {:.3} mm (overlap {:.3} mm³)",
                        pd.part_a, pd.part_b, pd.distance_mm, pd.overlap_mm3
                    );
                }
            }
            ExitCode::SUCCESS
        }
        Commands::Render {
            model,
            out,
            sheet,
            size,
            cutaway,
            seed_grid,
            choice,
            highlight_failures,
            json,
        } => {
            if runner::is_external_rs_file(&model) {
                let mut args = vec![
                    "render".to_string(),
                    "--out".to_string(),
                    out.to_string_lossy().to_string(),
                    "--size".to_string(),
                    size.to_string(),
                ];
                if sheet {
                    args.push("--sheet".to_string());
                }
                if let Some(c) = cutaway {
                    args.push("--cutaway".to_string());
                    args.push(c);
                }
                if let Some(n) = seed_grid {
                    args.push("--seed-grid".to_string());
                    args.push(n.to_string());
                }
                if let Some(c) = choice {
                    args.push("--choice".to_string());
                    args.push(c);
                }
                if highlight_failures {
                    args.push("--highlight-failures".to_string());
                }
                if json {
                    args.push("--json".to_string());
                }
                return runner::run_external_model_file(Path::new(&model), &args);
            }
            if let Some(n) = seed_grid {
                let mut variants = Vec::new();
                for i in 0..n.max(1) {
                    let built = match eval_builtin(&model, vec![i]) {
                        Ok(b) => b,
                        Err(e) => {
                            eprintln!("error: {e}");
                            return ExitCode::from(3);
                        }
                    };
                    let rep = Some(verify_build(&built, &fdm::default_04mm()));
                    let lbl = format!("VAR {}", i + 1);
                    variants.push((lbl, built, rep));
                }
                match render_seed_grid(&variants, (size / 3).max(160), &out) {
                    Ok(meta) => {
                        if json {
                            println!(
                                "{}",
                                serde_json::to_string_pretty(&meta).unwrap_or_default()
                            );
                        } else {
                            println!(
                                "rendered seed grid {} ({}x{}, {} tiles)",
                                out.display(),
                                meta.width,
                                meta.height,
                                meta.tile_count
                            );
                        }
                        return ExitCode::SUCCESS;
                    }
                    Err(e) => {
                        eprintln!("error: {e}");
                        return ExitCode::from(3);
                    }
                }
            }
            let built = match eval_builtin(&model, parse_choices(choice.as_deref())) {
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
            target,
            choice,
            paranoid,
            slice_check,
            slicer_profile,
            json,
        } => {
            if runner::is_external_rs_file(&model) {
                let mut args = vec![
                    "export".to_string(),
                    "--out".to_string(),
                    out.to_string_lossy().to_string(),
                    "--target".to_string(),
                    target,
                ];
                if let Some(c) = choice {
                    args.push("--choice".to_string());
                    args.push(c);
                }
                if paranoid {
                    args.push("--paranoid".to_string());
                }
                if slice_check {
                    args.push("--slice-check".to_string());
                }
                if let Some(p) = slicer_profile {
                    args.push("--slicer-profile".to_string());
                    args.push(p.to_string_lossy().to_string());
                }
                if json {
                    args.push("--json".to_string());
                }
                return runner::run_external_model_file(Path::new(&model), &args);
            }
            let Some(printer) = fdm::by_name(&target) else {
                eprintln!("error: unknown target profile `{target}`");
                return ExitCode::from(3);
            };
            let built = match with_printer(printer, || {
                eval_builtin(&model, parse_choices(choice.as_deref()))
            }) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(3);
                }
            };
            let is_stl = out
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("stl"));
            let res = if is_stl {
                export_stl(&built.plate, &out)
            } else {
                let level = if paranoid {
                    ValidationLevel::Paranoid
                } else {
                    ValidationLevel::Strict
                };
                export_3mf(&built.plate, &out, level)
            };
            match res {
                Ok(mut rep) => {
                    if slice_check && !is_stl {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mcp_ignores_notifications_and_serves_all_tools_and_guide_resource() {
        // Notification without `id` must produce no response.
        let notif = serde_json::json!({ "jsonrpc": "2.0", "method": "notifications/initialized" });
        assert!(handle_mcp_request(&notif).is_none());

        // tools/list advertises all 5 tools with inputSchema.
        let list = handle_mcp_request(&serde_json::json!({
            "jsonrpc": "2.0", "id": 1, "method": "tools/list"
        }))
        .unwrap();
        let tools = list["result"]["tools"].as_array().unwrap();
        assert_eq!(tools.len(), 5);
        for t in tools {
            assert!(t.get("inputSchema").is_some(), "missing inputSchema on {t}");
        }

        // resources/read serves AGENT_GUIDE.md.
        let guide = handle_mcp_request(&serde_json::json!({
            "jsonrpc": "2.0", "id": 2, "method": "resources/read",
            "params": { "uri": "fabio://docs/AGENT_GUIDE.md" }
        }))
        .unwrap();
        assert!(
            guide["result"]["contents"][0]["text"]
                .as_str()
                .unwrap()
                .contains("fabio")
        );

        // tools/call supports render and export cleanly.
        let png_path = std::env::temp_dir().join("fabio_mcp_test.png");
        let render_res = handle_mcp_request(&serde_json::json!({
            "jsonrpc": "2.0", "id": 3, "method": "tools/call",
            "params": {
                "name": "render",
                "arguments": { "model": "bracket", "out": png_path.to_string_lossy(), "size": 128 }
            }
        }))
        .unwrap();
        assert!(render_res["result"].get("isError").is_none());
        assert!(png_path.is_file());
        let _ = std::fs::remove_file(&png_path);

        let mf_path = std::env::temp_dir().join("fabio_mcp_test.3mf");
        let export_res = handle_mcp_request(&serde_json::json!({
            "jsonrpc": "2.0", "id": 4, "method": "tools/call",
            "params": {
                "name": "export",
                "arguments": { "model": "enclosure", "out": mf_path.to_string_lossy(), "paranoid": true }
            }
        }))
        .unwrap();
        assert!(export_res["result"].get("isError").is_none());
        assert!(mf_path.is_file());
        let _ = std::fs::remove_file(&mf_path);
    }

    #[test]
    fn scaffold_project_creates_distinct_templates_and_agent_guide() {
        let dir = std::env::temp_dir().join("fabio_init_enclosure_test");
        let _ = std::fs::remove_dir_all(&dir);
        scaffold_project(&dir, TemplateKind::Enclosure).expect("scaffold should succeed");
        assert!(dir.join("Cargo.toml").is_file());
        assert!(dir.join("AGENT_GUIDE.md").is_file());
        let main = std::fs::read_to_string(dir.join("src/main.rs")).unwrap();
        assert!(main.contains("pub fn build() -> BuildOutput"));
        assert!(main.contains("keepout_box"));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
