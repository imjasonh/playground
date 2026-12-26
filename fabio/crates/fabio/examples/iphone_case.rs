//! Parametric iPhone cross-stitch case stress test across 4 iPhone models
//! (13 mini, 15, 16 Pro, 16 Pro Max), 2 backplate stitch lattices (Square Aida
//! & Hexagonal honeycomb), 2 stitch pitches, and optional solid MagSafe ring.
//!
//! Exercises high-hole-count 2D perforated plate extrusion (`section_with_holes`),
//! exact rounded-rectangle SDF clearance filtering (`sdf_rounded_rect`),
//! pill/stadium side button & USB-C cutouts (`stadium_section` + `subtract_all`),
//! dual `KeepOut` envelopes (phone body + camera island), full FDM DFM checks,
//! exhaustive DST verification across all 32 variants, 4-view PNG rendering,
//! and Paranoid-validated 3MF export.
//!
//! Run:
//!   cargo run --release --package fabio --example iphone_case

use fabio::export::{ValidationLevel, export_3mf};
use fabio::prelude::*;
use fabio::rand;
use fabio::render::{CutPlane, ViewKind, render_sheet, render_single};
use fabio::verify::{DstMode, inspect_build, verify_procedural};
use std::path::PathBuf;
use std::time::Instant;

#[derive(Clone, Copy, Debug)]
struct PhoneSpec {
    name: &'static str,
    width: f64,
    height: f64,
    depth: f64,
    corner_r: f64,
    cam_w: f64,
    cam_h: f64,
    cam_r: f64,
    cam_inset: f64,
    has_camera_control: bool,
}

const IPHONE_MODELS: [PhoneSpec; 4] = [
    PhoneSpec {
        name: "iPhone 13 mini",
        width: 64.2,
        height: 131.5,
        depth: 7.65,
        corner_r: 10.5,
        cam_w: 28.5,
        cam_h: 29.5,
        cam_r: 6.5,
        cam_inset: 4.5,
        has_camera_control: false,
    },
    PhoneSpec {
        name: "iPhone 15",
        width: 71.6,
        height: 147.6,
        depth: 7.80,
        corner_r: 11.5,
        cam_w: 31.0,
        cam_h: 32.0,
        cam_r: 7.5,
        cam_inset: 4.8,
        has_camera_control: false,
    },
    PhoneSpec {
        name: "iPhone 16 Pro",
        width: 71.5,
        height: 149.6,
        depth: 8.25,
        corner_r: 12.0,
        cam_w: 36.5,
        cam_h: 38.0,
        cam_r: 8.5,
        cam_inset: 5.0,
        has_camera_control: true,
    },
    PhoneSpec {
        name: "iPhone 16 Pro Max",
        width: 77.6,
        height: 163.0,
        depth: 8.25,
        corner_r: 12.5,
        cam_w: 36.5,
        cam_h: 38.0,
        cam_r: 8.5,
        cam_inset: 5.2,
        has_camera_control: true,
    },
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StitchPattern {
    Square,
    Hex,
}

const CLEARANCE_MM: f64 = 0.35;
const WALL_MM: f64 = 1.8;
const BACK_T_MM: f64 = 1.8;
const SCREEN_LIP_MM: f64 = 1.2;

/// Builds a horizontal pill/stadium cutout penetrating a left/right (`±X`) side wall.
fn side_wall_slot(
    x_pos: f64,
    y_pos: f64,
    z_pos: f64,
    len_y: f64,
    height_z: f64,
    depth_x: f64,
) -> Void {
    let sec = stadium_section(len_y.mm(), height_z.mm(), 6);
    // Extrude along Z, then rotate so section X -> +Y, section Y -> +Z, extrude Z -> +X.
    extrude_void(&sec, depth_x.mm())
        .translate(0.mm(), 0.mm(), (-0.5 * depth_x).mm())
        .rotate(90.deg(), 0.deg(), 90.deg())
        .translate(x_pos.mm(), y_pos.mm(), z_pos.mm())
}

/// Builds a horizontal pill/stadium cutout penetrating the bottom (`-Y`) wall.
fn bottom_wall_slot(
    x_pos: f64,
    y_pos: f64,
    z_pos: f64,
    width_x: f64,
    height_z: f64,
    depth_y: f64,
) -> Void {
    let sec = stadium_section(width_x.mm(), height_z.mm(), 6);
    // Extrude along Z, rotate around X by 90 deg so section X -> +X, section Y -> +Z, extrude Z -> -Y.
    extrude_void(&sec, depth_y.mm())
        .translate(0.mm(), 0.mm(), (-0.5 * depth_y).mm())
        .rotate(90.deg(), 0.deg(), 0.deg())
        .translate(x_pos.mm(), y_pos.mm(), z_pos.mm())
}

struct StitchLayout {
    spec: PhoneSpec,
    pattern: StitchPattern,
    pitch: f64,
    magsafe_ring: bool,
    inner_w: f64,
    inner_h: f64,
    inner_r: f64,
    cam_cx: f64,
    cam_cy: f64,
    cam_cut_w: f64,
    cam_cut_h: f64,
    cam_cut_r: f64,
}

fn generate_stitch_holes(cfg: &StitchLayout) -> Vec<CrossSection> {
    // Keep uniform printable webs >= 1.2 mm (>= 3x 0.4 mm nozzle) between adjacent stitch holes.
    let web = if cfg.pitch >= 3.8 { 1.3 } else { 1.2 };
    let (base_hole, bound_r) = match cfg.pattern {
        StitchPattern::Square => {
            let side = (cfg.pitch - web).max(1.2);
            (
                rect_section(side.mm(), side.mm()),
                side * std::f64::consts::FRAC_1_SQRT_2,
            )
        }
        StitchPattern::Hex => {
            // Pointy-top hexagon (30 deg rotation) aligns flat edges perpendicular
            // to the 60-degree hex lattice neighbors for uniform `web` wall thickness.
            let flat_to_flat = (cfg.pitch - web).max(1.2);
            let circum_r = flat_to_flat / 3.0_f64.sqrt();
            (
                regular_polygon_section(6, circum_r.mm(), 30.deg()),
                circum_r,
            )
        }
    };

    let raw_pts = match cfg.pattern {
        StitchPattern::Square => {
            square_grid_points(cfg.inner_w.mm(), cfg.inner_h.mm(), cfg.pitch.mm())
        }
        StitchPattern::Hex => hex_grid_points(cfg.inner_w.mm(), cfg.inner_h.mm(), cfg.pitch.mm()),
    };

    // Perimeter & camera island solid border margins prevent thin corner slivers.
    let edge_margin = bound_r + 2.0;
    let cam_margin = bound_r + 2.4;
    let mag_inner = 22.0 - bound_r - 1.2;
    let mag_outer = 28.5 + bound_r + 1.2;
    // Slight downward shift of MagSafe center on smaller phones to clear camera island.
    let mag_cy = if cfg.spec.height < 140.0 { -4.0 } else { 0.0 };

    let mut holes = Vec::with_capacity(raw_pts.len());
    for [x, y] in raw_pts {
        // Must stay strictly inside the inner pocket floor with solid perimeter rim.
        if sdf_rounded_rect(x, y, 0.0, 0.0, cfg.inner_w, cfg.inner_h, cfg.inner_r) > -edge_margin {
            continue;
        }
        // Must stay outside the camera island cutout + solid reinforcement bezel.
        if sdf_rounded_rect(
            x,
            y,
            cfg.cam_cx,
            cfg.cam_cy,
            cfg.cam_cut_w,
            cfg.cam_cut_h,
            cfg.cam_cut_r,
        ) < cam_margin
        {
            continue;
        }
        // Optional solid MagSafe ring keep-out (leaves stitchable circle inside + field outside).
        if cfg.magsafe_ring {
            let r = x.hypot(y - mag_cy);
            if r > mag_inner && r < mag_outer {
                continue;
            }
        }
        holes.push(translate_section(&base_hole, x.mm(), y.mm()));
    }
    holes
}

fn build_iphone_case() -> BuildOutput {
    random_part("iphone_case", || {
        let p = Printer::current();

        let model_idx = rand::int("model", 0..=3) as usize;
        let pattern_idx = rand::int("pattern", 0..=1);
        let pitch_mm = rand::choose("stitch_pitch", &[3.2, 4.0]);
        let magsafe_ring = rand::bool("magsafe_ring");

        let spec = IPHONE_MODELS[model_idx];
        let pattern = if pattern_idx == 0 {
            StitchPattern::Square
        } else {
            StitchPattern::Hex
        };

        let inner_w = spec.width + 2.0 * CLEARANCE_MM;
        let inner_h = spec.height + 2.0 * CLEARANCE_MM;
        let inner_r = spec.corner_r + CLEARANCE_MM;

        let outer_w = inner_w + 2.0 * WALL_MM;
        let outer_h = inner_h + 2.0 * WALL_MM;
        let outer_r = inner_r + WALL_MM;
        let total_h = BACK_T_MM + spec.depth + SCREEN_LIP_MM;

        // Camera island cutout sits at top-right (+X, +Y) when viewing into the
        // screen cavity (i.e. top-left when viewing the back face).
        let cam_cut_w = spec.cam_w + 1.4;
        let cam_cut_h = spec.cam_h + 1.4;
        let cam_cut_r = spec.cam_r + 0.7;
        let cam_cx = 0.5 * spec.width - spec.cam_inset - 0.5 * spec.cam_w;
        let cam_cy = 0.5 * spec.height - spec.cam_inset - 0.5 * spec.cam_h;

        let outer_sec = rounded_rect_section(outer_w.mm(), outer_h.mm(), outer_r.mm(), 8);
        let inner_sec = rounded_rect_section(inner_w.mm(), inner_h.mm(), inner_r.mm(), 8);
        let cam_sec = translate_section(
            &rounded_rect_section(cam_cut_w.mm(), cam_cut_h.mm(), cam_cut_r.mm(), 6),
            cam_cx.mm(),
            cam_cy.mm(),
        );

        let mut back_holes = generate_stitch_holes(&StitchLayout {
            spec,
            pattern,
            pitch: pitch_mm,
            magsafe_ring,
            inner_w,
            inner_h,
            inner_r,
            cam_cx,
            cam_cy,
            cam_cut_w,
            cam_cut_h,
            cam_cut_r,
        });
        back_holes.push(cam_sec);

        // Single 2D-to-3D extrusion for the entire perforated backplate + camera cutout.
        let back_sec = section_with_holes(&outer_sec, &back_holes);
        let backplate = extrude(&back_sec, BACK_T_MM.mm()).named("stitch_backplate");

        // Perimeter bumper walls overlapping 0.2 mm into the backplate for a clean union.
        let rim_sec = section_with_holes(&outer_sec, &[inner_sec]);
        let rim_h = total_h - BACK_T_MM + 0.2;
        let rim = extrude(&rim_sec, rim_h.mm())
            .translate(0.mm(), 0.mm(), (BACK_T_MM - 0.2).mm())
            .named("perimeter_rim");

        // Side wall pill/stadium cutouts (all spans kept <= 13.5 mm < 15 mm max_bridge).
        let wall_z = BACK_T_MM + 0.5 * spec.depth;
        let cut_depth = WALL_MM + 3.0;
        let left_x = -0.5 * (inner_w + WALL_MM);
        let right_x = 0.5 * (inner_w + WALL_MM);
        let bottom_y = -0.5 * (inner_h + WALL_MM);

        let top_y = 0.5 * spec.height;
        let mut cutouts = vec![
            // Bottom edge: USB-C charging port + symmetric speaker/mic grilles.
            bottom_wall_slot(0.0, bottom_y, wall_z, 12.6, 5.6, cut_depth).named("usbc_port"),
            bottom_wall_slot(
                -(0.5 * inner_w - 14.5),
                bottom_y,
                wall_z,
                7.6,
                2.8,
                cut_depth,
            )
            .named("speaker_left"),
            bottom_wall_slot(0.5 * inner_w - 14.5, bottom_y, wall_z, 7.6, 2.8, cut_depth)
                .named("speaker_right"),
            // Left edge (screen view): Action/Mute, Volume Up, Volume Down (with pillar between).
            side_wall_slot(left_x, top_y - 31.0, wall_z, 7.2, 3.8, cut_depth).named("action_slot"),
            side_wall_slot(left_x, top_y - 45.5, wall_z, 10.5, 3.8, cut_depth).named("vol_up_slot"),
            side_wall_slot(left_x, top_y - 59.5, wall_z, 10.5, 3.8, cut_depth)
                .named("vol_down_slot"),
            // Right edge (screen view): Side / Power button.
            side_wall_slot(right_x, top_y - 50.0, wall_z, 13.2, 3.8, cut_depth).named("power_slot"),
        ];

        if spec.has_camera_control {
            cutouts.push(
                side_wall_slot(right_x, -top_y + 42.0, wall_z, 12.6, 4.0, cut_depth)
                    .named("camera_control_slot"),
            );
        }

        let case_body = backplate
            .union(rim)
            .subtract_all(&cutouts)
            .named(format!("iphone_case_{}", spec.name.replace(' ', "_")));

        // Assembly KeepOuts: phone body inside cavity + camera island optical cone.
        let phone_sec = rounded_rect_section(
            (spec.width - 0.2).mm(),
            (spec.height - 0.2).mm(),
            (spec.corner_r - 0.1).mm(),
            6,
        );
        let phone_ko = extrude(&phone_sec, spec.depth.mm())
            .translate(0.mm(), 0.mm(), (BACK_T_MM + 0.05).mm())
            .as_keepout()
            .named("phone_body_keepout");

        let cam_ko_sec = translate_section(
            &rounded_rect_section(
                (spec.cam_w - 0.4).mm(),
                (spec.cam_h - 0.4).mm(),
                (spec.cam_r - 0.2).mm(),
                6,
            ),
            cam_cx.mm(),
            cam_cy.mm(),
        );
        let cam_ko = extrude(&cam_ko_sec, (BACK_T_MM + 2.0).mm())
            .translate(0.mm(), 0.mm(), (-1.0).mm())
            .as_keepout()
            .named("camera_island_keepout");

        let asm = Assembly::new()
            .add_solid(case_body, RigidTransform::IDENTITY)
            .add_keepout(phone_ko, RigidTransform::IDENTITY)
            .add_keepout(cam_ko, RigidTransform::IDENTITY);

        check!(
            case_body,
            [
                watertight(),
                single_shell(),
                no_floating_shells(),
                no_sealed_voids(0.5.mm3()),
                no_hanging_tips(),
                no_hanging_islands(),
                max_overhang(45.deg()),
                keepout_disjoint(),
                min_bed_contact(1500.mm2()),
                min_wall_thickness(2 * p.nozzle),
                fits_bed(),
            ]
        );

        BuildOutput::new(asm, Plate::new().place(case_body, OnBed))
    })
}

fn main() {
    let printer = fdm::default_04mm();
    let t0 = Instant::now();
    let dst = verify_procedural(build_iphone_case, &printer, 2000, false);
    let elapsed = t0.elapsed();
    println!(
        "iphone_case DST: {:?} passed={} states_verified={}/{} in {:.2}s",
        dst.mode,
        dst.passed,
        dst.states_verified,
        dst.estimated_cardinality,
        elapsed.as_secs_f64()
    );
    if let Some((name, margin, unit)) = &dst.worst_margin {
        println!("  worst margin: {name} {margin:+.3} {unit}");
    }
    if let Some(fail) = &dst.first_failure {
        eprintln!(
            "  first failure: {:?} ({})",
            fail.choices,
            fail.labels.join(", ")
        );
        for o in &fail.report.outcomes {
            if o.is_fail() {
                eprintln!(
                    "    FAIL {}: {} culprits={:?} region={:?}",
                    o.check_name, o.message, o.culprit_spans, o.region
                );
                if let Some(help) = &o.help {
                    eprintln!("      help: {help}");
                }
            }
        }
        std::process::exit(1);
    }
    assert_eq!(dst.mode, DstMode::Exhaustive);
    assert_eq!(dst.states_verified, 32);

    let out_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/examples");
    let docs_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/examples");
    let variants: [(&str, Vec<usize>); 3] = [
        // [model, pattern, pitch_idx, magsafe]
        ("iphone_case_1_13mini_square", vec![0, 0, 0, 0]),
        ("iphone_case_2_15_hex", vec![1, 1, 0, 0]),
        ("iphone_case_3_16promax_hex_magsafe", vec![3, 1, 1, 1]),
    ];

    for (stem, choices) in variants {
        let tv = Instant::now();
        let sample = BuildOutput::eval(choices, build_iphone_case);
        let info = inspect_build(&sample, Some(1.0));
        println!(
            "{stem}: size={:.1}x{:.1}x{:.1}mm vol={:.1}mm3 shells={} tris={} ({:.0}ms)",
            info.size_mm[0],
            info.size_mm[1],
            info.size_mm[2],
            info.volume_mm3,
            info.shell_count,
            info.triangle_count,
            tv.elapsed().as_secs_f64() * 1000.0
        );
        let doc_png = docs_dir.join(format!("{stem}.png"));
        render_sheet(&sample, None, None, 720, &doc_png).expect("sheet render should succeed");
    }

    // Export cutaway + Paranoid-validated 3MF for the iPhone 16 Pro Max hex + MagSafe variant.
    let sample = BuildOutput::eval(vec![3, 1, 1, 1], build_iphone_case);
    let cut_png = out_dir.join("iphone_case_cutaway.png");
    let threemf = out_dir.join("iphone_case_16promax_hex.3mf");
    render_single(
        &sample,
        None,
        ViewKind::Iso,
        Some(CutPlane {
            axis: 1,
            value: 0.0,
        }),
        640,
        &cut_png,
    )
    .expect("cutaway render should succeed");
    let exp = export_3mf(&sample.plate, &threemf, ValidationLevel::Paranoid)
        .expect("3MF export should pass Paranoid validation");
    println!(
        "wrote {} and {} ({} bytes, {} tris)",
        cut_png.display(),
        threemf.display(),
        exp.bytes,
        exp.triangle_count
    );
}
