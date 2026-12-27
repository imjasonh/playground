//! Procedural Gridfinity-compatible storage bin with stepped stacking feet,
//! hollow cavity, optional internal compartment dividers, bottom magnet pockets
//! (6×2 mm), and an optional front label tab ledge.
//!
//! Uses `part(...)` pure-part memoization for the reusable stacking foot so DST
//! exhaustively verifies every variant rapidly across CPU cores.
//!
//! Run:
//!   cargo run --package fabio --example gridfinity_bin

use fabio::export::{ValidationLevel, export_3mf};
use fabio::prelude::*;
use fabio::rand;
use fabio::render::ViewKind;
use fabio::render::{CutPlane, render_sheet, render_single};
use fabio::verify::{DstMode, inspect_build, verify_procedural};
use std::path::PathBuf;

const GF_PITCH_MM: f64 = 42.0;
const GF_CLEARANCE_MM: f64 = 0.5;
const GF_UNIT_Z_MM: f64 = 7.0;
const GF_FOOT_H_MM: f64 = 4.6;
const GF_WALL_MM: f64 = 2.0;
const GF_FLOOR_MM: f64 = 4.0;
const MAGNET_R_MM: f64 = 3.1; // Ø6.2 mm slip fit for 6×2 mm magnets
const MAGNET_DEPTH_MM: f64 = 2.2;
const MAGNET_OFFSET_MM: f64 = 13.0; // 26 mm center-to-center per 42 mm cell

/// Reusable pure Gridfinity stepped base foot (41.5×41.5 mm nominal, 4.6 mm tall),
/// memoized in the shared `DashMap` cache across DST states.
fn gf_base_foot(include_magnets: bool) -> Solid {
    part("gf_base_foot", include_magnets, || {
        let lower = cuboid(36.0.mm(), 36.0.mm(), 2.2.mm())
            .align(Align::Bottom, Bed::z0())
            .named("gf_foot_lower");
        let upper = cuboid(41.5.mm(), 41.5.mm(), 2.4.mm())
            .align(Align::Bottom, 2.2.mm())
            .named("gf_foot_upper");
        let mut foot = lower.union(upper);

        if include_magnets {
            for sx in [-1.0, 1.0] {
                for sy in [-1.0, 1.0] {
                    let pocket = hole(MAGNET_R_MM.mm().rad(), (MAGNET_DEPTH_MM + 0.4).mm())
                        .translate(
                            (sx * MAGNET_OFFSET_MM).mm(),
                            (sy * MAGNET_OFFSET_MM).mm(),
                            ((MAGNET_DEPTH_MM - 0.4) * 0.5).mm(),
                        )
                        .named("magnet_pocket");
                    foot = foot.subtract(pocket);
                }
            }
        }
        foot.named("gf_base_foot")
    })
}

fn build_gridfinity_bin() -> BuildOutput {
    random_part("gridfinity_bin", || {
        let p = Printer::current();

        let units_x = rand::int("units_x", 1..=2);
        let units_y = rand::int("units_y", 1..=2);
        let units_z = rand::int("units_z", 3..=4);
        let dividers_x = rand::int("dividers_x", 0..=2);
        let magnets = rand::bool("magnets");
        let label_tab = rand::bool("label_tab");

        let outer_w = units_x as f64 * GF_PITCH_MM - GF_CLEARANCE_MM;
        let outer_d = units_y as f64 * GF_PITCH_MM - GF_CLEARANCE_MM;
        let total_h = units_z as f64 * GF_UNIT_Z_MM;
        let body_h = (total_h - GF_FOOT_H_MM).max(6.0);

        // Assemble the stepped stacking feet on the grid (memoized per cell).
        let mut feet: Option<Solid> = None;
        for ix in 0..units_x {
            let cx = (ix as f64 - (units_x - 1) as f64 * 0.5) * GF_PITCH_MM;
            for iy in 0..units_y {
                let cy = (iy as f64 - (units_y - 1) as f64 * 0.5) * GF_PITCH_MM;
                let f = gf_base_foot(magnets).translate(cx.mm(), cy.mm(), 0.mm());
                feet = Some(match feet {
                    Some(acc) => acc.union(f),
                    None => f,
                });
            }
        }
        let base_feet = feet.expect("at least 1x1 gridfinity cell");

        // Main upper body overlapping 0.2 mm into the stepped foot rim for a watertight single-shell union.
        let upper_shell = cuboid(outer_w.mm(), outer_d.mm(), (body_h + 0.2).mm())
            .align(Align::Bottom, (GF_FOOT_H_MM - 0.2).mm())
            .named("gf_upper_shell");

        // Hollow interior cavity.
        let cavity_w = outer_w - 2.0 * GF_WALL_MM;
        let cavity_d = outer_d - 2.0 * GF_WALL_MM;
        let cavity_z0 = GF_FOOT_H_MM + GF_FLOOR_MM;
        let cavity_h = total_h - cavity_z0 + 2.0; // overshoot top for clean open rim
        let cavity = cuboid_void(cavity_w.mm(), cavity_d.mm(), cavity_h.mm())
            .align(Align::Bottom, cavity_z0.mm())
            .named("gf_cavity");

        let mut bin = base_feet
            .union(upper_shell)
            .subtract(cavity)
            .named("gridfinity_bin");

        // Optional internal compartment dividers along X.
        if dividers_x > 0 {
            let div_h = (total_h - cavity_z0 - 1.0).max(2.0);
            for i in 1..=dividers_x {
                let frac = i as f64 / (dividers_x + 1) as f64;
                let dx = -0.5 * cavity_w + frac * cavity_w;
                let wall = cuboid(1.6.mm(), (cavity_d + 1.0).mm(), div_h.mm())
                    .translate(dx.mm(), 0.mm(), (cavity_z0 + 0.5 * div_h - 0.5).mm())
                    .named("gf_divider");
                bin = bin.union(wall);
            }
        }

        // Optional front label tab ledge tucked inside the front rim.
        if label_tab {
            let tab_d = 9.0;
            let tab_h = 2.4;
            let tab = cuboid((cavity_w + 1.0).mm(), tab_d.mm(), tab_h.mm())
                .translate(
                    0.mm(),
                    (-0.5 * cavity_d + 0.5 * tab_d - 0.5).mm(),
                    (total_h - tab_h * 0.5 - 0.4).mm(),
                )
                .named("gf_label_tab");
            bin = bin.union(tab);
        }

        // Assembly KeepOut protecting the open stacking clearance envelope
        // strictly above the bin rim, dividers, and label tab.
        let top_clearance_ko = keepout_box((cavity_w - 6.0).mm(), (cavity_d - 6.0).mm(), 4.mm())
            .align(Align::Bottom, (total_h + 0.5).mm())
            .named("stacking_top_clearance");
        let asm = Assembly::new()
            .add_solid(bin, RigidTransform::IDENTITY)
            .add_keepout(top_clearance_ko, RigidTransform::IDENTITY);

        check!(
            bin,
            [
                single_shell(),
                no_floating_shells(),
                no_hanging_islands(),
                keepout_disjoint(),
                min_bed_contact(500.mm2()),
                min_wall_thickness(2 * p.nozzle),
            ]
        );

        BuildOutput::new(asm, Plate::new().place(bin, OnBed))
    })
}

fn main() {
    let printer = fdm::default_04mm();
    let dst = verify_procedural(build_gridfinity_bin, &printer, 2000, false);
    println!(
        "gridfinity_bin DST: {:?} passed={} states_verified={}/{}",
        dst.mode, dst.passed, dst.states_verified, dst.estimated_cardinality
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
                eprintln!("    FAIL {}: {}", o.check_name, o.message);
            }
        }
        std::process::exit(1);
    }
    assert_eq!(dst.mode, DstMode::Exhaustive);

    let out_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/examples");
    let variants: [(&str, Vec<usize>); 3] = [
        ("gridfinity_bin_1_1x1_simple", vec![0, 0, 0, 0, 0, 0]),
        ("gridfinity_bin_2_2x1_divided", vec![1, 0, 1, 2, 1, 1]),
        ("gridfinity_bin_3_2x2_large", vec![1, 1, 1, 1, 1, 1]),
    ];
    for (stem, choices) in variants {
        let sample = BuildOutput::eval(choices, build_gridfinity_bin);
        let info = inspect_build(&sample, Some(2.0));
        println!(
            "{stem} size={:.1}x{:.1}x{:.1}mm vol={:.1}mm3 shells={} tris={}",
            info.size_mm[0],
            info.size_mm[1],
            info.size_mm[2],
            info.volume_mm3,
            info.shell_count,
            info.triangle_count
        );
        let sheet_png = out_dir.join(format!("{stem}.png"));
        render_sheet(&sample, None, None, 640, &sheet_png).expect("sheet render should succeed");
    }

    // Export cutaway + Paranoid-validated 3MF for the 2x1x4 featured bin.
    let sample = BuildOutput::eval(vec![1, 0, 1, 2, 1, 1], build_gridfinity_bin);
    let cut_png = out_dir.join("gridfinity_bin_cutaway.png");
    let threemf = out_dir.join("gridfinity_bin.3mf");
    render_single(
        &sample,
        None,
        ViewKind::Iso,
        Some(CutPlane {
            axis: 1,
            value: 0.0,
        }),
        512,
        &cut_png,
    )
    .expect("cutaway render should succeed");
    let exp = export_3mf(&sample.plate, &threemf, ValidationLevel::Paranoid)
        .expect("3MF export should pass Paranoid validation");
    println!(
        "wrote {} and {} ({} bytes)",
        cut_png.display(),
        threemf.display(),
        exp.bytes
    );
}
