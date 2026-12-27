//! Procedural rear-mounted drawer handle with screw holes entering the back
//! face of the drawer front.
//!
//! Uses `LayoutSolver` (`kasuari`) for symmetric leg spacing, `fabio::rand`
//! for exhaustive DST verification across cabinet hole standards (64/96/128 mm),
//! `fabio-render` for a 4-view orthographic diagnostic sheet, and `fabio-export`
//! for Paranoid-validated Core 3MF output.
//!
//! Run:
//!   cargo run --package fabio --example drawer_handle

use fabio::export::{ValidationLevel, export_3mf};
use fabio::prelude::*;
use fabio::rand;
use fabio::render::render_sheet;
use fabio::verify::{DstMode, inspect_build, verify_procedural};
use std::path::PathBuf;

const HOLE_SPACINGS_MM: [i64; 3] = [64, 96, 128];
const SCREW_OPTIONS: [(f64, &str); 2] = [(3.4, "M4_pilot"), (4.2, "M5_pilot")];

fn build_drawer_handle() -> BuildOutput {
    random_part("drawer_handle", || {
        let p = Printer::current();

        let spacing_mm = rand::choose("hole_spacing", &HOLE_SPACINGS_MM);
        let standoff = rand::step("standoff_h", 24.mm()..=32.mm(), 4.mm());
        let grip_thickness = rand::step("grip_t", 8.mm()..=12.mm(), 2.mm());
        let (screw_dia_mm, _screw_label) = rand::choose("screw", &SCREW_OPTIONS);

        let hole_r = (screw_dia_mm * 0.5).mm();
        let hole_depth = 10.mm();
        let leg_r = (screw_dia_mm * 0.5 + 3.8).mm();
        let bar_w = (spacing_mm.mm()) + 2 * leg_r;
        let bar_h = grip_thickness;
        let bar_d = 2 * leg_r;

        // Layer A (`kasuari`): enforce symmetric leg placement around X = 0.
        let mut layout = LayoutSolver::new();
        let leg_a_box = layout.add_box("leg_a", Some([2 * leg_r, 2 * leg_r, standoff]));
        let leg_b_box = layout.add_box("leg_b", Some([2 * leg_r, 2 * leg_r, standoff]));
        let bar_box = layout.add_box("grip_bar", Some([bar_w, bar_d, bar_h]));

        layout.fix_min(leg_a_box, Axis::Z, 0.mm());
        layout.fix_min(leg_b_box, Axis::Z, 0.mm());
        layout.fix_min(leg_a_box, Axis::X, (-spacing_mm as f64 * 0.5).mm() - leg_r);
        layout.fix_min(leg_b_box, Axis::X, (spacing_mm as f64 * 0.5).mm() - leg_r);
        layout.fix_min(bar_box, Axis::Z, standoff - bar_h);
        layout.fix_min(bar_box, Axis::X, (-bar_w.as_mm_f64() * 0.5).mm());

        let sol = layout
            .solve()
            .expect("drawer handle layout must be satisfiable");
        let la = sol.boxes["leg_a"];
        let lb = sol.boxes["leg_b"];
        let bb = sol.boxes["grip_bar"];

        let leg_a_x = (0.5 * (la.min[0] + la.max[0])).mm();
        let leg_b_x = (0.5 * (lb.min[0] + lb.max[0])).mm();
        let leg_z = (0.5 * (la.min[2] + la.max[2])).mm();
        let bar_z = (0.5 * (bb.min[2] + bb.max[2])).mm();

        // Built lying on its side (rotated onto XY plane) so it prints flat
        // with zero support material and strong layer-line orientation along
        // the tension axis of the pull.
        let leg_a = cylinder(leg_r.rad(), standoff)
            .translate(leg_a_x, 0.mm(), leg_z)
            .named("leg_a");
        let leg_b = cylinder(leg_r.rad(), standoff)
            .translate(leg_b_x, 0.mm(), leg_z)
            .named("leg_b");
        let bar = cuboid(bar_w, bar_d, bar_h)
            .translate(0.mm(), 0.mm(), bar_z)
            .named("grip_bar");

        // Screw holes entering through the back face of the drawer front (z = 0).
        let hole_a = hole(hole_r.rad(), hole_depth)
            .translate(leg_a_x, 0.mm(), hole_depth / 2)
            .named("screw_hole_a");
        let hole_b = hole(hole_r.rad(), hole_depth)
            .translate(leg_b_x, 0.mm(), hole_depth / 2)
            .named("screw_hole_b");

        let handle_upright = leg_a
            .union(leg_b)
            .union(bar)
            .subtract(hole_a)
            .subtract(hole_b)
            .named("drawer_handle");

        // Rotate onto its side for support-free printing (no overhangs > 45°).
        let handle_printable = handle_upright
            .rotate(90.deg(), 0.deg(), 0.deg())
            .align(Align::Bottom, Bed::z0())
            .named("drawer_handle_printable");

        // Protect a KeepOut zone representing the drawer front face in Assembly space
        // so the grip bar clears the drawer front with room for fingers.
        let finger_clearance = keepout_box((spacing_mm - 20).mm(), 10.mm(), 10.mm())
            .translate(0.mm(), 0.mm(), 6.mm())
            .named("finger_clearance");

        let asm = Assembly::new()
            .add_solid(handle_upright, RigidTransform::IDENTITY)
            .add_keepout(finger_clearance, RigidTransform::IDENTITY);

        check!(
            handle_printable,
            [
                single_shell(),
                no_floating_shells(),
                no_hanging_islands(),
                keepout_disjoint(),
                min_bed_contact(400.mm2()),
                min_wall_thickness(2 * p.nozzle),
            ]
        );

        BuildOutput::new(asm, Plate::new().place(handle_printable, OnBed))
    })
}

fn main() {
    let printer = fdm::default_04mm();
    let dst = verify_procedural(build_drawer_handle, &printer, 2000, false);
    println!(
        "drawer_handle DST: {:?} passed={} states_verified={}/{}",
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
        ("drawer_handle_1_compact", vec![0, 0, 0, 0]),
        ("drawer_handle_2_standard", vec![1, 1, 1, 0]),
        ("drawer_handle_3_wide", vec![2, 2, 2, 1]),
    ];
    for (stem, choices) in variants {
        let sample = BuildOutput::eval(choices, build_drawer_handle);
        let info = inspect_build(&sample, Some(4.0));
        println!(
            "{stem} size={:.1}x{:.1}x{:.1}mm vol={:.1}mm3 shells={} tris={}",
            info.size_mm[0],
            info.size_mm[1],
            info.size_mm[2],
            info.volume_mm3,
            info.shell_count,
            info.triangle_count
        );
        let png = out_dir.join(format!("{stem}.png"));
        render_sheet(&sample, None, None, 640, &png).expect("render should succeed");
    }

    // Export the representative 96 mm configuration as Paranoid-validated 3MF.
    let sample = BuildOutput::eval(vec![1, 1, 1, 0], build_drawer_handle);
    let threemf = out_dir.join("drawer_handle.3mf");
    let exp = export_3mf(&sample.plate, &threemf, ValidationLevel::Paranoid)
        .expect("3MF export should pass Paranoid validation");
    println!("wrote {} ({} bytes)", threemf.display(), exp.bytes);
}
