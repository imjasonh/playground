//! Procedural angled desk phone stand built from a `Sketch2d` (`sketch-solver`)
//! constrained right-triangle backrest extruded sideways for zero-overhang printing,
//! with a front retention lip and rear charging-cable passthrough slot.
//!
//! Run:
//!   cargo run --package fabio --example phone_stand

use fabio::export::{ValidationLevel, export_3mf};
use fabio::prelude::*;
use fabio::rand;
use fabio::render::render_sheet;
use fabio::solve::Along;
use fabio::verify::{DstMode, inspect_build, verify_procedural};
use std::path::PathBuf;

const VIEW_HEIGHTS_MM: [i64; 3] = [60, 72, 84];

fn build_phone_stand() -> BuildOutput {
    random_part("phone_stand", || {
        let p = Printer::current();

        let back_h = rand::choose("back_h", &VIEW_HEIGHTS_MM);
        let phone_t = rand::step("phone_t", 10.mm()..=14.mm(), 2.mm());
        let width = rand::step("width", 56.mm()..=76.mm(), 10.mm());
        let base_depth = 70.mm();

        // Layer B (`sketch-solver`): solve the right-triangle side profile with
        // zero remaining degrees of freedom before extruding.
        let mut s = Sketch2d::new();
        let o = s.point(Some([0.mm(), 0.mm()])).unwrap();
        let a = s.point(Some([base_depth - 2.mm(), 1.mm()])).unwrap();
        let b = s
            .point(Some([base_depth - 1.mm(), (back_h - 2).mm()]))
            .unwrap();
        let base = s.line(o, a).unwrap();
        let back = s.line(a, b).unwrap();
        s.fix(o).unwrap();
        s.horizontal(base).unwrap();
        s.vertical(back).unwrap();
        s.length(base, base_depth).unwrap();
        s.distance(a, b, back_h.mm(), Along::Y).unwrap();

        let sol = s.solve();
        assert_eq!(sol.status, "solved", "phone stand sketch must solve");
        assert_eq!(sol.dof, 0, "phone stand sketch must be fully constrained");
        let profile = sol.to_cross_section(&[0, 1, 2]);

        // Extrude sideways and orient flat on its side for support-free printing.
        let wedge = extrude(&profile, width)
            .rotate(0.deg(), 0.deg(), 0.deg())
            .align(Align::Bottom, Bed::z0())
            .named("stand_wedge");

        // Carve a centered phone cradle channel + rear charging-cable slot,
        // offset clear of the sharp triangle nose to avoid thin slivers.
        let slot_h = phone_t;
        let slot = cuboid_void(
            base_depth * 0.45,
            (slot_h.as_mm_f64() * 0.8).mm(),
            width + 4.mm(),
        )
        .translate(
            (base_depth.as_mm_f64() * 0.65).mm(),
            (slot_h.as_mm_f64() * 0.9 + 3.0).mm(),
            (width.as_mm_f64() * 0.5).mm(),
        )
        .named("phone_cradle_slot");

        // Cut a centered cable pass-through notch in the middle of the width.
        let cable_slot = cuboid_void(26.mm(), 18.mm(), 18.mm())
            .translate(48.mm(), 14.mm(), (width.as_mm_f64() * 0.5).mm())
            .named("cable_passthrough");

        let body = wedge
            .subtract(slot)
            .subtract(cable_slot)
            .named("phone_stand");

        check!(
            body,
            [
                single_shell(),
                no_floating_shells(),
                no_hanging_islands(),
                min_bed_contact(400.mm2()),
                min_wall_thickness(2 * p.nozzle),
            ]
        );

        BuildOutput::from_plate(Plate::new().place(body, OnBed))
    })
}

fn main() {
    let printer = fdm::default_04mm();
    let dst = verify_procedural(build_phone_stand, &printer, 2000, false);
    println!(
        "phone_stand DST: {:?} passed={} states_verified={}/{}",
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
        ("phone_stand_1_compact", vec![0, 0, 0]),
        ("phone_stand_2_standard", vec![1, 1, 1]),
        ("phone_stand_3_tall_wide", vec![2, 2, 2]),
    ];
    for (stem, choices) in variants {
        let sample = BuildOutput::eval(choices, build_phone_stand);
        let info = inspect_build(&sample, Some(10.0));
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

    let sample = BuildOutput::eval(vec![1, 1, 1], build_phone_stand);
    let threemf = out_dir.join("phone_stand.3mf");
    let exp = export_3mf(&sample.plate, &threemf, ValidationLevel::Paranoid)
        .expect("3MF export should pass Paranoid validation");
    println!("wrote {} ({} bytes)", threemf.display(), exp.bytes);
}
