//! Procedural heavy-duty wall hook printed flat on its side for maximum
//! layer-line strength under downward load.
//!
//! Run:
//!   cargo run --package fabio --example wall_hook

use fabio::export::{ValidationLevel, export_3mf};
use fabio::prelude::*;
use fabio::rand;
use fabio::render::render_sheet;
use fabio::verify::{DstMode, inspect_build, verify_procedural};
use std::path::PathBuf;

fn build_wall_hook() -> BuildOutput {
    random_part("wall_hook", || {
        let p = Printer::current();

        let width = rand::step("width", 14.mm()..=26.mm(), 6.mm());
        let reach = rand::step("reach", 28.mm()..=44.mm(), 8.mm());
        let lip_h = rand::step("lip_h", 14.mm()..=22.mm(), 4.mm());
        let wall = rand::walls("wall_layers", 12..=15); // 4.8–6.0 mm

        let plate_h = 46.mm();
        let plate_t = wall;

        // Vertical wall-mounting backplate (built in XY plane for flat side-print).
        let backplate = cuboid(plate_t, plate_h, width)
            .align(Align::Left, 0.mm())
            .align(Align::Front, 0.mm())
            .align(Align::Bottom, Bed::z0())
            .named("backplate");

        // Horizontal support arm overlapping 0.4 mm into backplate.
        let arm = cuboid(reach + 0.4.mm(), wall, width)
            .align(Align::Left, plate_t - 0.4.mm())
            .align(Align::Front, 6.mm())
            .align(Align::Bottom, Bed::z0())
            .named("hook_arm");

        // Upward anti-slip tip lip at the end of the arm.
        let tip = cuboid(wall, lip_h + 0.4.mm(), width)
            .align(Align::Left, plate_t + reach - wall)
            .align(Align::Front, 6.mm() + wall - 0.4.mm())
            .align(Align::Bottom, Bed::z0())
            .named("tip_lip");

        // Gusset block reinforcing the inside corner of the hook (half-diagonal
        // 4.24 mm fits cleanly inside the minimum 4.8 mm backplate/arm walls).
        let gusset = cuboid(6.mm(), 6.mm(), width)
            .rotate(0.deg(), 0.deg(), 45.deg())
            .translate(plate_t, 6.mm() + wall, width / 2)
            .named("corner_gusset");

        // Two mounting screw holes through the backplate (along X).
        let hole_r = 2.2.mm();
        let hole_top = hole(hole_r.rad(), plate_t + 4.mm())
            .rotate(0.deg(), 90.deg(), 0.deg())
            .translate(plate_t / 2, plate_h - 8.mm(), width / 2)
            .named("mount_hole_top");
        let hole_bot = hole(hole_r.rad(), plate_t + 4.mm())
            .rotate(0.deg(), 90.deg(), 0.deg())
            .translate(plate_t / 2, 10.mm(), width / 2)
            .named("mount_hole_bot");

        let hook = backplate
            .union(arm)
            .union(tip)
            .union(gusset)
            .subtract(hole_top)
            .subtract(hole_bot)
            .named("wall_hook");

        check!(
            hook,
            [
                single_shell(),
                no_floating_shells(),
                no_hanging_islands(),
                min_bed_contact(300.mm2()),
                min_wall_thickness(2 * p.nozzle),
            ]
        );

        BuildOutput::from_plate(Plate::new().place(hook, OnBed))
    })
}

fn main() {
    let printer = fdm::default_04mm();
    let dst = verify_procedural(build_wall_hook, &printer, 2000, false);
    println!(
        "wall_hook DST: {:?} passed={} states_verified={}/{}",
        dst.mode, dst.passed, dst.states_verified, dst.estimated_cardinality
    );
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
        ("wall_hook_1_compact", vec![0, 0, 0, 0]),
        ("wall_hook_2_standard", vec![1, 1, 1, 1]),
        ("wall_hook_3_heavy", vec![2, 2, 2, 3]),
    ];
    for (stem, choices) in variants {
        let sample = BuildOutput::eval(choices, build_wall_hook);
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
        render_sheet(
            &sample,
            None,
            None,
            640,
            out_dir.join(format!("{stem}.png")),
        )
        .expect("render should succeed");
    }

    let sample = BuildOutput::eval(vec![1, 1, 1, 1], build_wall_hook);
    let threemf = out_dir.join("wall_hook.3mf");
    let exp = export_3mf(&sample.plate, &threemf, ValidationLevel::Paranoid)
        .expect("3MF export should pass Paranoid validation");
    println!("wrote {} ({} bytes)", threemf.display(), exp.bytes);
}
