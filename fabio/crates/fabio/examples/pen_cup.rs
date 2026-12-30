//! Procedural desk pen cup with optional vertical decorative exterior flutes
//! and optional internal cross-dividers.
//!
//! Run:
//!   cargo run --package fabio --example pen_cup

use fabio::export::{ValidationLevel, export_3mf};
use fabio::prelude::*;
use fabio::rand;
use fabio::render::render_sheet;
use fabio::verify::{DstMode, inspect_build, verify_procedural};
use std::path::PathBuf;

const SIDES: [i32; 2] = [8, 32];

fn build_pen_cup() -> BuildOutput {
    random_part("pen_cup", || {
        let p = Printer::current();

        let sides = rand::choose("sides", &SIDES);
        let radius = rand::step("radius", 26.mm()..=34.mm(), 4.mm());
        let height = rand::step("height", 64.mm()..=88.mm(), 12.mm());
        let fluted = rand::bool("fluted");
        let divided = rand::bool("divided");

        let wall = 4.8.mm();
        let floor = 4.0.mm();

        let outer = cylinder_tapered(radius.rad(), radius.rad(), height, sides)
            .align(Align::Bottom, Bed::z0())
            .named("cup_outer");

        let cavity = cylinder_tapered(
            (radius - wall).rad(),
            (radius - wall).rad(),
            height - floor + 2.mm(),
            sides,
        )
        .align(Align::Bottom, floor)
        .as_void()
        .named("cup_cavity");

        let mut cup = outer.subtract(cavity).named("pen_cup");

        // Optional vertical decorative exterior flutes around the perimeter.
        if fluted {
            let flute_count = 12usize;
            for i in 0..flute_count {
                let angle_deg = (i as f64) * (360.0 / flute_count as f64);
                let rad = angle_deg.to_radians();
                let r_pos = radius.as_mm_f64() + 0.6;
                let fx = (r_pos * rad.cos()).mm();
                let fy = (r_pos * rad.sin()).mm();
                let flute = hole(2.2.mm().rad(), height - 10.mm())
                    .align(Align::Bottom, 6.mm())
                    .translate(fx, fy, 0.mm())
                    .named("flute");
                cup = cup.subtract(flute);
            }
        }

        // Optional internal cross-dividers separating pens/scissors/markers.
        if divided {
            let div_span = (radius - wall + 1.mm()) * 2;
            let div_h = height - floor - 4.mm();
            let d1 = cuboid(div_span, 2.mm(), div_h)
                .align(Align::Bottom, floor - 0.2.mm())
                .named("divider_x");
            let d2 = cuboid(2.mm(), div_span, div_h)
                .align(Align::Bottom, floor - 0.2.mm())
                .named("divider_y");
            cup = cup.union(d1).union(d2);
        }

        check!(
            cup,
            [
                single_shell(),
                no_floating_shells(),
                no_hanging_islands(),
                min_bed_contact(500.mm2()),
                min_wall_thickness(2 * p.nozzle),
            ]
        );

        BuildOutput::from_plate(Plate::new().place(cup, OnBed))
    })
}

fn main() {
    let printer = fdm::default_04mm();
    let dst = verify_procedural(build_pen_cup, &printer, 2000, false);
    println!(
        "pen_cup DST: {:?} passed={} states_verified={}/{}",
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
        ("pen_cup_1_oct_simple", vec![0, 0, 0, 0, 0]),
        ("pen_cup_2_fluted_divided", vec![1, 1, 1, 1, 1]),
        ("pen_cup_3_tall_fluted", vec![1, 2, 2, 1, 0]),
    ];
    for (stem, choices) in variants {
        let sample = BuildOutput::eval(choices, build_pen_cup);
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
        render_sheet(
            &sample,
            None,
            None,
            640,
            out_dir.join(format!("{stem}.png")),
        )
        .expect("render should succeed");
    }

    let sample = BuildOutput::eval(vec![1, 1, 1, 1, 1], build_pen_cup);
    let threemf = out_dir.join("pen_cup.3mf");
    let exp = export_3mf(&sample.plate, &threemf, ValidationLevel::Paranoid)
        .expect("3MF export should pass Paranoid validation");
    println!("wrote {} ({} bytes)", threemf.display(), exp.bytes);
}
