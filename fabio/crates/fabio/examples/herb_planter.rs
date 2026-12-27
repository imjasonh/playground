//! Procedural tapered planter pot with optional faceted profile, bottom
//! drainage holes, and optional attached rim lip.
//!
//! Run:
//!   cargo run --package fabio --example herb_planter

use fabio::export::{ValidationLevel, export_3mf};
use fabio::prelude::*;
use fabio::rand;
use fabio::render::render_sheet;
use fabio::verify::{DstMode, inspect_build, verify_procedural};
use std::path::PathBuf;

const SIDE_OPTIONS: [i32; 3] = [6, 8, 32]; // hex, octagonal, round

fn build_herb_planter() -> BuildOutput {
    random_part("herb_planter", || {
        let p = Printer::current();

        let sides = rand::choose("sides", &SIDE_OPTIONS);
        let base_r = rand::step("base_r", 24.mm()..=36.mm(), 6.mm());
        let height = rand::step("height", 44.mm()..=68.mm(), 12.mm());
        let drain_holes = rand::int("drain_holes", 1..=3);
        let wall = 3.2.mm();
        let floor = 4.0.mm();

        let top_r = base_r + 8.mm();
        let outer = cylinder_tapered(base_r.rad(), top_r.rad(), height, sides)
            .align(Align::Bottom, Bed::z0())
            .named("planter_outer");

        let cavity_h = height - floor + 2.mm();
        let cavity = cylinder_tapered((base_r - wall).rad(), (top_r - wall).rad(), cavity_h, sides)
            .align(Align::Bottom, floor)
            .as_void()
            .named("planter_cavity");

        // Reinforcing collar band flush with the top edge.
        let rim = cylinder_tapered(
            (top_r + 2.mm()).rad(),
            (top_r + 2.mm()).rad(),
            6.mm(),
            sides,
        )
        .align(Align::Bottom, height - 6.mm())
        .named("planter_rim");

        let mut pot = outer.union(rim).subtract(cavity).named("herb_planter");

        // Drainage holes through the floor.
        let center_drain = hole(3.mm().rad(), floor + 4.mm())
            .translate(0.mm(), 0.mm(), floor / 2)
            .named("drain_center");
        pot = pot.subtract(center_drain);

        if drain_holes >= 2 {
            let off = (base_r.as_mm_f64() * 0.45).mm();
            for sx in [-1i64, 1] {
                let d = hole(2.2.mm().rad(), floor + 4.mm())
                    .translate(sx * off, 0.mm(), floor / 2)
                    .named("drain_side");
                pot = pot.subtract(d);
            }
        }
        if drain_holes >= 3 {
            let off = (base_r.as_mm_f64() * 0.45).mm();
            for sy in [-1i64, 1] {
                let d = hole(2.2.mm().rad(), floor + 4.mm())
                    .translate(0.mm(), sy * off, floor / 2)
                    .named("drain_front_back");
                pot = pot.subtract(d);
            }
        }

        check!(
            pot,
            [
                single_shell(),
                no_floating_shells(),
                no_hanging_islands(),
                min_bed_contact(500.mm2()),
                min_wall_thickness(2 * p.nozzle),
            ]
        );

        BuildOutput::from_plate(Plate::new().place(pot, OnBed))
    })
}

fn main() {
    let printer = fdm::default_04mm();
    let dst = verify_procedural(build_herb_planter, &printer, 2000, false);
    println!(
        "herb_planter DST: {:?} passed={} states_verified={}/{}",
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
        ("herb_planter_1_hex_small", vec![0, 0, 0, 0]),
        ("herb_planter_2_oct_mid", vec![1, 1, 1, 1]),
        ("herb_planter_3_round_large", vec![2, 2, 2, 2]),
    ];
    for (stem, choices) in variants {
        let sample = BuildOutput::eval(choices, build_herb_planter);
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
        render_sheet(
            &sample,
            None,
            None,
            640,
            out_dir.join(format!("{stem}.png")),
        )
        .expect("render should succeed");
    }

    let sample = BuildOutput::eval(vec![2, 1, 1, 2], build_herb_planter);
    let threemf = out_dir.join("herb_planter.3mf");
    let exp = export_3mf(&sample.plate, &threemf, ValidationLevel::Paranoid)
        .expect("3MF export should pass Paranoid validation");
    println!("wrote {} ({} bytes)", threemf.display(), exp.bytes);
}
