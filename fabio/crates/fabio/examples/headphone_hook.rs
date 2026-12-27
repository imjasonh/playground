//! Procedural under-desk screw-mount headphone hanger printed flat on its side
//! for strong layer lines across the weight-bearing cradle.
//!
//! Run:
//!   cargo run --package fabio --example headphone_hook

use fabio::export::{ValidationLevel, export_3mf};
use fabio::prelude::*;
use fabio::rand;
use fabio::render::render_sheet;
use fabio::verify::{DstMode, inspect_build, verify_procedural};
use std::path::PathBuf;

fn build_headphone_hook() -> BuildOutput {
    random_part("headphone_hook", || {
        let p = Printer::current();

        let cradle_w = rand::step("cradle_w", 34.mm()..=50.mm(), 8.mm());
        let drop_h = rand::step("drop_h", 26.mm()..=42.mm(), 8.mm());
        let band_d = rand::step("band_d", 24.mm()..=36.mm(), 6.mm());
        let thick = 5.6.mm();

        // Top under-desk mounting flange (lying flat on XY plane).
        let mount = cuboid(34.mm(), thick, band_d)
            .align(Align::Left, 0.mm())
            .align(Align::Front, drop_h)
            .align(Align::Bottom, Bed::z0())
            .named("desk_flange");

        // Vertical drop neck overlapping 0.4 mm into mount.
        let neck = cuboid(thick, drop_h + 0.4.mm(), band_d)
            .align(Align::Left, 0.mm())
            .align(Align::Front, 0.mm())
            .align(Align::Bottom, Bed::z0())
            .named("vertical_neck");

        // Horizontal headphone cradle saddle overlapping 0.4 mm into neck.
        let saddle = cuboid(cradle_w, thick, band_d)
            .align(Align::Left, 0.mm())
            .align(Align::Front, 0.mm())
            .align(Align::Bottom, Bed::z0())
            .named("cradle_saddle");

        // Front upward retention lip keeping the headband from sliding off.
        let lip = cuboid(thick, 14.mm(), band_d)
            .align(Align::Left, cradle_w - thick)
            .align(Align::Front, 0.mm())
            .align(Align::Bottom, Bed::z0())
            .named("front_lip");

        // Two countersunk-style screw holes through the under-desk flange.
        let h1 = hole(2.2.mm().rad(), thick + 4.mm())
            .rotate(90.deg(), 0.deg(), 0.deg())
            .translate(16.mm(), drop_h + thick / 2, 7.mm())
            .named("screw_a");
        let h2 = hole(2.2.mm().rad(), thick + 4.mm())
            .rotate(90.deg(), 0.deg(), 0.deg())
            .translate(26.mm(), drop_h + thick / 2, band_d - 7.mm())
            .named("screw_b");

        let body = mount
            .union(neck)
            .union(saddle)
            .union(lip)
            .subtract(h1)
            .subtract(h2)
            .named("headphone_hook");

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
    let dst = verify_procedural(build_headphone_hook, &printer, 2000, false);
    println!(
        "headphone_hook DST: {:?} passed={} states_verified={}/{}",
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
        ("headphone_hook_1_compact", vec![0, 0, 0]),
        ("headphone_hook_2_standard", vec![1, 1, 1]),
        ("headphone_hook_3_wide", vec![2, 2, 2]),
    ];
    for (stem, choices) in variants {
        let sample = BuildOutput::eval(choices, build_headphone_hook);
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

    let sample = BuildOutput::eval(vec![1, 1, 1], build_headphone_hook);
    let threemf = out_dir.join("headphone_hook.3mf");
    let exp = export_3mf(&sample.plate, &threemf, ValidationLevel::Paranoid)
        .expect("3MF export should pass Paranoid validation");
    println!("wrote {} ({} bytes)", threemf.display(), exp.bytes);
}
