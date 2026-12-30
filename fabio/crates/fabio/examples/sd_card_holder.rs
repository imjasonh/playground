//! Procedural SD and microSD card organizer tray.
//!
//! Run:
//!   cargo run --package fabio --example sd_card_holder

use fabio::export::{ValidationLevel, export_3mf};
use fabio::prelude::*;
use fabio::rand;
use fabio::render::render_sheet;
use fabio::verify::{DstMode, inspect_build, verify_procedural};
use std::path::PathBuf;

fn build_sd_card_holder() -> BuildOutput {
    random_part("sd_card_holder", || {
        let p = Printer::current();

        let sd_slots = rand::int("sd_slots", 0..=6);
        let micro_slots = rand::int("micro_slots", 2..=6);
        let height = rand::step("height", 10.mm()..=14.mm(), 2.mm());

        let sd_w = 25.0;
        let sd_t = 2.6;
        let micro_w = 12.0;
        let micro_t = 1.6;
        let pitch_sd = 5.6;
        let pitch_micro = 4.6;

        let cols = sd_slots.max(micro_slots).max(2);
        let width = (cols as f64 * pitch_sd + 12.0).max(if sd_slots > 0 { 36.0 } else { 28.0 });
        let depth = if sd_slots > 0 { 48.0 } else { 24.0 };

        let mut body = cuboid(width.mm(), depth.mm(), height)
            .align(Align::Bottom, Bed::z0())
            .named("tray_body");

        let slot_depth = height - 2.4.mm();

        // Carve full-size SD slots if requested (arranged along X, standing upright).
        if sd_slots > 0 {
            let sd_y = if micro_slots > 0 { -9.5 } else { 0.0 };
            for i in 0..sd_slots {
                let x = (i as f64 - (sd_slots - 1) as f64 * 0.5) * pitch_sd;
                let cut = cuboid_void(sd_t.mm(), sd_w.mm(), slot_depth + 2.mm())
                    .translate(x.mm(), sd_y.mm(), height - slot_depth / 2 + 1.mm())
                    .named("sd_slot");
                body = body.subtract(cut);
            }
        }

        // Carve microSD slots along X.
        let micro_y = if sd_slots > 0 { 14.0 } else { 0.0 };
        for i in 0..micro_slots {
            let x = (i as f64 - (micro_slots - 1) as f64 * 0.5) * pitch_micro;
            let cut = cuboid_void(micro_t.mm(), micro_w.mm(), slot_depth + 2.mm())
                .translate(x.mm(), micro_y.mm(), height - slot_depth / 2 + 1.mm())
                .named("micro_sd_slot");
            body = body.subtract(cut);
        }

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
    let dst = verify_procedural(build_sd_card_holder, &printer, 2000, false);
    println!(
        "sd_card_holder DST: {:?} passed={} states_verified={}/{}",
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
        ("sd_card_holder_1_micro4", vec![0, 2, 0]),
        ("sd_card_holder_2_mixed", vec![4, 2, 1]),
        ("sd_card_holder_3_large", vec![6, 4, 2]),
    ];
    for (stem, choices) in variants {
        let sample = BuildOutput::eval(choices, build_sd_card_holder);
        let info = inspect_build(&sample, Some(8.0));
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

    let sample = BuildOutput::eval(vec![4, 2, 1], build_sd_card_holder);
    let threemf = out_dir.join("sd_card_holder.3mf");
    let exp = export_3mf(&sample.plate, &threemf, ValidationLevel::Paranoid)
        .expect("3MF export should pass Paranoid validation");
    println!("wrote {} ({} bytes)", threemf.display(), exp.bytes);
}
