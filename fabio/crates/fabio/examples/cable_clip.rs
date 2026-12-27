//! Procedural multi-slot desk cable organizer clip.
//!
//! Stresses `fabio::rand::walls` (printer-relative nozzle multiples), multi-hole
//! boolean subtractions, `KeepOut` cable envelopes, and exhaustive DST.
//!
//! Run:
//!   cargo run --package fabio --example cable_clip

use fabio::export::{ValidationLevel, export_3mf};
use fabio::prelude::*;
use fabio::rand;
use fabio::render::render_sheet;
use fabio::verify::{DstMode, inspect_build, verify_procedural};
use std::path::PathBuf;

fn build_cable_clip() -> BuildOutput {
    random_part("cable_clip", || {
        let p = Printer::current();

        let slots = rand::int("slots", 1..=3);
        let cable_dia = rand::step("cable_dia", 4.mm()..=7.mm(), 1.mm());
        let wall = rand::walls("wall_layers", 5..=7); // 2.0–2.8 mm on 0.4 mm nozzle

        let pitch = cable_dia + wall;
        let width = (slots * pitch.um()).um() + wall;
        let depth = 16.mm();
        let height = cable_dia + wall + 2.mm();
        let channel_r = cable_dia / 2;
        let mouth_w = (cable_dia.as_mm_f64() * 0.72).mm(); // slight snap-retention lip

        let mut body = cuboid(width, depth, height)
            .align(Align::Bottom, Bed::z0())
            .named("clip_body");

        let mut asm = Assembly::new();
        for i in 0..slots {
            let cx = ((i as f64 - (slots - 1) as f64 * 0.5) * pitch.as_mm_f64()).mm();
            let cz = wall + channel_r;

            // Cylindrical cable channel along Y.
            let channel = hole(channel_r.rad(), depth + 2.mm())
                .rotate(90.deg(), 0.deg(), 0.deg())
                .translate(cx, 0.mm(), cz)
                .named("cable_channel");

            // Narrow top snap-in mouth opening.
            let mouth = cuboid_void(mouth_w, depth + 2.mm(), height)
                .translate(cx, 0.mm(), cz + height / 2)
                .named("snap_mouth");

            body = body.subtract(channel).subtract(mouth);

            // Verify a slightly undersized cable core does not collide with the walls.
            let cable_ko = keepout_box(
                (cable_dia.as_mm_f64() * 0.5).mm(),
                (depth.as_mm_f64() - 2.0).mm(),
                (cable_dia.as_mm_f64() * 0.5).mm(),
            )
            .translate(cx, 0.mm(), cz)
            .named("cable_keepout");
            asm = asm.add_keepout(cable_ko, RigidTransform::IDENTITY);
        }

        asm = asm.add_solid(body, RigidTransform::IDENTITY);

        check!(
            body,
            [
                single_shell(),
                no_floating_shells(),
                no_hanging_islands(),
                keepout_disjoint(),
                min_bed_contact(80.mm2()),
                min_wall_thickness(2 * p.nozzle),
            ]
        );

        BuildOutput::new(asm, Plate::new().place(body, OnBed))
    })
}

fn main() {
    let printer = fdm::default_04mm();
    let dst = verify_procedural(build_cable_clip, &printer, 2000, false);
    println!(
        "cable_clip DST: {:?} passed={} states_verified={}/{}",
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
        ("cable_clip_1_single", vec![0, 0, 0]),
        ("cable_clip_2_dual", vec![1, 2, 1]),
        ("cable_clip_3_triple", vec![2, 3, 2]),
    ];
    for (stem, choices) in variants {
        let sample = BuildOutput::eval(choices, build_cable_clip);
        let info = inspect_build(&sample, Some(1.0));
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

    let sample = BuildOutput::eval(vec![2, 2, 1], build_cable_clip);
    let threemf = out_dir.join("cable_clip.3mf");
    let exp = export_3mf(&sample.plate, &threemf, ValidationLevel::Paranoid)
        .expect("3MF export should pass Paranoid validation");
    println!("wrote {} ({} bytes)", threemf.display(), exp.bytes);
}
