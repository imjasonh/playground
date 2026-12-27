//! Mechanisms & Multi-Part Stress Tests (ported from iconic open-source CAD repos):
//! 1. Print-in-Place Herringbone Planetary Gearbox (`PolyGear` / `chrisspen/gears`)
//! 2. Print-in-Place Knuckle Hinge (`BOSL2 hinges.scad`) + 45°-Flank Screw-Top Jar
//!    (`tanius/openscad-models`)
//! 3. `YAPP_Box`-style Parametric ESP32 PCB Enclosure (`mrWheel/YAPP_Box`) with
//!    interlocking lip ridge, tapered `snap_fit_hook` clips, PCB standoffs,
//!    6-face cutouts, `Assembly` keepout checks, and `FlipZ` dual-part plate.
//!
//! Exports all 3 `.3mf` archives, runs `verify_build`, `validate_3mf_archive`,
//! headless `prusa-slicer` slicing, and renders preview PNGs to `fabio/docs/examples/`.

use fabio::export::{ValidationLevel, export_3mf, run_slicer_check, validate_3mf_archive};
use fabio::prelude::*;
use fabio::render::{ViewKind, render_single};
use std::path::PathBuf;

fn build_planetary_gearbox() -> BuildOutput {
    BuildOutput::eval(vec![], || {
        // 12T sun + 4x 9T planets + 30T ring: (12 + 30) % 4 != 0, so use 3 planets (42 % 3 == 0)!
        let gs = planetary_gearset(12, 9, 3, 1.8.mm(), 10.mm(), 22.deg(), 0.35.mm(), 4.5.mm())
            .expect("valid planetary gearset");

        let mut plate = Plate::new()
            .place(gs.ring, Placement::Exact(RigidTransform::IDENTITY))
            .place(gs.sun, Placement::Exact(RigidTransform::IDENTITY));
        for p in &gs.planets {
            plate = plate.place(*p, Placement::Exact(RigidTransform::IDENTITY));
        }

        // Verify all 5 bodies are watertight, non-floating, and separate shells (not fused!).
        check!(
            gs.ring,
            [
                watertight(),
                expected_shells(5),
                no_floating_shells(),
                min_plate_clearance(0.10.mm()),
                fits_bed()
            ]
        );
        BuildOutput::from_plate(plate.with_cooling(CoolingProfile::pla()))
    })
}

fn build_hinge_and_screw_jar() -> BuildOutput {
    BuildOutput::eval(vec![], || {
        // 1. Print-in-place 5-knuckle captive-cone hinge
        let (leaf_a, leaf_b) = pip_knuckle_hinge(&PipHingeSpec::standard(16.mm(), 44.mm(), 7.mm()));

        // 2. 45°-flank helical screw-top jar + matching internally-threaded lid
        let thread = ThreadSpec::fdm_coarse(36.mm().dia(), 3.2.mm(), 10.mm());
        let jar_base = cylinder_segments(19.mm().rad(), 22.mm(), 48)
            .align(Align::Bottom, Bed::z0())
            .union(external_thread(&thread, 40).align(Align::Bottom, 21.mm()))
            .subtract(hole_segments(14.5.mm().rad(), 31.mm(), 48).align(Align::Bottom, 2.5.mm()))
            .named("screw_jar_body");

        let lid_h = 12.2.mm();
        let lid = cylinder_segments(21.5.mm().rad(), lid_h, 48)
            .align(Align::Bottom, Bed::z0())
            .subtract(internal_thread_void(&thread, 40).align(Align::Bottom, 2.6.mm()))
            .named("screw_jar_lid");

        let plate = Plate::new()
            .place(leaf_a, Placement::Exact(RigidTransform::IDENTITY))
            .place(leaf_b, Placement::Exact(RigidTransform::IDENTITY))
            .place(jar_base, Placement::RightOf { gap: 10.mm() })
            .place(lid, Placement::RightOf { gap: 8.mm() })
            .with_cooling(CoolingProfile::pla());

        check!(
            jar_base,
            [
                watertight(),
                expected_shells(4),
                no_floating_shells(),
                min_plate_clearance(0.15.mm()),
                fits_bed()
            ]
        );
        BuildOutput::from_plate(plate)
    })
}

fn build_yapp_esp32_enclosure(printer: &Printer) -> BuildOutput {
    BuildOutput::eval(vec![], || {
        let pcb_l = 52.mm();
        let pcb_w = 30.mm();
        let pad = 4.mm();
        let wall = 6.perimeters().to_length(printer); // 2.4 mm
        let base_h = 16.mm();
        let lid_h = 8.mm();
        let ridge_h = 3.2.mm();
        let ridge_slack = 0.35.mm();

        let inner_l = pcb_l + pad * 2;
        let inner_w = pcb_w + pad * 2;
        let outer_l = inner_l + wall * 2;
        let outer_w = inner_w + wall * 2;

        // Base shell with interlocking lip ridge
        let base_outer = extrude(&rounded_rect_section(outer_l, outer_w, 3.mm(), 12), base_h)
            .align(Align::Bottom, Bed::z0());
        let base_inner = extrude_void(
            &rounded_rect_section(inner_l, inner_w, 1.5.mm(), 12),
            base_h + 1.mm(),
        )
        .align(Align::Bottom, 2.mm());

        // 4 PCB standoffs inside base
        let mut standoffs = Vec::new();
        for sx in [-22.0, 22.0] {
            for sy in [-11.5, 11.5] {
                let post = cylinder_segments(3.2.mm().rad(), 5.mm(), 20)
                    .align(Align::Bottom, 1.8.mm())
                    .translate(sx.mm(), sy.mm(), 0.mm());
                standoffs.push(post);
            }
        }

        // 4 tapered cantilever snap-fit hooks along the two long walls
        let clip_spec = SnapFitSpec::enclosure_clip();
        let mut clips = Vec::new();
        for sx in [-14.0, 14.0] {
            let c_pos = snap_fit_hook(&clip_spec)
                .rotate(0.deg(), 0.deg(), 90.deg())
                .align(Align::Bottom, base_h - 4.mm())
                .translate(sx.mm(), (0.5 * inner_w.as_mm_f64() - 0.1).mm(), 0.mm());
            let c_neg = snap_fit_hook(&clip_spec)
                .rotate(0.deg(), 0.deg(), (-90).deg())
                .align(Align::Bottom, base_h - 4.mm())
                .translate(sx.mm(), (-(0.5 * inner_w.as_mm_f64() - 0.1)).mm(), 0.mm());
            clips.push(c_pos);
            clips.push(c_neg);
        }

        // USB-C front cutout + PG7 cable-gland back cutout + side ventilation slots
        let usbc = cuboid_void(10.mm(), 10.mm(), 4.5.mm())
            .align(Align::Bottom, 7.5.mm())
            .translate((-0.5 * outer_l.as_mm_f64()).mm(), 0.mm(), 0.mm());
        let gland = teardrop_hole(6.mm().rad(), wall + 6.mm(), 24)
            .rotate(0.deg(), 90.deg(), 0.deg())
            .translate((0.5 * outer_l.as_mm_f64()).mm(), 0.mm(), 9.mm());

        let mut base_parts = vec![base_outer];
        base_parts.extend(standoffs);
        base_parts.extend(clips);
        let base = Solid::union_all(&base_parts)
            .subtract_all(&[base_inner, usbc, gland])
            .named("yapp_base");

        // Matching lid with recessed mating lip + snap-clip catch slots
        let lid_outer = extrude(&rounded_rect_section(outer_l, outer_w, 3.mm(), 12), lid_h)
            .align(Align::Bottom, Bed::z0());
        let lid_inner = extrude_void(
            &rounded_rect_section(
                inner_l - ridge_slack * 2,
                inner_w - ridge_slack * 2,
                1.5.mm(),
                12,
            ),
            lid_h + 1.mm(),
        )
        .align(Align::Bottom, 2.mm());
        let lid_lip = extrude(
            &rounded_rect_section(
                inner_l - ridge_slack * 2,
                inner_w - ridge_slack * 2,
                1.5.mm(),
                12,
            ),
            ridge_h,
        )
        .align(Align::Bottom, lid_h - 0.2.mm());
        let lid_lip_void = extrude_void(
            &rounded_rect_section(inner_l - 3.6.mm(), inner_w - 3.6.mm(), 1.mm(), 12),
            ridge_h + 2.mm(),
        )
        .align(Align::Bottom, lid_h - 1.mm());
        let lid = lid_outer
            .union(lid_lip)
            .subtract_all(&[lid_inner, lid_lip_void])
            .named("yapp_lid");

        // Assembly check: ESP32 PCB keepout sits on top of standoffs (Z=7.2..13.2) with zero collision!
        let pcb_ko = keepout_box(pcb_l, pcb_w, 6.mm()).named("esp32_pcb_keepout");
        let asm = Assembly::new()
            .add_solid(base, RigidTransform::IDENTITY)
            .add_keepout(
                pcb_ko,
                RigidTransform::translation(0.mm(), 0.mm(), 10.2.mm()),
            );

        let standoff_mod = cuboid(50.mm(), 28.mm(), 7.mm())
            .align(Align::Bottom, Bed::z0())
            .named("standoff_reinforcement");

        check!(
            base,
            [
                watertight(),
                expected_shells(2),
                no_floating_shells(),
                keepout_disjoint(),
                fits_bed()
            ]
        );

        let plate = Plate::new()
            .place(base, OnBed)
            .add_modifier_for_last(standoff_mod, ModifierSettings::solid_reinforcement())
            .place(lid, Placement::RightOf { gap: 8.mm() })
            .with_cooling(CoolingProfile::petg());
        BuildOutput::new(asm, plate)
    })
}

fn export_verify_and_render(
    stem: &str,
    out: &BuildOutput,
    printer: &Printer,
    out_dir: &std::path::Path,
    docs_dir: &std::path::Path,
) {
    let vrep = verify_build(out, printer);
    assert!(
        vrep.passed,
        "{stem} failed verify_build:\n{}",
        vrep.format_human(&out.provenance)
    );
    let path = out_dir.join(format!("{stem}.3mf"));
    let erep = export_3mf(&out.plate, &path, ValidationLevel::Paranoid)
        .unwrap_or_else(|e| panic!("{stem} 3MF export failed: {e}"));
    let audit =
        validate_3mf_archive(&path).unwrap_or_else(|e| panic!("{stem} archive audit failed: {e}"));
    let slicer_tag = match run_slicer_check(&path, None) {
        Some(sc) => {
            assert!(
                sc.ok,
                "{stem} failed headless {} slice:\nstdout:\n{}\nstderr:\n{}",
                sc.slicer, sc.stdout_tail, sc.stderr_tail
            );
            format!("{}:OK", sc.slicer)
        }
        None => "slicer:none".to_string(),
    };
    render_single(
        out,
        None,
        ViewKind::Iso,
        None,
        1024,
        docs_dir.join(format!("stress_{stem}.png")),
    )
    .expect("render should succeed");
    println!(
        "[OK] {stem:<28} {:>7} B | tris={:<6} | {slicer_tag}",
        erep.bytes, audit.total_triangles
    );
}

fn main() {
    let printer = fdm::default_04mm();
    let out_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/validated_3mf");
    let docs_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/examples");
    std::fs::create_dir_all(&out_dir).expect("create validated_3mf dir");

    export_verify_and_render(
        "planetary_gearbox",
        &build_planetary_gearbox(),
        &printer,
        &out_dir,
        &docs_dir,
    );
    export_verify_and_render(
        "hinge_and_screw_jar",
        &build_hinge_and_screw_jar(),
        &printer,
        &out_dir,
        &docs_dir,
    );
    export_verify_and_render(
        "yapp_esp32_enclosure",
        &build_yapp_esp32_enclosure(&printer),
        &printer,
        &out_dir,
        &docs_dir,
    );
}
