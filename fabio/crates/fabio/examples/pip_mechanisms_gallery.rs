//! Print-in-Place & Moving Mechanisms Gallery — verifies, slices, and renders:
//! 1. **Double-V Hourglass Roller Bearing** (`PipBearingSpec`) — 45° chevron races + 10 captive rollers
//! 2. **45° Dovetail Linear Slide** (`DovetailSlideSpec`) — captive carriage + end-stop
//! 3. **Quarter-Turn Bayonet Twist Lock** (`BayonetLockSpec`) — 45°-roofed J-slot + 3 cam lugs
//! 4. **Compliant Ratchet & Pawl** (`RatchetSpec`) — 16-tooth sawtooth wheel + 2 spiral-flexure pawls
//!
//! Every mechanism is verified with `fabio-verify` (watertight, no floating shells, print
//! clearances, and BVH `swept_clearance` kinematic motion checks), exported to Paranoid-validated
//! 3MF, checked with `prusa-slicer`, and rendered to `docs/examples/pip_*.png`.
//!
//! Run:
//!   cargo run --release --package fabio --example pip_mechanisms_gallery

use fabio::export::{ValidationLevel, export_3mf, run_slicer_check, validate_3mf_archive};
use fabio::prelude::*;
use fabio::render::{CutPlane, ViewKind, render_assembly_single, render_single};
use std::path::PathBuf;
use std::time::Instant;

fn verify_and_export(name: &str, out: &BuildOutput, printer: &Printer, out_dir: &std::path::Path) {
    let rep = verify_build(out, printer);
    assert!(
        rep.passed,
        "{name} verification failed: {:?}",
        rep.outcomes
            .iter()
            .filter(|o| o.is_fail())
            .collect::<Vec<_>>()
    );
    let tmf = out_dir.join(format!("{name}.3mf"));
    export_3mf(&out.plate, &tmf, ValidationLevel::Paranoid).expect("export Paranoid 3MF");
    validate_3mf_archive(&tmf).unwrap_or_else(|e| panic!("{name} 3MF audit failed: {e}"));
    let slicer_status = match run_slicer_check(&tmf, None) {
        Some(sc) => {
            assert!(
                sc.ok,
                "{name} failed {}:\n{}\n{}",
                sc.slicer, sc.stdout_tail, sc.stderr_tail
            );
            format!("{}:OK", sc.slicer)
        }
        None => "slicer:SKIPPED".to_string(),
    };
    println!("  [PASS] {name:<24} | 3MF Paranoid + {slicer_status}");
}

fn render_animations() {
    let t0 = Instant::now();
    let frames_dir =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/pip_mechanisms/anim_frames");
    std::fs::create_dir_all(&frames_dir).expect("create anim_frames dir");
    let sz = 480;

    // 1. Roller bearing: 16 frames of inner race rotating 0°..360° + rollers orbiting at epicyclic cage ratio!
    let b_spec = PipBearingSpec::standard();
    for i in 0..16usize {
        let deg = 360.0 * i as f64 / 16.0;
        let asm_out = BuildOutput::eval(vec![], || {
            let b = pip_roller_bearing(&b_spec);
            // Epicyclic cage speed ≈ 0.42 * inner race speed
            let cage_deg = deg * 0.42;
            let inner = b.inner_race.rotate(0.deg(), 0.deg(), deg.deg());
            let mut asm = Assembly::new()
                .add_solid(inner, RigidTransform::IDENTITY)
                .add_solid(b.outer_race, RigidTransform::IDENTITY);
            for &r in &b.rollers {
                let orbited = r.rotate(0.deg(), 0.deg(), cage_deg.deg());
                asm = asm.add_solid(orbited, RigidTransform::IDENTITY);
            }
            BuildOutput::new(asm, Plate::new())
        });
        render_assembly_single(
            &asm_out,
            ViewKind::Iso,
            None,
            sz,
            frames_dir.join(format!("bearing_{i:02}.png")),
        )
        .expect("render bearing frame");
    }

    // 2. Dovetail slide: 13 frames of carriage sliding 0 -> stroke along +Y
    let s_spec = DovetailSlideSpec::standard();
    for i in 0..=12usize {
        let frac = i as f64 / 12.0;
        let asm_out = BuildOutput::eval(vec![], || {
            let s = dovetail_slide(&s_spec);
            let dy = s.stroke.as_mm_f64() * frac;
            let moved = s.carriage.translate(0.mm(), dy.mm(), 0.mm());
            let asm = Assembly::new()
                .add_solid(s.rail, RigidTransform::IDENTITY)
                .add_solid(moved, RigidTransform::IDENTITY);
            BuildOutput::new(asm, Plate::new())
        });
        render_assembly_single(
            &asm_out,
            ViewKind::Iso,
            None,
            sz,
            frames_dir.join(format!("slide_{i:02}.png")),
        )
        .expect("render slide frame");
    }

    // 3. Bayonet lock: 16 frames (0..=7 axial insert down into collar, 8..=15 twist 0°->45° to lock)
    let bay_spec = BayonetLockSpec::standard();
    for i in 0..16usize {
        let asm_out = BuildOutput::eval(vec![], || {
            let b = bayonet_lock(&bay_spec);
            let plug = if i < 8 {
                let frac = 1.0 - (i as f64 / 7.0);
                let dz = b.insert_stroke.as_mm_f64() * frac;
                b.plug_inserted.translate(0.mm(), 0.mm(), dz.mm())
            } else {
                let frac = (i - 8) as f64 / 7.0;
                let deg = b.twist_angle.as_deg_f64() * frac;
                b.plug_inserted.rotate(0.deg(), 0.deg(), deg.deg())
            };
            let asm = Assembly::new()
                .add_solid(b.collar, RigidTransform::IDENTITY)
                .add_solid(plug, RigidTransform::IDENTITY);
            BuildOutput::new(asm, Plate::new())
        });
        render_assembly_single(
            &asm_out,
            ViewKind::IsoBack,
            Some(CutPlane {
                axis: 1,
                value: 0.0,
            }),
            sz,
            frames_dir.join(format!("bayonet_{i:02}.png")),
        )
        .expect("render bayonet frame");
    }

    // 4. Ratchet & Pawl: 16 frames of 16-tooth sawtooth wheel rotating smoothly (1 full tooth pitch = 22.5° × 2 = 45° seamless loop)
    let r_spec = RatchetSpec::standard();
    for i in 0..16usize {
        let deg = 45.0 * i as f64 / 16.0;
        let asm_out = BuildOutput::eval(vec![], || {
            let r = pip_ratchet(&r_spec);
            let wheel = r.wheel.rotate(0.deg(), 0.deg(), deg.deg());
            let asm = Assembly::new()
                .add_solid(wheel, RigidTransform::IDENTITY)
                .add_solid(r.housing, RigidTransform::IDENTITY);
            BuildOutput::new(asm, Plate::new())
        });
        render_assembly_single(
            &asm_out,
            ViewKind::Iso,
            None,
            sz,
            frames_dir.join(format!("ratchet_{i:02}.png")),
        )
        .expect("render ratchet frame");
    }

    println!(
        "Rendered all 61 animation frames in {:.2}s to {}",
        t0.elapsed().as_secs_f64(),
        frames_dir.display()
    );
}

fn main() {
    if std::env::args().any(|a| a == "--animate") {
        render_animations();
        return;
    }

    let t0 = Instant::now();
    let printer = fdm::default_04mm();
    let out_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/pip_mechanisms");
    let docs_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/examples");
    std::fs::create_dir_all(&out_dir).expect("create target/pip_mechanisms");
    std::fs::create_dir_all(&docs_dir).expect("create docs/examples");

    println!("=== Print-in-Place & Moving Mechanisms Gallery ===");

    // 1. Print-in-Place Double-V Hourglass Roller Bearing (3-color AMS: outer race, inner race, rollers)
    let bearing_outer_fil = Filament::from_hex(1, "Graphite Slate", "#475569");
    let bearing_inner_fil = Filament::from_hex(2, "Cobalt Blue", "#2563EB");
    let bearing_roller_fil = Filament::from_hex(3, "Signal Orange", "#EA580C");
    let bearing_out = BuildOutput::eval(vec![], || {
        let b = pip_roller_bearing(&PipBearingSpec::standard());
        let mut plate = Plate::new()
            .place_with_filament(
                b.inner_race,
                Placement::Exact(RigidTransform::IDENTITY),
                bearing_inner_fil.clone(),
            )
            .place_with_filament(
                b.outer_race,
                Placement::Exact(RigidTransform::IDENTITY),
                bearing_outer_fil.clone(),
            );
        let mut asm = Assembly::new()
            .add_solid_with_filament(
                b.inner_race,
                RigidTransform::IDENTITY,
                bearing_inner_fil.clone(),
            )
            .add_solid_with_filament(
                b.outer_race,
                RigidTransform::IDENTITY,
                bearing_outer_fil.clone(),
            );
        for &r in &b.rollers {
            plate = plate.place_with_filament(
                r,
                Placement::Exact(RigidTransform::IDENTITY),
                bearing_roller_fil.clone(),
            );
            asm = asm.add_solid_with_filament(
                r,
                RigidTransform::IDENTITY,
                bearing_roller_fil.clone(),
            );
        }
        check!(
            b.inner_race,
            [
                watertight(),
                no_floating_shells(),
                max_overhang(46.deg()),
                min_clearance(b.rollers[0], 0.25.mm()),
                swept_revolute_clearance(
                    b.rollers[0],
                    [0.0, 0.0, 0.0],
                    [0.0, 0.0, 1.0],
                    0.0,
                    360.0,
                    18,
                    0.25.mm(),
                ),
                multicolor_valid(),
            ]
        );
        check!(
            b.outer_race,
            [watertight(), min_clearance(b.rollers[0], 0.25.mm())]
        );
        BuildOutput::new(asm, plate)
    });
    verify_and_export("pip_1_roller_bearing", &bearing_out, &printer, &out_dir);
    let bearing_stls =
        fabio::export::export_stl_by_filament(&bearing_out.plate, &out_dir, "pip_1_roller_bearing")
            .expect("export per-filament bearing STLs");
    println!(
        "  [STLs] pip_1_roller_bearing     | {} aligned per-filament STLs exported",
        bearing_stls.len()
    );
    render_assembly_single(
        &bearing_out,
        ViewKind::IsoBack,
        Some(CutPlane {
            axis: 1,
            value: 0.0,
        }),
        960,
        docs_dir.join("pip_1_roller_bearing.png"),
    )
    .expect("render roller bearing cutaway");

    // 2. Print-in-Place 45° Dovetail Linear Slide
    let slide_out = BuildOutput::eval(vec![], || {
        let s = dovetail_slide(&DovetailSlideSpec::standard());
        let plate = Plate::new()
            .place(s.rail, Placement::Exact(RigidTransform::IDENTITY))
            .place(s.carriage, Placement::Exact(RigidTransform::IDENTITY));
        let asm = Assembly::new()
            .add_solid(s.rail, RigidTransform::IDENTITY)
            .add_solid(s.carriage, RigidTransform::IDENTITY);
        check!(
            s.rail,
            [
                watertight(),
                no_floating_shells(),
                min_clearance(s.carriage, 0.25.mm()),
                swept_prismatic_clearance(
                    s.carriage,
                    [0.0, 1.0, 0.0],
                    0.0,
                    s.stroke.as_mm_f64(),
                    16,
                    0.25.mm(),
                ),
            ]
        );
        BuildOutput::new(asm, plate)
    });
    verify_and_export("pip_2_dovetail_slide", &slide_out, &printer, &out_dir);
    render_assembly_single(
        &slide_out,
        ViewKind::Iso,
        None,
        960,
        docs_dir.join("pip_2_dovetail_slide.png"),
    )
    .expect("render dovetail slide");

    // 3. Support-Free Quarter-Turn Bayonet Twist Lock (flat print plate + assembled cutaway)
    let bayonet_out = BuildOutput::eval(vec![], || {
        let b = bayonet_lock(&BayonetLockSpec::standard());
        // Print plug upside-down on its flat cap next to the collar for 100% support-free flat print
        let plug_print = b
            .plug_inserted
            .rotate(180.deg(), 0.deg(), 0.deg())
            .align(Align::Bottom, Bed::z0())
            .translate(50.mm(), 0.mm(), 0.mm())
            .named("bayonet_plug_print");
        let plate = Plate::new()
            .place(b.collar, Placement::Exact(RigidTransform::IDENTITY))
            .place(plug_print, Placement::Exact(RigidTransform::IDENTITY));
        let asm = Assembly::new()
            .add_solid(b.collar, RigidTransform::IDENTITY)
            .add_solid(b.plug_inserted, RigidTransform::IDENTITY);
        check!(
            b.collar,
            [
                watertight(),
                no_floating_shells(),
                swept_prismatic_clearance(
                    b.plug_inserted,
                    [0.0, 0.0, 1.0],
                    0.0,
                    b.insert_stroke.as_mm_f64(),
                    12,
                    0.20.mm(),
                ),
                swept_revolute_clearance(
                    b.plug_inserted,
                    [0.0, 0.0, 0.0],
                    [0.0, 0.0, 1.0],
                    0.0,
                    b.twist_angle.as_deg_f64(),
                    12,
                    0.20.mm(),
                ),
            ]
        );
        BuildOutput::new(asm, plate)
    });
    verify_and_export("pip_3_bayonet_lock", &bayonet_out, &printer, &out_dir);
    render_assembly_single(
        &bayonet_out,
        ViewKind::IsoBack,
        Some(CutPlane {
            axis: 1,
            value: 0.0,
        }),
        960,
        docs_dir.join("pip_3_bayonet_lock.png"),
    )
    .expect("render bayonet cutaway");

    // 4. Print-in-Place Ratchet & Compliant Pawl
    let ratchet_out = BuildOutput::eval(vec![], || {
        let r = pip_ratchet(&RatchetSpec::standard());
        let plate = Plate::new()
            .place(r.wheel, Placement::Exact(RigidTransform::IDENTITY))
            .place(r.housing, Placement::Exact(RigidTransform::IDENTITY));
        let asm = Assembly::new()
            .add_solid(r.wheel, RigidTransform::IDENTITY)
            .add_solid(r.housing, RigidTransform::IDENTITY);
        check!(
            r.housing,
            [
                watertight(),
                no_floating_shells(),
                min_wall_thickness(1.0.mm()),
                min_clearance(r.wheel, 0.30.mm()),
                swept_revolute_clearance(
                    r.wheel,
                    [0.0, 0.0, 0.0],
                    [0.0, 0.0, 1.0],
                    0.0,
                    360.0,
                    24,
                    0.25.mm(),
                ),
            ]
        );
        BuildOutput::new(asm, plate)
    });
    verify_and_export("pip_4_ratchet", &ratchet_out, &printer, &out_dir);
    render_single(
        &ratchet_out,
        None,
        ViewKind::Iso,
        None,
        960,
        docs_dir.join("pip_4_ratchet.png"),
    )
    .expect("render ratchet");

    println!(
        "\nDone in {:.2}s — renders saved to {}",
        t0.elapsed().as_secs_f64(),
        docs_dir.display()
    );
}
