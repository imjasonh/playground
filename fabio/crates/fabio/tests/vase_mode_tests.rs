//! Integration, negative-case, DST, and live `prusa-slicer --spiral-vase` tests
//! for Spiral Vase Mode (`fabio-core::vase`, `vase_mode_compatible`, and 3MF export).

use fabio::export::{ValidationLevel, export_3mf, run_vase_slicer_check, validate_3mf_archive};
use fabio::prelude::*;
use fabio::rand;

#[test]
fn vase_mode_validator_rejects_holes_split_islands_and_flat_ledges() {
    let printer = fdm::default_04mm();
    let cfg = VaseModeConfig::standard_04mm();

    // 1. Hollow cylinder (2 contours per layer: outer wall + inner hole) -> MUST FAIL.
    let hollow = BuildOutput::eval(vec![], || {
        let tube = cylinder_segments(25.mm().rad(), 60.mm(), 36)
            .align(Align::Bottom, Bed::z0())
            .subtract(hole_segments(18.mm().rad(), 56.mm(), 36).align(Align::Bottom, 4.mm()))
            .named("hollow_tube");
        check!(tube, [watertight(), vase_mode_compatible(cfg)]);
        BuildOutput::from_plate(
            Plate::new()
                .place(tube, Placement::Exact(RigidTransform::IDENTITY))
                .with_vase_mode(cfg),
        )
    });
    let r_hollow = verify_build(&hollow, &printer);
    assert!(
        !r_hollow.passed,
        "hollow tube should fail vase_mode_compatible"
    );
    assert!(
        r_hollow
            .outcomes
            .iter()
            .any(|o| o.check_name == "vase_mode_compatible"
                && o.is_fail()
                && o.message.contains("2 contour loop")),
        "expected 2-loop failure, got: {:?}",
        r_hollow.outcomes
    );

    // 2. Twin towers on a shared base (splits into 2 islands at Z > 10mm) -> MUST FAIL.
    let split = BuildOutput::eval(vec![], || {
        let base = cuboid(60.mm(), 30.mm(), 10.mm()).align(Align::Bottom, Bed::z0());
        let t1 = cylinder_segments(10.mm().rad(), 50.mm(), 24)
            .align(Align::Bottom, 9.mm())
            .translate((-16).mm(), 0.mm(), 0.mm());
        let t2 = cylinder_segments(10.mm().rad(), 50.mm(), 24)
            .align(Align::Bottom, 9.mm())
            .translate(16.mm(), 0.mm(), 0.mm());
        let body = base.union(t1).union(t2).named("twin_towers");
        check!(body, [watertight(), vase_mode_compatible(cfg)]);
        BuildOutput::from_plate(
            Plate::new()
                .place(body, Placement::Exact(RigidTransform::IDENTITY))
                .with_vase_mode(cfg),
        )
    });
    let r_split = verify_build(&split, &printer);
    assert!(
        !r_split.passed,
        "split twin-tower part should fail vase_mode_compatible"
    );

    // 3. Stepped wedding-cake cylinder (flat horizontal shoulder ledge) -> MUST FAIL.
    let stepped = BuildOutput::eval(vec![], || {
        let bot = cylinder_segments(30.mm().rad(), 30.mm(), 36).align(Align::Bottom, Bed::z0());
        let top = cylinder_segments(16.mm().rad(), 30.mm(), 36).align(Align::Bottom, 29.mm());
        let body = bot.union(top).named("stepped_cake");
        check!(body, [watertight(), vase_mode_compatible(cfg)]);
        BuildOutput::from_plate(
            Plate::new()
                .place(body, Placement::Exact(RigidTransform::IDENTITY))
                .with_vase_mode(cfg),
        )
    });
    let r_stepped = verify_build(&stepped, &printer);
    assert!(
        !r_stepped.passed,
        "flat horizontal shoulder ledge should fail vase_mode_compatible"
    );
    assert!(
        r_stepped
            .outcomes
            .iter()
            .any(|o| o.check_name == "vase_mode_compatible"
                && o.is_fail()
                && o.message.contains("shoulder/ledge")),
        "expected horizontal shoulder/ledge failure, got: {:?}",
        r_stepped.outcomes
    );

    // 4. Two parts on a vase-mode plate -> MUST FAIL automatic vase_mode_plate_valid.
    let two_parts = BuildOutput::eval(vec![], || {
        let a = cylinder_segments(15.mm().rad(), 40.mm(), 24).align(Align::Bottom, Bed::z0());
        let b = cylinder_segments(15.mm().rad(), 40.mm(), 24).align(Align::Bottom, Bed::z0());
        BuildOutput::from_plate(
            Plate::new()
                .place(a, Placement::Exact(RigidTransform::IDENTITY))
                .place(b, Placement::RightOf { gap: 10.mm() })
                .with_vase_mode(cfg),
        )
    });
    let r_two = verify_build(&two_parts, &printer);
    assert!(
        !r_two.passed,
        "two-part plate must fail automatic vase_mode_plate_valid"
    );
}

#[test]
fn parametric_vases_pass_dst_3mf_and_live_spiral_slicer() {
    let printer = fdm::default_04mm();
    let cfg = VaseModeConfig::standard_04mm();

    let dst = verify_procedural_with_extra(
        || {
            let flutes = rand::choose("flutes", &[10u32, 14]);
            let twist_deg = rand::choose("twist_deg", &[0, 75]);
            let spec = FlutedVaseSpec {
                height: 90.mm(),
                base_radius: 25.mm().rad(),
                belly_radius: 34.mm().rad(),
                rim_radius: 24.mm().rad(),
                flutes,
                flute_depth: 1.8.mm(),
                twist: twist_deg.deg(),
            };
            let vase = fluted_vase(&spec);
            check!(
                vase,
                [
                    watertight(),
                    single_shell(),
                    no_floating_shells(),
                    tip_stability(8.mm()),
                    vase_mode_compatible(cfg),
                    fits_bed()
                ]
            );
            let plate = Plate::new()
                .place(vase, Placement::Exact(RigidTransform::IDENTITY))
                .with_vase_mode(cfg)
                .with_cooling(CoolingProfile::pla());
            BuildOutput::from_plate(plate)
        },
        &printer,
        16,
        false,
        check_3mf_roundtrip,
    );
    assert!(
        dst.passed,
        "fluted vase DST failed: {:?}",
        dst.first_failure
    );
    assert_eq!(dst.states_verified, 4);

    // Export & verify with live `prusa-slicer --spiral-vase` G-code helical Z check.
    let out = BuildOutput::eval(vec![], || {
        let bin = ribbed_vase_box(&RibbedVaseBoxSpec::desktop_bin());
        check!(
            bin,
            [
                watertight(),
                single_shell(),
                no_floating_shells(),
                vase_mode_compatible(cfg),
                fits_bed()
            ]
        );
        BuildOutput::from_plate(
            Plate::new()
                .place(bin, Placement::Exact(RigidTransform::IDENTITY))
                .with_vase_mode(cfg)
                .with_cooling(CoolingProfile::pla()),
        )
    });
    assert!(verify_build(&out, &printer).passed);

    let tmp = std::env::temp_dir().join("fabio_test_ribbed_vase_bin.3mf");
    export_3mf(&out.plate, &tmp, ValidationLevel::Paranoid).expect("export vase 3mf");
    let audit = validate_3mf_archive(&tmp).expect("audit vase 3mf");
    assert!(audit.project_settings_keys >= 8);
    if let Some(sc) = run_vase_slicer_check(&tmp, &cfg) {
        assert!(
            sc.ok,
            "prusa-slicer --spiral-vase failed: spiral_z_moves={}, warnings={:?}\n{}",
            sc.spiral_z_moves, sc.warnings, sc.stderr_tail
        );
        assert!(
            sc.spiral_z_moves > 100,
            "expected hundreds of continuous spiral Z moves, got {}",
            sc.spiral_z_moves
        );
    }
    let _ = std::fs::remove_file(&tmp);
}
