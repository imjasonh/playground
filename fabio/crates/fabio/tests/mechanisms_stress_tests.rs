//! Integration & DST stress tests for `fabio-core::mechanisms`:
//! - Print-in-place herringbone planetary gearset (tooth-law validation + DST + PrusaSlicer)
//! - Print-in-place captive-cone knuckle hinge (clearances + DST + PrusaSlicer)
//! - 45°-flank helical screw-top jar & lid (thread pitch DST + PrusaSlicer)
//! - Tapered snap-fit hook + `YAPP_Box` multi-part enclosure (`Assembly` keepout + `Plate`)

use fabio::export::{ValidationLevel, export_3mf, run_slicer_check, validate_3mf_archive};
use fabio::prelude::*;
use fabio::rand;

#[test]
fn planetary_gearset_enforces_assembly_law_and_passes_dst_and_slicer() {
    // Invalid planetary ratio: (12 + 30) = 42 is NOT divisible by 4 planets.
    let err = planetary_gearset(12, 9, 4, 1.8.mm(), 8.mm(), 20.deg(), 0.30.mm(), 4.mm());
    assert!(err.is_err(), "expected planetary assembly law rejection");

    let printer = fdm::default_04mm();
    // DST across valid planetary combinations + helix angles with full Paranoid 3MF round-trip.
    let dst = verify_procedural_with_extra(
        || {
            let helix = rand::choose("helix_deg", &[0, 20]);
            let backlash_um = rand::choose("backlash_um", &[300, 400]);
            let gs = planetary_gearset(
                12,
                9,
                3,
                1.8.mm(),
                8.mm(),
                helix.deg(),
                Length::from_um(backlash_um),
                4.mm(),
            )
            .expect("valid planetary gearset");
            let mut plate = Plate::new()
                .place(gs.ring, Placement::Exact(RigidTransform::IDENTITY))
                .place(gs.sun, Placement::Exact(RigidTransform::IDENTITY));
            for p in &gs.planets {
                plate = plate.place(*p, Placement::Exact(RigidTransform::IDENTITY));
            }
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
            BuildOutput::from_plate(plate)
        },
        &printer,
        16,
        false,
        check_3mf_roundtrip,
    );
    assert!(
        dst.passed,
        "planetary gearset DST failed: {:?}",
        dst.first_failure
    );
    assert_eq!(dst.states_verified, 4);

    // Live PrusaSlicer check on the herringbone planetary gearset
    let out = BuildOutput::eval(vec![1, 0], || {
        let gs = planetary_gearset(12, 9, 3, 1.8.mm(), 8.mm(), 20.deg(), 0.35.mm(), 4.mm())
            .expect("valid planetary");
        let mut plate = Plate::new()
            .place(gs.ring, Placement::Exact(RigidTransform::IDENTITY))
            .place(gs.sun, Placement::Exact(RigidTransform::IDENTITY));
        for p in &gs.planets {
            plate = plate.place(*p, Placement::Exact(RigidTransform::IDENTITY));
        }
        BuildOutput::from_plate(plate)
    });
    let tmp = std::env::temp_dir().join("fabio_stress_planetary.3mf");
    export_3mf(&out.plate, &tmp, ValidationLevel::Paranoid).expect("export planetary 3mf");
    let audit = validate_3mf_archive(&tmp).expect("audit planetary 3mf");
    assert_eq!(audit.validation_errors, 0);
    if let Some(sc) = run_slicer_check(&tmp, None) {
        assert!(sc.ok, "prusa-slicer failed on planetary gearbox: {sc:?}");
    }
    let _ = std::fs::remove_file(&tmp);
}

#[test]
fn pip_hinge_and_helical_threads_pass_dst_and_slicer() {
    let printer = fdm::default_04mm();
    let dst = verify_procedural_with_extra(
        || {
            let knuckles = rand::choose("knuckles", &[3u32, 5]);
            let pitch_tenth_mm = rand::choose("pitch_tenth_mm", &[25i64, 35]);

            let (leaf_a, leaf_b) = pip_knuckle_hinge(&PipHingeSpec {
                knuckles,
                ..PipHingeSpec::standard(14.mm(), 36.mm(), 6.mm())
            });
            let thread = ThreadSpec::fdm_coarse(
                28.mm().dia(),
                Length::from_mm_f64(pitch_tenth_mm as f64 / 10.0),
                9.mm(),
            );
            let bolt = external_thread(&thread, 32);
            let nut = cylinder_segments(17.5.mm().rad(), 9.mm(), 36)
                .align(Align::Bottom, Bed::z0())
                .subtract(internal_thread_void(&thread, 32).align(Align::Bottom, (-0.1).mm()))
                .named("threaded_nut");

            let plate = Plate::new()
                .place(leaf_a, Placement::Exact(RigidTransform::IDENTITY))
                .place(leaf_b, Placement::Exact(RigidTransform::IDENTITY))
                .place(bolt, Placement::RightOf { gap: 8.mm() })
                .place(nut, Placement::RightOf { gap: 8.mm() });

            check!(
                bolt,
                [
                    watertight(),
                    expected_shells(4),
                    no_floating_shells(),
                    min_plate_clearance(0.15.mm()),
                    fits_bed()
                ]
            );
            BuildOutput::from_plate(plate)
        },
        &printer,
        16,
        false,
        check_3mf_roundtrip,
    );
    assert!(
        dst.passed,
        "hinge + helical thread DST failed: {:?}",
        dst.first_failure
    );
    assert_eq!(dst.states_verified, 4);

    // Live PrusaSlicer check
    let out = BuildOutput::eval(vec![1, 1], || {
        let (a, b) = pip_knuckle_hinge(&PipHingeSpec::standard(14.mm(), 36.mm(), 6.mm()));
        let thread = ThreadSpec::fdm_coarse(28.mm().dia(), 3.2.mm(), 9.mm());
        let bolt = external_thread(&thread, 32);
        let nut = cylinder_segments(17.5.mm().rad(), 9.mm(), 36)
            .align(Align::Bottom, Bed::z0())
            .subtract(internal_thread_void(&thread, 32).align(Align::Bottom, (-0.1).mm()));
        BuildOutput::from_plate(
            Plate::new()
                .place(a, Placement::Exact(RigidTransform::IDENTITY))
                .place(b, Placement::Exact(RigidTransform::IDENTITY))
                .place(bolt, Placement::RightOf { gap: 8.mm() })
                .place(nut, Placement::RightOf { gap: 8.mm() }),
        )
    });
    let tmp = std::env::temp_dir().join("fabio_stress_hinge_thread.3mf");
    export_3mf(&out.plate, &tmp, ValidationLevel::Paranoid).expect("export hinge+thread 3mf");
    validate_3mf_archive(&tmp).expect("audit hinge+thread 3mf");
    if let Some(sc) = run_slicer_check(&tmp, None) {
        assert!(sc.ok, "prusa-slicer failed on hinge+thread: {sc:?}");
    }
    let _ = std::fs::remove_file(&tmp);
}
