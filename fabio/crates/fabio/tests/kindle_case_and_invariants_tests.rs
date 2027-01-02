//! Regression tests guarding all P0–P2 Kindle case invariants and reusable cross-model
//! checks (magnetic pair attraction/polarity in 3D poses, captive filament-pin hinge
//! retention, and 3MF reinforcement modifiers).

use fabio::export::{ValidationLevel, export_3mf_to_bytes, validate_3mf_bytes};
use fabio::prelude::*;

/// Builds the exact assembled-book `RigidTransform` chain used by `kindle_case` for a
/// cover leaf pivoted at `hinge_x` by `hinge_rot_deg` around world Z.
fn cover_pose_transforms(barrel_r: f64, hinge_x: f64, hinge_rot_deg: f64) -> Vec<RigidTransform> {
    vec![
        RigidTransform::translation(0.mm(), 0.mm(), (-barrel_r).mm()),
        RigidTransform::rotation(90.deg(), 0.deg(), 0.deg()),
        RigidTransform::rotation(0.deg(), 0.deg(), 90.deg()),
        RigidTransform::rotation(0.deg(), 0.deg(), hinge_rot_deg.deg()),
        RigidTransform::translation(hinge_x.mm(), 0.mm(), 0.mm()),
    ]
}

#[test]
fn kindle_case_360_foldback_magnets_attract_and_old_southup_bug_repels() {
    let barrel_r = 2.95;
    let board_t = 3.2;
    let cradle_t = 10.0;
    let inner_book_t = cradle_t + 1.8;
    let hinge_x_front = inner_book_t / 2.0 + barrel_r;
    let hinge_x_back = -(inner_book_t / 2.0 + (board_t - barrel_r));

    // At 360° folded back-to-back: front rotates -180°, back rotates +180°.
    let front_tf = cover_pose_transforms(barrel_r, hinge_x_front, -180.0);
    let back_tf = cover_pose_transforms(barrel_r, hinge_x_back, 180.0);

    let front_mag = EmbeddedInsert::disc_magnet(
        "front_autowake_magnet",
        6.0.mm().dia(),
        1.5.mm(),
        [120.0, 65.0],
        0.48.mm(),
        Polarity::NorthUp,
    );
    let fixed_back_mag = EmbeddedInsert::disc_magnet(
        "back_catch_magnet",
        6.0.mm().dia(),
        1.5.mm(),
        [120.0, 65.0],
        0.48.mm(),
        Polarity::NorthUp,
    );
    let buggy_back_mag = EmbeddedInsert::disc_magnet(
        "buggy_back_catch_magnet",
        6.0.mm().dia(),
        1.5.mm(),
        [120.0, 65.0],
        0.48.mm(),
        Polarity::SouthUp,
    );

    let fixed_rep = evaluate_magnetic_pair(&front_mag, &front_tf, &fixed_back_mag, &back_tf)
        .expect("disc magnet pair");
    assert!(
        fixed_rep.attracts && fixed_rep.dipole_dot > 0.99,
        "fixed 360° fold-back magnets must attract (NorthUp/NorthUp), got {fixed_rep:?}"
    );

    let buggy_rep = evaluate_magnetic_pair(&front_mag, &front_tf, &buggy_back_mag, &back_tf)
        .expect("disc magnet pair");
    assert!(
        !buggy_rep.attracts && buggy_rep.dipole_dot < -0.99,
        "old SouthUp back magnet must be caught as repelling at 360°, got {buggy_rep:?}"
    );
}

#[test]
fn kindle_case_closed_0deg_fore_edge_closure_magnets_attract_within_snap_range() {
    let barrel_r = 2.95;
    let board_t = 3.2;
    let cradle_t = 10.0;
    let inner_book_t = cradle_t + 1.8;
    let hinge_x_front = inner_book_t / 2.0 + barrel_r;
    let hinge_x_back = -(inner_book_t / 2.0 + (board_t - barrel_r));

    // At 0° closed pose: both covers sit at 0° hinge rotation.
    let front_tf = cover_pose_transforms(barrel_r, hinge_x_front, 0.0);
    let back_tf = cover_pose_transforms(barrel_r, hinge_x_back, 0.0);

    let front_closure = EmbeddedInsert::disc_magnet(
        "front_closure_magnet",
        4.0.mm().dia(),
        1.5.mm(),
        [136.0, 56.0],
        0.48.mm(),
        Polarity::NorthUp,
    );
    // Seated 0.64 mm beneath the cradle top (board_t + cradle_t = 13.20 mm).
    let fore_closure = EmbeddedInsert::disc_magnet(
        "fore_closure_magnet",
        4.0.mm().dia(),
        1.5.mm(),
        [136.0, 56.0],
        10.72.mm(),
        Polarity::NorthUp,
    );

    let rep = evaluate_magnetic_pair(&front_closure, &front_tf, &fore_closure, &back_tf)
        .expect("closure magnet pair");
    assert!(
        rep.attracts && rep.dipole_dot > 0.99,
        "0° closed fore-edge magnets must attract, got {rep:?}"
    );
    assert!(
        rep.face_gap_mm <= 3.5,
        "0° closed fore-edge magnets must sit within <= 3.5 mm snap range (was >11 mm), got {:.2} mm",
        rep.face_gap_mm
    );
}

#[test]
fn filament_pin_hinges_across_sizes_enforce_captive_pin_retention() {
    for (len_mm, segs) in [(40.0, 3), (80.0, 5), (120.0, 7), (178.0, 11)] {
        let spec = FilamentPinHingeSpec::standard_175(len_mm.mm(), segs);
        assert!(
            spec.bottom_end_cap.as_mm_f64() >= 1.2,
            "hinge ({len_mm}mm/{segs}seg) must have >= 1.2 mm blind bottom cap"
        );
        assert!(
            spec.top_pinch_length.as_mm_f64() >= 3.0,
            "hinge ({len_mm}mm/{segs}seg) must have >= 3.0 mm top pinch zone"
        );
        let pinch_clr = spec.pinch_clearance_mm();
        assert!(
            (0.02..=0.10).contains(&pinch_clr),
            "hinge ({len_mm}mm/{segs}seg) top friction-pinch radial clearance must be in 0.02..=0.10 mm, got {pinch_clr:.3} mm"
        );
        let crown_wall = spec.barrel_radius().as_mm_f64() - spec.teardrop_apex_mm();
        assert!(
            crown_wall >= spec.min_crown_wall.as_mm_f64(),
            "hinge ({len_mm}mm/{segs}seg) teardrop crown wall {crown_wall:.3} mm < min_crown_wall"
        );
    }
}

#[test]
fn solid_reinforcement_modifier_volumes_export_as_3mf_parameter_modifiers() {
    let printer = fdm::default_04mm();
    let out = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let body = cuboid(40.mm(), 20.mm(), 6.mm())
                .align(Align::Bottom, Bed::z0())
                .named("hinge_panel");
            let mod_vol = cuboid(10.mm(), 20.mm(), 6.mm())
                .translate((-15.0).mm(), 0.mm(), 3.mm())
                .named("hinge_reinforcement");
            let plate = Plate::new()
                .place(body, Placement::Exact(RigidTransform::IDENTITY))
                .add_modifier_for_last(mod_vol, ModifierSettings::solid_reinforcement());
            BuildOutput::from_plate(plate)
        })
    });

    let bytes = with_printer(printer, || {
        export_3mf_to_bytes(&out.plate, ValidationLevel::Paranoid).expect("3mf export")
    });
    let audit = validate_3mf_bytes(&bytes).expect("3mf audit");
    assert_eq!(audit.normal_parts, 1);
    assert_eq!(audit.modifier_parts, 1);
    assert!(
        audit.model_settings_keys >= 2,
        "solid_reinforcement should emit fill_density + perimeters overrides"
    );
}
