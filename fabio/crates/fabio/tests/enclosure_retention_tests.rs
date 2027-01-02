//! Regression tests for the reusable `retains_keepout` check (guarding snap-in cases and
//! enclosures against the "phone falls out" failure mode) and iPhone case v2 invariants.

use fabio::export::{ValidationLevel, export_3mf_to_bytes, validate_3mf_bytes};
use fabio::prelude::*;

#[test]
fn straight_wall_case_without_lip_fails_retains_keepout() {
    let printer = fdm::default_04mm();
    let out = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            // Reproduces the original straight-walled case bug: vertical rim rises above
            // the phone KeepOut but never hooks inward over the screen perimeter.
            let outer = rounded_rect_section(76.mm(), 152.mm(), 12.mm(), 12);
            let inner = rounded_rect_section(72.mm(), 148.mm(), 10.mm(), 12);
            let floor = extrude(&outer, 2.0.mm());
            let rim = extrude(&section_with_holes(&outer, &[inner]), 10.0.mm()).translate(
                0.mm(),
                0.mm(),
                1.8.mm(),
            );
            let case = floor.union(rim).named("straight_wall_case");

            let phone_ko = extrude(
                &rounded_rect_section(71.4.mm(), 147.4.mm(), 9.7.mm(), 10),
                8.0.mm(),
            )
            .translate(0.mm(), 0.mm(), 2.05.mm())
            .as_keepout()
            .named("phone_body_keepout");

            let asm = Assembly::new()
                .add_solid(case, RigidTransform::IDENTITY)
                .add_keepout(phone_ko, RigidTransform::IDENTITY);

            check!(
                case,
                [
                    keepout_disjoint(),
                    retains_keepout("phone_body_keepout", 0.45.mm()),
                ]
            );
            BuildOutput::new(asm, Plate::new().place(case, OnBed))
        })
    });

    let rep = verify_build(&out, &printer);
    assert!(
        !rep.passed,
        "straight-walled case with no retaining lip must fail retains_keepout"
    );
    assert!(
        rep.outcomes
            .iter()
            .any(|o| o.check_name == "keepout_disjoint" && !o.is_fail()),
        "keepout_disjoint alone passes on straight walls (the blind spot retains_keepout closes)"
    );
    assert!(
        rep.outcomes
            .iter()
            .any(|o| o.check_name == "retains_keepout" && o.is_fail()),
        "retains_keepout must catch missing inward lip: {:#?}",
        rep.outcomes
    );
}

#[test]
fn inward_45deg_retaining_lip_passes_retains_keepout_and_overhang() {
    let printer = fdm::default_04mm();
    let out = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let outer_sec = rounded_rect_section(76.mm(), 152.mm(), 12.mm(), 16);
            let inner_sec = rounded_rect_section(72.mm(), 148.mm(), 10.mm(), 16);
            let lip_sec = rounded_rect_section(70.4.mm(), 146.4.mm(), 9.2.mm(), 16);

            let outer = extrude(&outer_sec, 11.8.mm());
            let thin = 0.04;
            let phone_cav =
                extrude(&inner_sec, (8.2 + thin).mm()).translate(0.mm(), 0.mm(), 2.0.mm());
            let lip_taper = Solid::hull(&[
                extrude(&inner_sec, thin.mm()).translate(0.mm(), 0.mm(), 10.2.mm()),
                extrude(&lip_sec, thin.mm()).translate(0.mm(), 0.mm(), 11.0.mm()),
            ]);
            let screen_open = extrude(&lip_sec, 2.0.mm()).translate(0.mm(), 0.mm(), 11.0.mm());
            let cavity = Solid::union_all(&[phone_cav, lip_taper, screen_open]).as_void();
            let case = outer.subtract(cavity).named("retained_case");

            let phone_ko = extrude(
                &rounded_rect_section(71.5.mm(), 147.5.mm(), 9.8.mm(), 12),
                8.0.mm(),
            )
            .translate(0.mm(), 0.mm(), 2.05.mm())
            .as_keepout()
            .named("phone_body_keepout");

            let asm = Assembly::new()
                .add_solid(case, RigidTransform::IDENTITY)
                .add_keepout(phone_ko, RigidTransform::IDENTITY);

            check!(
                case,
                [
                    watertight(),
                    single_shell(),
                    max_overhang(45.deg()),
                    keepout_disjoint(),
                    retains_keepout("phone_body_keepout", 0.45.mm()),
                ]
            );
            BuildOutput::new(asm, Plate::new().place(case, OnBed))
        })
    });

    let rep = verify_build(&out, &printer);
    assert!(
        rep.passed,
        "45-deg inward retaining lip case must pass all checks: {:#?}",
        rep.outcomes
    );
}

#[test]
fn single_sided_lip_and_missing_keepout_fail_retains_keepout() {
    let printer = fdm::default_04mm();
    // 1. Only a +X overhang tab (no opposing -X or ±Y retention) must fail.
    let one_sided = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let base = cuboid(30.mm(), 30.mm(), 2.mm()).align(Align::Bottom, Bed::z0());
            let right_wall = cuboid(4.mm(), 30.mm(), 10.mm()).translate(13.mm(), 0.mm(), 7.mm());
            let right_lip =
                cuboid(3.mm(), 30.mm(), 1.5.mm()).translate(10.5.mm(), 0.mm(), 11.25.mm());
            let body = Solid::union_all(&[base, right_wall, right_lip]).named("one_sided");
            let dev_ko = cuboid(20.mm(), 20.mm(), 6.mm())
                .translate(0.mm(), 0.mm(), 5.5.mm())
                .as_keepout()
                .named("device_ko");
            let asm = Assembly::new()
                .add_solid(body, RigidTransform::IDENTITY)
                .add_keepout(dev_ko, RigidTransform::IDENTITY);
            check!(body, [retains_keepout("device_ko", 0.4.mm())]);
            BuildOutput::new(asm, Plate::new().place(body, OnBed))
        })
    });
    assert!(!verify_build(&one_sided, &printer).passed);

    // 2. Missing keepout name fails cleanly instead of silently passing.
    let missing = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let body = cuboid(20.mm(), 20.mm(), 4.mm()).align(Align::Bottom, Bed::z0());
            check!(body, [retains_keepout("does_not_exist", 0.4.mm())]);
            BuildOutput::from_plate(Plate::new().place(body, OnBed))
        })
    });
    let m_rep = verify_build(&missing, &printer);
    assert!(
        !m_rep.passed
            && m_rep
                .outcomes
                .iter()
                .any(|o| o.check_name == "retains_keepout" && o.message.contains("not found")),
        "missing keepout must fail cleanly: {:#?}",
        m_rep.outcomes
    );
}

#[test]
fn multicolor_case_and_companion_bezel_with_modifiers_exports_clean_3mf() {
    let printer = fdm::default_04mm();
    let green = Filament::from_hex(1, "Forest Green TPU", "#2E5A44").with_material("TPU");
    let gold = Filament::from_hex(2, "Metallic Gold PETG", "#D4AF37").with_material("PETG");

    let out = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let case = cuboid(30.mm(), 50.mm(), 6.mm())
                .align(Align::Bottom, Bed::z0())
                .named("case_body");
            let bezel = cuboid(14.mm(), 14.mm(), 3.mm())
                .translate(28.mm(), 0.mm(), 0.mm())
                .align(Align::Bottom, Bed::z0())
                .named("camera_bezel");
            let mod_vol = cuboid(16.mm(), 4.mm(), 6.mm())
                .translate(0.mm(), (-23.0).mm(), 3.mm())
                .named("port_reinforcement");
            let plate = Plate::new()
                .place_with_filament(
                    case,
                    Placement::Exact(RigidTransform::IDENTITY),
                    green.clone(),
                )
                .add_modifier_for_last(mod_vol, ModifierSettings::solid_reinforcement())
                .place_with_filament(
                    bezel,
                    Placement::Exact(RigidTransform::IDENTITY),
                    gold.clone(),
                );
            BuildOutput::from_plate(plate)
        })
    });

    let bytes = with_printer(printer, || {
        export_3mf_to_bytes(&out.plate, ValidationLevel::Paranoid).expect("3mf")
    });
    let audit = validate_3mf_bytes(&bytes).expect("audit");
    assert_eq!(audit.extruder_slots, vec![1, 2]);
    assert_eq!(audit.normal_parts, 2);
    assert_eq!(audit.modifier_parts, 1);
}
