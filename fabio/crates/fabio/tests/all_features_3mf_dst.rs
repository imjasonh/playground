//! End-to-end integration tests for all-features 3MF generation, deep archive
//! round-trip validation, slicer-metadata/cooling validators, and DST catching
//! early failures across procedural choice trees.

use fabio::export::{ValidationLevel, export_3mf, run_slicer_check, validate_3mf_archive};
use fabio::polyhedra::{FaceDown, PolyhedronKind, polyhedron};
use fabio::prelude::*;
use fabio::rand;

#[test]
fn all_features_3mf_export_and_roundtrip_audit() {
    let printer = fdm::default_04mm();
    let out = BuildOutput::eval(vec![], || {
        // Polyhedron + typed units + native supports + interface slowdown + PLA cooling
        let poly = polyhedron(
            PolyhedronKind::Dodecahedron,
            10.mm().edge_length(),
            FaceDown::Sides(5),
        )
        .solid()
        .align(Align::Bottom, Bed::z0())
        .named("dodeca_body");
        let sup = generate_supports(poly, &printer, &SupportConfig::pla_04mm());
        check!(poly, [watertight(), single_shell(), fits_bed()]);

        let plate = Plate::new().place(poly, Placement::Exact(RigidTransform::IDENTITY));
        let plate = sup.apply_to_plate(plate, RigidTransform::IDENTITY, true);
        BuildOutput::from_plate(plate)
    });

    let vrep = verify_build(&out, &printer);
    assert!(
        vrep.passed,
        "verify_build failed:\n{}",
        vrep.format_human(&out.provenance)
    );

    let tmp = std::env::temp_dir().join("fabio_int_all_features.3mf");
    let erep = export_3mf(&out.plate, &tmp, ValidationLevel::Paranoid)
        .expect("Paranoid 3MF export should succeed");
    assert_eq!(erep.validation_errors, 0);

    let audit = validate_3mf_archive(&tmp).expect("archive round-trip audit should pass");
    assert_eq!(audit.validation_errors, 0);
    assert!(audit.mesh_objects >= 1);
    assert!(audit.normal_parts >= 2);
    assert!(audit.modifier_parts >= 1);
    assert!(audit.project_settings_keys >= 8);

    let reimported = import_3mf_file(&tmp, &MeshImportOptions::default())
        .expect("re-importing exported 3MF should succeed");
    assert!(reimported.original_triangles > 0);

    if let Some(sc) = run_slicer_check(&tmp, None) {
        assert!(
            sc.ok,
            "headless {} failed to slice exported 3MF:\nstdout:\n{}\nstderr:\n{}",
            sc.slicer, sc.stdout_tail, sc.stderr_tail
        );
    }
    let _ = std::fs::remove_file(&tmp);
}

#[test]
fn dst_verifies_every_procedural_branch_with_paranoid_3mf_roundtrip() {
    let printer = fdm::default_04mm();
    let report = verify_procedural_with_extra(
        || {
            let w = rand::choose("w_mm", &[28, 36]);
            let has_overhang = rand::bool("has_overhang");
            let use_cooling = rand::bool("use_cooling");

            let base = cuboid(w.mm(), 20.mm(), 12.mm()).align(Align::Bottom, Bed::z0());
            let body = if has_overhang {
                let arm = cuboid(18.mm(), 12.mm(), 3.mm())
                    .align(Align::Bottom, 9.mm())
                    .translate(((w / 2) + 8).mm(), 0.mm(), 0.mm());
                base.union(arm)
            } else {
                base
            }
            .named("dst_part");

            let sup = generate_supports(body, &printer, &SupportConfig::petg_04mm());
            check!(body, [watertight(), single_shell(), fits_bed()]);

            let plate = Plate::new().place(body, Placement::Exact(RigidTransform::IDENTITY));
            let plate = sup.apply_to_plate(plate, RigidTransform::IDENTITY, use_cooling);
            BuildOutput::from_plate(plate)
        },
        &printer,
        32,
        false,
        check_3mf_roundtrip,
    );

    assert!(
        report.passed,
        "DST with Paranoid 3MF roundtrip failed: {:?}",
        report.first_failure
    );
    assert_eq!(report.mode, DstMode::Exhaustive);
    assert_eq!(report.states_verified, 8);
}

#[test]
fn dst_catches_floating_modifier_invalid_speed_and_invalid_cooling_early() {
    let printer = fdm::default_04mm();

    // 1. Floating modifier volume (misses the part on one procedural branch)
    let floating_dst = verify_procedural_with_extra(
        || {
            let bad_offset = rand::bool("bad_offset");
            let part = cuboid(20.mm(), 20.mm(), 10.mm()).named("block");
            let mod_x = if bad_offset { 80.mm() } else { 0.mm() };
            let m = cuboid(6.mm(), 6.mm(), 6.mm())
                .translate(mod_x, 0.mm(), 2.mm())
                .named("boss_mod");
            let plate = Plate::new()
                .place(part, OnBed)
                .add_modifier_for_last(m, ModifierSettings::solid_reinforcement());
            BuildOutput::from_plate(plate)
        },
        &printer,
        16,
        false,
        check_3mf_roundtrip,
    );
    assert!(!floating_dst.passed);
    let fail = floating_dst.first_failure.expect("expected DST failure");
    assert!(
        fail.report
            .outcomes
            .iter()
            .any(|o| o.check_name == "modifier_volumes_valid" && o.is_fail()),
        "expected modifier_volumes_valid failure, got {:?}",
        fail.report.outcomes
    );

    // 2. Inverted overhang speeds / zero wall_loops
    let bad_settings_out = BuildOutput::eval(vec![], || {
        let part = cuboid(20.mm(), 20.mm(), 10.mm()).named("block");
        let bad = ModifierSettings {
            wall_loops: Some(0),
            overhang_1_4_speed_mms: Some(15),
            overhang_4_4_speed_mms: Some(40),
            ..ModifierSettings::default()
        };
        BuildOutput::from_plate(Plate::new().place_with_settings(part, OnBed, bad))
    });
    let rep = verify_build(&bad_settings_out, &printer);
    assert!(!rep.passed);
    assert!(
        rep.outcomes
            .iter()
            .any(|o| o.check_name == "slicer_modifier_settings_valid" && o.is_fail())
    );

    // 3. Invalid cooling profile (fan_min > fan_max, close_fan > full_fan, min_speed = 0)
    let bad_cooling_dst = verify_procedural(
        || {
            let bad_fan = rand::bool("bad_fan");
            let part = cuboid(20.mm(), 20.mm(), 10.mm()).named("block");
            let cooling = if bad_fan {
                CoolingProfile {
                    fan_min_speed_pct: Some(90),
                    fan_max_speed_pct: Some(40),
                    slow_down_min_speed_mms: Some(0),
                    close_fan_the_first_x_layers: Some(5),
                    full_fan_speed_layer: Some(2),
                    ..CoolingProfile::pla()
                }
            } else {
                CoolingProfile::pla()
            };
            BuildOutput::from_plate(Plate::new().place(part, OnBed).with_cooling(cooling))
        },
        &printer,
        16,
        false,
    );
    assert!(!bad_cooling_dst.passed);
    let fail = bad_cooling_dst.first_failure.expect("expected DST failure");
    assert!(
        fail.report
            .outcomes
            .iter()
            .any(|o| o.check_name == "cooling_profile_valid" && o.is_fail()),
        "expected cooling_profile_valid failure, got {:?}",
        fail.report.outcomes
    );
}

#[test]
fn cross_slicer_validates_native_supports_reduce_needed_supports() {
    let printer = fdm::default_04mm();
    let build_part = || {
        let post = cuboid(12.mm(), 14.mm(), 20.mm()).align(Align::Bottom, Bed::z0());
        let arm = cuboid(24.mm(), 14.mm(), 4.mm())
            .align(Align::Bottom, 16.mm())
            .translate(12.mm(), 0.mm(), 0.mm());
        let drop = cylinder_tapered(2.mm().rad(), 5.mm().rad(), 6.mm(), 16)
            .align(Align::Bottom, 10.mm())
            .translate(18.mm(), 0.mm(), 0.mm());
        Solid::union_all(&[post, arm, drop]).named("cantilever_island")
    };

    let bare = BuildOutput::eval(vec![], || {
        let part = build_part();
        BuildOutput::from_plate(
            Plate::new().place(part, Placement::Exact(RigidTransform::IDENTITY)),
        )
    });

    let cfg = SupportConfig {
        style: SupportStyle::MinimalPillars,
        ..SupportConfig::pla_04mm()
    };
    let supports_only = BuildOutput::eval(vec![], || {
        let part = build_part();
        let sup = generate_supports(part, &printer, &cfg);
        let s = sup.supports.expect("expected generated supports");
        BuildOutput::from_plate(Plate::new().place_with_settings(
            s,
            Placement::Exact(RigidTransform::IDENTITY),
            sup.support_settings,
        ))
    });

    // Zero-gap contact-closed check: identical support geometry with top_z_gap=0 so
    // PrusaSlicer's layer-adjacency detector sees physical contact rather than the
    // intentional 1-layer breakaway air gap.
    let closed_cfg = SupportConfig {
        top_z_gap: 0.mm(),
        ..cfg
    };
    let contact_closed = BuildOutput::eval(vec![], || {
        let part = build_part();
        let sup = generate_supports(part, &printer, &closed_cfg);
        let plate = Plate::new().place(part, Placement::Exact(RigidTransform::IDENTITY));
        let plate = sup.apply_to_plate(plate, RigidTransform::IDENTITY, true);
        BuildOutput::from_plate(plate)
    });

    if let Some(audit) = fabio::export::audit_supports_with_slicer(
        &bare.plate,
        &supports_only.plate,
        &contact_closed.plate,
        printer.layer_h.as_mm_f64(),
    )
    .expect("audit_supports_with_slicer should succeed")
    {
        println!(
            "Cross-slicer support audit ({}):\n  bare stability warnings:         {:?} (auto-sup moves: {})\n  support-mesh-only warnings:      {:?} (auto-sup moves: {})\n  contact-closed plate warnings:   {:?} (auto-sup moves: {})",
            audit.slicer,
            audit.bare_stability_warnings,
            audit.bare_auto_support_moves,
            audit.support_mesh_stability_warnings,
            audit.support_mesh_auto_support_moves,
            audit.supported_stability_warnings,
            audit.supported_auto_support_moves,
        );
        assert!(
            !audit.bare_stability_warnings.is_empty(),
            "bare cantilever+island should trigger slicer stability alerts"
        );
        assert!(
            audit.support_mesh_self_printable,
            "Fabio's native support mesh itself must be self-printable with zero PrusaSlicer stability alerts, got: {:?}",
            audit.support_mesh_stability_warnings
        );
        assert_eq!(
            audit.support_mesh_auto_support_moves, 0,
            "Fabio's native support mesh itself should require 0 auto-supports in PrusaSlicer"
        );
        assert!(
            !audit
                .supported_stability_warnings
                .iter()
                .any(|w| w == "Long bridging extrusions"
                    || w == "Floating object part"
                    || w == "Collapsing overhang"),
            "contact-closed native supports should eliminate Long bridging extrusions / Floating object part / Collapsing overhang, got: {:?}",
            audit.supported_stability_warnings
        );
    }
}
