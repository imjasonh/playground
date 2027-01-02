use fabio::export::{
    ValidationLevel, export_3mf, export_3mf_to_bytes, export_stl_by_filament, validate_3mf_bytes,
};
use fabio::prelude::*;
use fabio::render::{ViewKind, render_single};
use std::process::Command;

#[test]
fn ams_flush_inlay_exports_multicolor_3mf_and_per_filament_stls() {
    let printer = fdm::default_04mm();
    let green = Filament::from_hex(1, "Forest Green", "#2E5A44");
    let gold = Filament::from_hex(2, "Metallic Gold", "#D4AF37");

    let out = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let base = cylinder(25.mm().rad(), 4.mm())
                .align(Align::Bottom, Bed::z0())
                .named("coaster_base");
            // 0.80 mm (4 layers) flush gold emblem inlaid into the top face
            let emblem = cylinder(12.mm().rad(), 0.80.mm())
                .align(Align::Bottom, 3.20.mm())
                .named("gold_emblem");
            let (carved_base, flush_emblem) = flush_inlay(base, emblem);

            check!(carved_base, [watertight(), multicolor_valid()]);
            let plate = Plate::new()
                .place_with_filament(
                    carved_base,
                    Placement::Exact(RigidTransform::IDENTITY),
                    green.clone(),
                )
                .place_with_filament(
                    flush_emblem,
                    Placement::Exact(RigidTransform::IDENTITY),
                    gold.clone(),
                );
            BuildOutput::from_plate(plate)
        })
    });

    let rep = verify_build(&out, &printer);
    assert!(
        rep.passed,
        "flush multi-color AMS plate should pass: {:#?}",
        rep.outcomes
    );

    // 3MF round-trip audit must verify extruder slots [1, 2] and project_settings palette.
    let bytes = with_printer(printer.clone(), || {
        export_3mf_to_bytes(&out.plate, ValidationLevel::Paranoid).expect("3MF export")
    });
    let audit = validate_3mf_bytes(&bytes).expect("3MF audit");
    assert_eq!(audit.extruder_slots, vec![1, 2]);
    assert!(audit.project_settings_keys >= 2);
    assert_eq!(audit.normal_parts, 2);

    // Per-filament STL export produces 2 aligned STLs sharing the exact same origin.
    let tmp_dir = std::env::temp_dir().join("fabio_multicolor_stl_bundle_test");
    let _ = std::fs::remove_dir_all(&tmp_dir);
    let stl_reports =
        export_stl_by_filament(&out.plate, &tmp_dir, "coaster").expect("export_stl_by_filament");
    assert_eq!(stl_reports.len(), 2);
    assert!(
        stl_reports[0]
            .1
            .path
            .file_name()
            .unwrap()
            .to_str()
            .unwrap()
            .ends_with("coaster_slot1_forest_green.stl")
    );
    assert!(
        stl_reports[1]
            .1
            .path
            .file_name()
            .unwrap()
            .to_str()
            .unwrap()
            .ends_with("coaster_slot2_metallic_gold.stl")
    );
    assert!(stl_reports[0].1.bytes > 84 && stl_reports[1].1.bytes > 84);

    // True-color render smoke test.
    let png = tmp_dir.join("coaster_truecolor.png");
    render_single(&out, None, ViewKind::Iso, None, 256, &png).expect("render true-color");
    assert!(std::fs::metadata(&png).unwrap().len() > 500);
    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[test]
fn single_extruder_m600_color_change_exports_and_slices_m600() {
    let printer = fdm::default_04mm(); // 0.20 mm layers
    let navy = Filament::from_hex(1, "Navy PLA", "#1E3A5F");
    let gold = Filament::from_hex(2, "Warm Gold", "#E5B83B");

    let out = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let base = cuboid(40.mm(), 20.mm(), 2.0.mm()).align(Align::Bottom, Bed::z0());
            let raised = cuboid(30.mm(), 10.mm(), 1.2.mm()).align(Align::Bottom, 2.0.mm());
            let badge = base.union(raised).named("layered_badge");
            check!(badge, [single_shell(), watertight(), multicolor_valid()]);
            let plate = Plate::new()
                .place_with_filament(badge, OnBed, navy.clone())
                .with_color_change(ColorChange::at_z(2.0.mm(), gold.clone()));
            BuildOutput::from_plate(plate)
        })
    });

    let rep = verify_build(&out, &printer);
    assert!(
        rep.passed,
        "M600 color-change plate should pass: {:#?}",
        rep.outcomes
    );

    let bytes = with_printer(printer.clone(), || {
        export_3mf_to_bytes(&out.plate, ValidationLevel::Paranoid).expect("3MF export")
    });
    let audit = validate_3mf_bytes(&bytes).expect("3MF audit");
    assert_eq!(audit.color_change_layers_mm.len(), 1);
    // PrusaSlicer applies custom_gcode_per_print_z before extruding the layer whose top is print_z,
    // so a swap above Z=2.00 mm on a 0.20 mm printer is emitted at print_z=2.20 mm.
    assert!((audit.color_change_layers_mm[0] - 2.2).abs() < 1e-3);

    // Layered M600 plates should also partition into per-filament STLs via export_stl_by_filament.
    let tmp_stl = std::env::temp_dir().join("fabio_multicolor_m600_stl_split_test");
    let _ = std::fs::remove_dir_all(&tmp_stl);
    let layered_stls = with_printer(printer.clone(), || {
        export_stl_by_filament(&out.plate, &tmp_stl, "badge").expect("layered stl export")
    });
    assert_eq!(
        layered_stls.len(),
        2,
        "expected 2 Z-partitioned STLs for layered M600 plate"
    );
    let _ = std::fs::remove_dir_all(&tmp_stl);

    if Command::new("prusa-slicer")
        .arg("--help")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        let tmp_dir = std::env::temp_dir().join("fabio_multicolor_m600_slicer_test");
        let _ = std::fs::create_dir_all(&tmp_dir);
        let mf_path = tmp_dir.join("badge.3mf");
        let gcode_path = tmp_dir.join("badge.gcode");
        with_printer(printer.clone(), || {
            export_3mf(&out.plate, &mf_path, ValidationLevel::Standard).expect("export 3mf");
        });
        let status = Command::new("prusa-slicer")
            .args([
                "--export-gcode",
                "--layer-height",
                "0.2",
                "--first-layer-height",
                "0.2",
                "--color-change-gcode",
                "M600",
                "--output",
                gcode_path.to_str().unwrap(),
                mf_path.to_str().unwrap(),
            ])
            .output()
            .expect("invoke prusa-slicer");
        assert!(
            status.status.success(),
            "prusa-slicer failed: {}",
            String::from_utf8_lossy(&status.stderr)
        );
        let gcode = std::fs::read_to_string(&gcode_path).expect("read gcode");
        let has_executable_m600 = gcode.lines().any(|line| {
            let cmd = line.split(';').next().unwrap_or("").trim();
            cmd == "M600" || cmd.starts_with("M600 ")
        });
        assert!(
            has_executable_m600,
            "expected executable (non-comment) M600 color-change command in sliced G-code"
        );
        let _ = std::fs::remove_dir_all(&tmp_dir);
    }
}

#[test]
fn overlapping_distinct_filaments_fail_multicolor_valid() {
    let printer = fdm::default_04mm();
    let red = Filament::from_hex(1, "Red", "#CC2222");
    let white = Filament::from_hex(2, "White", "#F5F5F5");

    let out = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let a = cuboid(20.mm(), 20.mm(), 4.mm())
                .align(Align::Bottom, Bed::z0())
                .named("base");
            // Un-subtracted overlapping inlay!
            let b = cuboid(10.mm(), 10.mm(), 2.mm())
                .align(Align::Bottom, 2.mm())
                .named("overlapping_inlay");
            check!(a, [multicolor_valid()]);
            BuildOutput::from_plate(
                Plate::new()
                    .place_with_filament(a, Placement::Exact(RigidTransform::IDENTITY), red.clone())
                    .place_with_filament(
                        b,
                        Placement::Exact(RigidTransform::IDENTITY),
                        white.clone(),
                    ),
            )
        })
    });

    let rep = verify_build(&out, &printer);
    assert!(!rep.passed, "overlapping multi-color volumes must fail");
    let outcome = rep
        .outcomes
        .iter()
        .find(|o| o.check_name == "multicolor_valid")
        .unwrap();
    assert!(
        outcome.message.contains("overlaps"),
        "expected overlap failure, got: {}",
        outcome.message
    );
}

#[test]
fn thin_single_layer_inlay_and_conflicting_slot_colors_fail() {
    let printer = fdm::default_04mm(); // 0.20 mm layers -> min inlay 0.40 mm
    let blue = Filament::from_hex(1, "Blue", "#2244AA");
    let conflict = Filament::from_hex(1, "GreenSameSlot", "#22AA44");

    let out = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let a = cuboid(20.mm(), 20.mm(), 4.mm())
                .align(Align::Bottom, Bed::z0())
                .named("main");
            let thin = cuboid(6.mm(), 6.mm(), 0.15.mm())
                .translate(20.mm(), 0.mm(), 0.mm())
                .align(Align::Bottom, Bed::z0())
                .named("too_thin");
            check!(a, [multicolor_valid()]);
            BuildOutput::from_plate(
                Plate::new()
                    .place_with_filament(
                        a,
                        Placement::Exact(RigidTransform::IDENTITY),
                        blue.clone(),
                    )
                    .place_with_filament(
                        thin,
                        Placement::Exact(RigidTransform::IDENTITY),
                        conflict.clone(),
                    ),
            )
        })
    });

    let rep = verify_build(&out, &printer);
    assert!(!rep.passed);
    let outcome = rep
        .outcomes
        .iter()
        .find(|o| o.check_name == "multicolor_valid")
        .unwrap();
    assert!(
        outcome.message.contains("conflicts") && outcome.message.contains("bleed-through"),
        "expected both slot conflict and bleed-through messages, got: {}",
        outcome.message
    );
}

#[test]
fn single_color_multicolor_bearing_emits_no_color_change_or_extruder_switch_in_3mf() {
    let printer = fdm::default_04mm();
    let mono = Filament::from_hex(1, "Matte Black", "#1F2937");

    let build_bearing = |outer_fil: Filament, inner_fil: Filament, roller_fil: Filament| {
        with_printer(printer.clone(), || {
            BuildOutput::eval(vec![], || {
                let b = pip_roller_bearing(&PipBearingSpec::standard());
                let mut plate = Plate::new()
                    .place_with_filament(
                        b.outer_race,
                        Placement::Exact(RigidTransform::IDENTITY),
                        outer_fil.clone(),
                    )
                    .place_with_filament(
                        b.inner_race,
                        Placement::Exact(RigidTransform::IDENTITY),
                        inner_fil.clone(),
                    );
                for &r in &b.rollers {
                    plate = plate.place_with_filament(
                        r,
                        Placement::Exact(RigidTransform::IDENTITY),
                        roller_fil.clone(),
                    );
                }
                check!(b.inner_race, [watertight(), multicolor_valid()]);
                BuildOutput::from_plate(plate)
            })
        })
    };

    // Case A: All 3 parts share the exact same color -> NO color changes, NO multi-extruder metadata.
    let single_out = build_bearing(mono.clone(), mono.clone(), mono.clone());
    assert!(verify_build(&single_out, &printer).passed);
    let single_bytes = with_printer(printer.clone(), || {
        export_3mf_to_bytes(&single_out.plate, ValidationLevel::Paranoid).expect("single 3mf")
    });
    let single_audit = validate_3mf_bytes(&single_bytes).expect("single audit");
    assert!(
        single_audit.extruder_slots.is_empty(),
        "single-color bearing must not emit multi-extruder switch slots, got {:?}",
        single_audit.extruder_slots
    );
    assert!(
        single_audit.color_change_layers_mm.is_empty(),
        "single-color bearing must not emit M600 color changes, got {:?}",
        single_audit.color_change_layers_mm
    );
    assert_eq!(
        single_audit.project_settings_keys, 0,
        "single-color bearing should not emit redundant multi-color project_settings"
    );

    // Case B: Distinct colors -> emits all 3 AMS extruder slots [1, 2, 3].
    let multi_out = build_bearing(
        Filament::from_hex(1, "Graphite Slate", "#475569"),
        Filament::from_hex(2, "Cobalt Blue", "#2563EB"),
        Filament::from_hex(3, "Signal Orange", "#EA580C"),
    );
    assert!(verify_build(&multi_out, &printer).passed);
    let multi_bytes = with_printer(printer.clone(), || {
        export_3mf_to_bytes(&multi_out.plate, ValidationLevel::Paranoid).expect("multi 3mf")
    });
    let multi_audit = validate_3mf_bytes(&multi_bytes).expect("multi audit");
    assert_eq!(multi_audit.extruder_slots, vec![1, 2, 3]);
}

#[test]
fn single_color_m600_model_elides_noop_color_change_in_3mf_and_gcode() {
    let printer = fdm::default_04mm();
    let navy = Filament::from_hex(1, "Navy PLA", "#1E3A5F");

    // Same color passed for both base and accent -> M600 swap at Z=2.0 mm is a no-op and must be elided!
    let out = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let base = cuboid(40.mm(), 20.mm(), 2.0.mm()).align(Align::Bottom, Bed::z0());
            let raised = cuboid(30.mm(), 10.mm(), 1.2.mm()).align(Align::Bottom, 2.0.mm());
            let badge = base.union(raised).named("mono_badge");
            check!(badge, [single_shell(), watertight(), multicolor_valid()]);
            let plate = Plate::new()
                .place_with_filament(badge, OnBed, navy.clone())
                .with_color_change(ColorChange::at_z(2.0.mm(), navy.clone()));
            BuildOutput::from_plate(plate)
        })
    });

    assert!(verify_build(&out, &printer).passed);
    let bytes = with_printer(printer.clone(), || {
        export_3mf_to_bytes(&out.plate, ValidationLevel::Paranoid).expect("3mf")
    });
    let audit = validate_3mf_bytes(&bytes).expect("audit");
    assert!(
        audit.color_change_layers_mm.is_empty(),
        "no-op same-color M600 swap must be elided from 3MF, got {:?}",
        audit.color_change_layers_mm
    );
    assert!(audit.extruder_slots.is_empty());

    // Confirm raw 3MF ZIP does not even contain Metadata/custom_gcode_per_print_z.xml.
    let needle = b"custom_gcode_per_print_z.xml";
    assert!(
        !bytes.windows(needle.len()).any(|w| w == needle),
        "single-color 3MF must not contain Metadata/custom_gcode_per_print_z.xml"
    );
}

#[test]
fn print_estimate_accounts_for_ams_toolchanges_purge_and_single_color_zero_overhead() {
    let printer = fdm::default_04mm(); // 0.20 mm layers
    let mono = Filament::from_hex(1, "Matte Black", "#1F2937");
    let blue = Filament::from_hex(2, "Cobalt Blue", "#2563EB");
    let orange = Filament::from_hex(3, "Signal Orange", "#EA580C");

    // 1. 3-color roller bearing (all 3 colors on every layer -> heavy AMS toolchange/purge cost)
    let bearing_3color = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let b = pip_roller_bearing(&PipBearingSpec::standard());
            let mut plate = Plate::new()
                .place_with_filament(
                    b.outer_race,
                    Placement::Exact(RigidTransform::IDENTITY),
                    mono.clone(),
                )
                .place_with_filament(
                    b.inner_race,
                    Placement::Exact(RigidTransform::IDENTITY),
                    blue.clone(),
                );
            for &r in &b.rollers {
                plate = plate.place_with_filament(
                    r,
                    Placement::Exact(RigidTransform::IDENTITY),
                    orange.clone(),
                );
            }
            BuildOutput::from_plate(plate)
        })
    });

    let ams_est = estimate_print(&bearing_3color, &printer, &PrintEstimateConfig::bambu_ams());
    let tc_est = estimate_print(
        &bearing_3color,
        &printer,
        &PrintEstimateConfig::toolchanger(),
    );
    assert!(ams_est.layer_count >= 40);
    assert_eq!(ams_est.multicolor_layers, ams_est.layer_count);
    assert!(
        ams_est.ams_toolchanges >= ams_est.layer_count * 2,
        "3 colors on every layer should require ~2 toolchanges/layer, got {}",
        ams_est.ams_toolchanges
    );
    assert!(
        ams_est.purge_grams > 10.0,
        "expected substantial AMS purge waste"
    );
    assert!(ams_est.prime_tower_grams > 0.5);
    assert!(ams_est.toolchange_time_s > ams_est.extrusion_time_s);
    assert_eq!(ams_est.per_filament.len(), 3);
    assert!(
        tc_est.total_time_s < ams_est.total_time_s && tc_est.purge_grams < ams_est.purge_grams,
        "toolchanger should be much faster and waste less purge than single-nozzle AMS"
    );

    // 2. Same bearing instantiated in ONE color -> 0 toolchanges, 0 purge, 0 toolchange time!
    let bearing_mono = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let b = pip_roller_bearing(&PipBearingSpec::standard());
            let mut plate = Plate::new()
                .place_with_filament(
                    b.outer_race,
                    Placement::Exact(RigidTransform::IDENTITY),
                    mono.clone(),
                )
                .place_with_filament(
                    b.inner_race,
                    Placement::Exact(RigidTransform::IDENTITY),
                    mono.clone(),
                );
            for &r in &b.rollers {
                plate = plate.place_with_filament(
                    r,
                    Placement::Exact(RigidTransform::IDENTITY),
                    mono.clone(),
                );
            }
            BuildOutput::from_plate(plate)
        })
    });
    let mono_est = estimate_print(&bearing_mono, &printer, &PrintEstimateConfig::bambu_ams());
    assert_eq!(mono_est.ams_toolchanges, 0);
    assert_eq!(mono_est.multicolor_layers, 0);
    assert_eq!(mono_est.purge_grams, 0.0);
    assert_eq!(mono_est.prime_tower_grams, 0.0);
    assert_eq!(mono_est.toolchange_time_s, 0.0);
}

#[test]
fn copilot_review_edge_cases_are_guarded() {
    let printer = fdm::default_04mm(); // 0.20 mm layers

    // 1. Single-color plate explicitly selecting slot 2 preserves extruder slot 2 and palette.
    let slot2_gold = Filament::from_hex(2, "Gold PLA", "#D4AF37");
    let single_slot2 = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let b = cuboid(16.mm(), 16.mm(), 4.mm()).align(Align::Bottom, Bed::z0());
            BuildOutput::from_plate(Plate::new().place_with_filament(b, OnBed, slot2_gold.clone()))
        })
    });
    let bytes = with_printer(printer.clone(), || {
        export_3mf_to_bytes(&single_slot2.plate, ValidationLevel::Paranoid).expect("3mf")
    });
    let audit = validate_3mf_bytes(&bytes).expect("audit");
    assert_eq!(audit.extruder_slots, vec![2]);
    assert!(audit.project_settings_keys >= 2);

    // 2. Same RGB but different material (PLA -> PETG) is NOT elided as a no-op color change.
    let red_pla = Filament::from_hex(1, "Red PLA", "#CC2222").with_material("PLA");
    let red_petg = Filament::from_hex(2, "Red PETG", "#CC2222").with_material("PETG");
    let mat_swap = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let b = cuboid(16.mm(), 16.mm(), 4.mm()).align(Align::Bottom, Bed::z0());
            BuildOutput::from_plate(
                Plate::new()
                    .place_with_filament(b, OnBed, red_pla.clone())
                    .with_color_change(ColorChange::at_z(2.0.mm(), red_petg.clone())),
            )
        })
    });
    assert_eq!(mat_swap.plate.effective_color_changes(&printer).len(), 1);

    // 3. Untagged default-slot-1 item overlapping a slot-2 item fails multicolor_valid().
    let untagged_overlap = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let a = cuboid(20.mm(), 20.mm(), 4.mm())
                .align(Align::Bottom, Bed::z0())
                .named("untagged_base");
            let b = cuboid(10.mm(), 10.mm(), 2.mm())
                .align(Align::Bottom, 2.mm())
                .named("slot2_overlap");
            check!(a, [multicolor_valid()]);
            BuildOutput::from_plate(
                Plate::new()
                    .place(a, Placement::Exact(RigidTransform::IDENTITY))
                    .place_with_filament(
                        b,
                        Placement::Exact(RigidTransform::IDENTITY),
                        slot2_gold.clone(),
                    ),
            )
        })
    });
    assert!(!verify_build(&untagged_overlap, &printer).passed);

    // 4. Coincident PauseLayer + ColorChange at the same print_z fails multicolor_valid().
    let collision = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let block = cuboid(24.mm(), 24.mm(), 6.mm()).align(Align::Bottom, Bed::z0());
            // Pause is at 0.60 + 2.00 + 0.40 = 3.00 mm.
            let mag = EmbeddedInsert::disc_magnet(
                "mag",
                6.0.mm().dia(),
                2.0.mm(),
                [0.0, 0.0],
                0.60.mm(),
                Polarity::NorthUp,
            );
            let body = block.subtract(mag.cavity_void(&printer));
            check!(body, [multicolor_valid()]);
            // Color change above 2.80 mm has first new-color layer top at 3.00 mm -> collides!
            BuildOutput::from_plate(
                Plate::new()
                    .place_with_filament(body, OnBed, red_pla.clone())
                    .with_insert(mag)
                    .with_color_change(ColorChange::at_z(2.80.mm(), slot2_gold.clone())),
            )
        })
    });
    let col_rep = verify_build(&collision, &printer);
    assert!(
        !col_rep.passed
            && col_rep
                .outcomes
                .iter()
                .any(|o| o.message.contains("collides")),
        "expected pause/color_change collision failure, got: {:#?}",
        col_rep.outcomes
    );

    // 5. ColorChange with conflicting RGB on an existing slot fails multicolor_valid().
    let conflict_cc = Filament::from_hex(1, "BlueOnSlot1", "#2244AA");
    let cc_conflict = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let b = cuboid(16.mm(), 16.mm(), 4.mm()).align(Align::Bottom, Bed::z0());
            check!(b, [multicolor_valid()]);
            BuildOutput::from_plate(
                Plate::new()
                    .place_with_filament(b, OnBed, red_pla.clone())
                    .with_color_change(ColorChange::at_z(2.0.mm(), conflict_cc.clone())),
            )
        })
    });
    assert!(!verify_build(&cc_conflict, &printer).passed);
}
