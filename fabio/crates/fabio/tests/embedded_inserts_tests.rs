use fabio::export::{ValidationLevel, export_3mf, export_3mf_to_bytes, validate_3mf_bytes};
use fabio::prelude::*;
use std::process::Command;

#[test]
fn valid_sealed_magnet_passes_verification_3mf_audit_and_slicer_pause() {
    let printer = fdm::default_04mm(); // 0.20 mm layers
    let out = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let block = cuboid(24.mm(), 24.mm(), 6.mm())
                .align(Align::Bottom, Bed::z0())
                .named("magnet_block");
            // 6x2 mm N52 disc magnet, 0.60 mm (3 layers) floor, pause at 0.60 + 2.0 + 0.40 = 3.00 mm,
            // leaving 3.00 mm (15 layers) of solid roof.
            let mag = EmbeddedInsert::disc_magnet(
                "latch_magnet",
                6.0.mm().dia(),
                2.0.mm(),
                [0.0, 0.0],
                0.60.mm(),
                Polarity::NorthUp,
            )
            .with_reach(InsertReachFace::Bottom, 0.80.mm())
            .with_min_flux(40.0, 0.5.mm());

            let body = block
                .subtract(mag.cavity_void(&printer))
                .named("sealed_latch");
            check!(
                body,
                [
                    single_shell(),
                    watertight(),
                    no_sealed_voids(0.5.mm3()),
                    embedded_inserts_valid(),
                ]
            );
            let plate = Plate::new().place(body, OnBed).with_insert(mag);
            BuildOutput::from_plate(plate)
        })
    });

    let rep = verify_build(&out, &printer);
    assert!(
        rep.passed,
        "valid sealed magnet should pass all checks, got: {:#?}",
        rep.outcomes
    );

    // 3MF round-trip audit must verify Metadata/custom_gcode_per_print_z.xml.
    let bytes = with_printer(printer.clone(), || {
        export_3mf_to_bytes(&out.plate, ValidationLevel::Paranoid).expect("3MF export")
    });
    let audit = validate_3mf_bytes(&bytes).expect("3MF audit");
    assert_eq!(audit.pause_layers_mm.len(), 1);
    assert!(
        (audit.pause_layers_mm[0] - 3.0).abs() < 1e-3,
        "expected pause at Z=3.00 mm, got {:?}",
        audit.pause_layers_mm
    );

    // Live prusa-slicer check (if installed): confirm M601 pause is emitted into G-code.
    if Command::new("prusa-slicer")
        .arg("--help")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        let tmp_dir = std::env::temp_dir().join("fabio_embedded_inserts_slicer_test");
        let _ = std::fs::create_dir_all(&tmp_dir);
        let mf_path = tmp_dir.join("sealed_magnet.3mf");
        let gcode_path = tmp_dir.join("sealed_magnet.gcode");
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
                "--pause-print-gcode",
                "M601",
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
        let has_executable_m601 = gcode.lines().any(|line| {
            let cmd = line.split(';').next().unwrap_or("").trim();
            cmd == "M601" || cmd.starts_with("M601 ")
        });
        assert!(
            has_executable_m601,
            "expected executable (non-comment) M601 pause command in sliced G-code for embedded magnet"
        );
        let _ = std::fs::remove_dir_all(&tmp_dir);
    }
}

#[test]
fn buried_magnet_fails_skin_and_flux_reachability() {
    let printer = fdm::default_04mm();
    let out = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let block = cuboid(24.mm(), 24.mm(), 10.mm()).align(Align::Bottom, Bed::z0());
            // Buried 4.0 mm deep from Bottom, while max_skin = 0.80 mm and min_flux = 50 mT.
            let mag = EmbeddedInsert::disc_magnet(
                "too_deep",
                6.0.mm().dia(),
                1.5.mm(),
                [0.0, 0.0],
                4.0.mm(),
                Polarity::NorthUp,
            )
            .with_reach(InsertReachFace::Bottom, 0.80.mm())
            .with_min_flux(50.0, 0.5.mm());

            let body = block.subtract(mag.cavity_void(&printer));
            check!(body, [embedded_inserts_valid()]);
            BuildOutput::from_plate(Plate::new().place(body, OnBed).with_insert(mag))
        })
    });

    let rep = verify_build(&out, &printer);
    assert!(!rep.passed, "buried magnet must fail reachability");
    let outcome = rep
        .outcomes
        .iter()
        .find(|o| o.check_name == "embedded_inserts_valid")
        .expect("embedded_inserts_valid outcome");
    assert!(outcome.is_fail());
    assert!(
        outcome.message.contains("max_skin") && outcome.message.contains("axial flux"),
        "expected both max_skin and axial flux failure messages, got: {}",
        outcome.message
    );
}

#[test]
fn overhang_blocking_drop_in_path_fails_verification() {
    let printer = fdm::default_04mm();
    let out = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            // Part with a 6x2 mm magnet at floor_z = 0.60, pause_z = 3.00.
            // Add an internal narrowing shelf at Z = 2.40..2.80 (BELOW pause_z) that blocks drop-in!
            let block = cuboid(24.mm(), 24.mm(), 6.mm()).align(Align::Bottom, Bed::z0());
            let mag = EmbeddedInsert::disc_magnet(
                "blocked_magnet",
                6.0.mm().dia(),
                2.0.mm(),
                [0.0, 0.0],
                0.60.mm(),
                Polarity::NorthUp,
            );
            let lip = cuboid(4.mm(), 10.mm(), 0.4.mm()).translate(2.5.mm(), 0.mm(), 2.6.mm());
            let body = block.subtract(mag.cavity_void(&printer)).union(lip);
            check!(body, [embedded_inserts_valid()]);
            BuildOutput::from_plate(Plate::new().place(body, OnBed).with_insert(mag))
        })
    });

    let rep = verify_build(&out, &printer);
    assert!(!rep.passed, "overhang lip blocking drop-in must fail");
    let outcome = rep
        .outcomes
        .iter()
        .find(|o| o.check_name == "embedded_inserts_valid")
        .unwrap();
    assert!(outcome.is_fail());
    assert!(
        outcome.message.contains("drop-in path"),
        "expected drop-in obstruction message, got: {}",
        outcome.message
    );
}

#[test]
fn oversized_magnet_exceeding_max_bridge_fails() {
    let printer = fdm::default_04mm(); // max_bridge = 12.0 mm
    let out = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let block = cuboid(40.mm(), 40.mm(), 8.mm()).align(Align::Bottom, Bed::z0());
            let huge_mag = EmbeddedInsert::disc_magnet(
                "giant_magnet",
                20.0.mm().dia(),
                2.0.mm(),
                [0.0, 0.0],
                0.60.mm(),
                Polarity::NorthUp,
            );
            let body = block.subtract(huge_mag.cavity_void(&printer));
            check!(body, [embedded_inserts_valid()]);
            BuildOutput::from_plate(Plate::new().place(body, OnBed).with_insert(huge_mag))
        })
    });

    let rep = verify_build(&out, &printer);
    assert!(!rep.passed);
    let outcome = rep
        .outcomes
        .iter()
        .find(|o| o.check_name == "embedded_inserts_valid")
        .unwrap();
    assert!(
        outcome.message.contains("max_bridge"),
        "expected max_bridge failure, got: {}",
        outcome.message
    );
}

#[test]
fn unregistered_sealed_void_still_fails_alongside_registered_insert() {
    let printer = fdm::default_04mm();
    let out = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let block = cuboid(40.mm(), 24.mm(), 6.mm()).align(Align::Bottom, Bed::z0());
            let mag = EmbeddedInsert::disc_magnet(
                "legit_magnet",
                6.0.mm().dia(),
                2.0.mm(),
                [-10.0, 0.0],
                0.60.mm(),
                Polarity::NorthUp,
            );
            // Accidental unregistered sealed void on the right side.
            let accidental = cuboid_void(5.mm(), 5.mm(), 2.mm()).translate(10.mm(), 0.mm(), 3.mm());
            let body = block
                .subtract(mag.cavity_void(&printer))
                .subtract(accidental);
            check!(body, [no_sealed_voids(0.5.mm3()), embedded_inserts_valid()]);
            BuildOutput::from_plate(Plate::new().place(body, OnBed).with_insert(mag))
        })
    });

    let rep = verify_build(&out, &printer);
    assert!(!rep.passed);
    assert!(
        rep.outcomes
            .iter()
            .any(|o| o.check_name == "no_sealed_voids" && o.is_fail()),
        "unregistered void must still fail no_sealed_voids: {:#?}",
        rep.outcomes
    );
    assert!(
        rep.outcomes
            .iter()
            .any(|o| o.check_name == "embedded_inserts_valid" && !o.is_fail()),
        "registered insert itself should still pass"
    );
}

#[test]
fn coalesced_pauses_merge_same_z_and_sort_distinct_heights() {
    let printer = fdm::default_04mm(); // 0.20 mm layers
    let m1 = EmbeddedInsert::disc_magnet(
        "left_mag",
        6.0.mm().dia(),
        2.0.mm(),
        [-12.0, 0.0],
        0.60.mm(),
        Polarity::NorthUp,
    );
    let m2 = EmbeddedInsert::disc_magnet(
        "right_mag",
        6.0.mm().dia(),
        2.0.mm(),
        [12.0, 0.0],
        0.60.mm(),
        Polarity::SouthUp,
    );
    let nut = EmbeddedInsert::hex_nut("m3_nut", 5.5.mm(), 2.4.mm(), [0.0, 12.0], 1.20.mm());

    let out = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let block = cuboid(44.mm(), 36.mm(), 8.mm()).align(Align::Bottom, Bed::z0());
            let body = block
                .subtract(m1.cavity_void(&printer))
                .subtract(m2.cavity_void(&printer))
                .subtract(nut.cavity_void(&printer));
            check!(body, [no_sealed_voids(0.5.mm3()), embedded_inserts_valid()]);
            BuildOutput::from_plate(Plate::new().place(body, OnBed).with_inserts([
                m1.clone(),
                m2.clone(),
                nut.clone(),
            ]))
        })
    });

    let rep = verify_build(&out, &printer);
    assert!(
        rep.passed,
        "expected multi-insert plate to pass: {:#?}",
        rep.outcomes
    );

    let pauses = out.plate.coalesced_pauses(&printer);
    assert_eq!(
        pauses.len(),
        2,
        "two same-Z magnets should coalesce into 1 pause, plus 1 for nut"
    );
    assert!((pauses[0].print_z_mm - 3.0).abs() < 1e-3);
    assert_eq!(pauses[0].insert_count, 2);
    assert!(pauses[0].message.contains("left_mag") && pauses[0].message.contains("right_mag"));
    assert!((pauses[1].print_z_mm - 4.0).abs() < 1e-3);
    assert_eq!(pauses[1].insert_count, 1);

    let bytes = with_printer(printer.clone(), || {
        export_3mf_to_bytes(&out.plate, ValidationLevel::Paranoid).expect("3MF export")
    });
    let audit = validate_3mf_bytes(&bytes).expect("3MF audit");
    assert_eq!(audit.pause_layers_mm.len(), 2);
    assert!((audit.pause_layers_mm[0] - 3.0).abs() < 1e-3);
    assert!((audit.pause_layers_mm[1] - 4.0).abs() < 1e-3);
}

#[test]
fn valid_nfc_tag_coalesces_with_magnet_and_passes_verification() {
    let printer = Printer {
        layer_h: 0.16.mm(),
        ..fdm::default_04mm()
    };
    let out = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let cover = cuboid(80.mm(), 80.mm(), 3.2.mm()).align(Align::Bottom, Bed::z0());
            // 6x1.5 mm magnet at floor_z=0.48 -> pause_z = 2.40 mm (layer 15)
            let mag = EmbeddedInsert::disc_magnet(
                "autowake_mag",
                6.0.mm().dia(),
                1.5.mm(),
                [28.0, 0.0],
                0.48.mm(),
                Polarity::NorthUp,
            )
            .with_reach(InsertReachFace::Bottom, 0.64.mm());
            // 25x0.30 mm NTAG215 inlay at floor_z=1.92 -> pause_z = 2.40 mm (layer 15, SAME PAUSE!)
            let nfc = EmbeddedInsert::nfc_tag(
                "cover_nfc",
                25.0.mm().dia(),
                0.30.mm(),
                [-10.0, 0.0],
                1.92.mm(),
            );
            let body = cover
                .subtract(mag.cavity_void(&printer))
                .subtract(nfc.cavity_void(&printer));
            check!(
                body,
                [
                    single_shell(),
                    watertight(),
                    no_sealed_voids(0.5.mm3()),
                    embedded_inserts_valid(),
                ]
            );
            BuildOutput::from_plate(Plate::new().place(body, OnBed).with_inserts([mag, nfc]))
        })
    });

    let rep = verify_build(&out, &printer);
    assert!(
        rep.passed,
        "valid 25mm NFC tag + magnet should pass: {:#?}",
        rep.outcomes
    );
    let pauses = out.plate.coalesced_pauses(&printer);
    assert_eq!(
        pauses.len(),
        1,
        "magnet and NFC tag should coalesce into 1 pause at Z=2.40 mm"
    );
    assert!((pauses[0].print_z_mm - 2.40).abs() < 1e-3);
    assert_eq!(pauses[0].insert_count, 2);
}

#[test]
fn nfc_tag_overlapping_magnet_fails_rf_detuning_check() {
    let printer = Printer {
        layer_h: 0.16.mm(),
        ..fdm::default_04mm()
    };
    let out = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let cover = cuboid(60.mm(), 60.mm(), 3.2.mm()).align(Align::Bottom, Bed::z0());
            let mag = EmbeddedInsert::disc_magnet(
                "too_close_mag",
                6.0.mm().dia(),
                1.5.mm(),
                [14.0, 0.0],
                0.48.mm(),
                Polarity::NorthUp,
            );
            let nfc = EmbeddedInsert::nfc_tag(
                "detuned_nfc",
                25.0.mm().dia(),
                0.30.mm(),
                [0.0, 0.0],
                1.92.mm(),
            );
            let body = cover
                .subtract(mag.cavity_void(&printer))
                .subtract(nfc.cavity_void(&printer));
            check!(body, [embedded_inserts_valid()]);
            BuildOutput::from_plate(Plate::new().place(body, OnBed).with_inserts([mag, nfc]))
        })
    });

    let rep = verify_build(&out, &printer);
    assert!(
        !rep.passed,
        "NFC tag < 5mm from magnet must fail RF detuning"
    );
    let outcome = rep
        .outcomes
        .iter()
        .find(|o| o.check_name == "embedded_inserts_valid")
        .unwrap();
    assert!(
        outcome.message.contains("detuning"),
        "expected RF detuning message, got: {}",
        outcome.message
    );
}
