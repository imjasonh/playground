//! Spiral Vase Mode showcase: builds, validates, exports (`.3mf` with spiral
//! metadata), slices in headless `prusa-slicer --spiral-vase`, and renders 3
//! distinct parametric vase-mode objects:
//!
//! 1. **Twisted Fluted Architectural Vase** (`fluted_vase` / `loft_radial`)
//! 2. **Morphing Lofted Vessel** (`loft_sections`: rounded square base -> twisted
//!    octagon waist -> circular rim)
//! 3. **Folded-Rib Vase-Mode Organizer Bin** (`ribbed_vase_box`: single-contour
//!    stiffening pleats)

use std::path::PathBuf;

use fabio::export::{ValidationLevel, export_3mf, run_vase_slicer_check, validate_3mf_archive};
use fabio::prelude::*;
use fabio::render::{ViewKind, render_single};

fn build_fluted_vase() -> BuildOutput {
    BuildOutput::eval(vec![], || {
        let cfg = VaseModeConfig::standard_04mm();
        let vase = fluted_vase(&FlutedVaseSpec::desktop());
        check!(
            vase,
            [
                watertight(),
                single_shell(),
                no_floating_shells(),
                tip_stability(10.mm()),
                vase_mode_compatible(cfg),
                fits_bed()
            ]
        );
        let plate = Plate::new()
            .place(vase, Placement::Exact(RigidTransform::IDENTITY))
            .with_vase_mode(cfg)
            .with_cooling(CoolingProfile::pla());
        BuildOutput::from_plate(plate)
    })
}

fn build_morphing_vessel() -> BuildOutput {
    BuildOutput::eval(vec![], || {
        let cfg = VaseModeConfig::standard_04mm();
        let sections = vec![
            (0.mm(), rounded_rect_ring(54.mm(), 54.mm(), 10.mm(), 96)),
            (25.mm(), rounded_rect_ring(64.mm(), 64.mm(), 16.mm(), 96)),
            (
                55.mm(),
                regular_polygon_ring(36.mm().rad(), 8, 12, 22.5.deg()),
            ),
            (
                85.mm(),
                regular_polygon_ring(31.mm().rad(), 8, 12, 45.deg()),
            ),
            (
                110.mm(),
                regular_polygon_ring(34.mm().rad(), 48, 2, 0.deg()),
            ),
        ];
        let vessel = loft_sections(&sections)
            .expect("valid morphing vessel sections")
            .named("morphing_vessel");
        check!(
            vessel,
            [
                watertight(),
                single_shell(),
                no_floating_shells(),
                tip_stability(10.mm()),
                vase_mode_compatible(cfg),
                fits_bed()
            ]
        );
        let plate = Plate::new()
            .place(vessel, Placement::Exact(RigidTransform::IDENTITY))
            .with_vase_mode(cfg)
            .with_cooling(CoolingProfile::pla());
        BuildOutput::from_plate(plate)
    })
}

fn build_ribbed_organizer_bin() -> BuildOutput {
    BuildOutput::eval(vec![], || {
        let cfg = VaseModeConfig::standard_04mm();
        let bin = ribbed_vase_box(&RibbedVaseBoxSpec::desktop_bin());
        check!(
            bin,
            [
                watertight(),
                single_shell(),
                no_floating_shells(),
                tip_stability(12.mm()),
                vase_mode_compatible(cfg),
                fits_bed()
            ]
        );
        let plate = Plate::new()
            .place(bin, Placement::Exact(RigidTransform::IDENTITY))
            .with_vase_mode(cfg)
            .with_cooling(CoolingProfile::pla());
        BuildOutput::from_plate(plate)
    })
}

fn run_case(
    name: &str,
    out: &BuildOutput,
    printer: &Printer,
    out_dir: &std::path::Path,
    img_dir: &std::path::Path,
) {
    let report = verify_build(out, printer);
    assert!(
        report.passed,
        "{name} failed verify_build:\n{}",
        report.format_human(&out.provenance)
    );

    let vm = out.plate.vase_mode.expect("vase_mode set on plate");
    let path = out_dir.join(format!("{name}.3mf"));
    export_3mf(&out.plate, &path, ValidationLevel::Paranoid)
        .unwrap_or_else(|e| panic!("{name} export_3mf failed: {e}"));
    let audit = validate_3mf_archive(&path)
        .unwrap_or_else(|e| panic!("{name} validate_3mf_archive failed: {e}"));
    assert!(
        audit.project_settings_keys >= 8,
        "{name} expected vase + cooling keys in project_settings.config, got {}",
        audit.project_settings_keys
    );

    let slicer_tag = match run_vase_slicer_check(&path, &vm) {
        Some(sc) => {
            assert!(
                sc.ok,
                "{name} failed {} --spiral-vase: spiral_z_moves={}, warnings={:?}\n{}",
                sc.slicer, sc.spiral_z_moves, sc.warnings, sc.stderr_tail
            );
            format!(
                "{}:OK (spiral_z_moves={}, max_z={:.1}mm)",
                sc.slicer, sc.spiral_z_moves, sc.max_z_mm
            )
        }
        None => "slicer:SKIPPED".to_string(),
    };

    let png_path = img_dir.join(format!("vase_{name}.png"));
    render_single(out, None, ViewKind::Iso, None, 1024, &png_path).expect("render PNG");

    println!(
        "[OK] {name:<24} {:>7} B | tris={:<6} | {slicer_tag}",
        audit.bytes, audit.total_triangles
    );
}

fn main() {
    let printer = fdm::default_04mm();
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let out_dir = repo_root.join("target/vase_mode");
    let img_dir = repo_root.join("docs/examples");
    std::fs::create_dir_all(&out_dir).expect("create target/vase_mode");
    std::fs::create_dir_all(&img_dir).expect("create docs/examples");

    run_case(
        "fluted_vase",
        &build_fluted_vase(),
        &printer,
        &out_dir,
        &img_dir,
    );
    run_case(
        "morphing_vessel",
        &build_morphing_vessel(),
        &printer,
        &out_dir,
        &img_dir,
    );
    run_case(
        "ribbed_organizer_bin",
        &build_ribbed_organizer_bin(),
        &printer,
        &out_dir,
        &img_dir,
    );
}
