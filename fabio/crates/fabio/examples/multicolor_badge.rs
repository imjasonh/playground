//! Multi-Color Filament Showcase: AMS Flush Inlay Coaster + Single-Extruder `M600` Nameplate.
//!
//! Demonstrates:
//! 1. **AMS / MMU Flush Multi-Color Coaster** (`3` filaments: Forest Green `#2E5A44`,
//!    Metallic Gold `#D4AF37`, Warm Cream `#F4ECD8`) carved cleanly with `flush_inlay`,
//!    exported as a single multi-extruder `.3mf` (`Metadata/Slic3r_PE_model.config` +
//!    `Metadata/project_settings.config`) AND an aligned per-filament `.stl` bundle
//!    (`export_stl_by_filament`).
//! 2. **Single-Extruder `M600` Layered Nameplate** (Navy `#1E3A5F` base -> `M600` swap
//!    at `Z = 2.00 mm` to Warm Gold `#E5B83B` raised border & typography).
//! 3. **True-Color `fabio-render` Previews** shading each volume & `M600` band with its
//!    actual filament RGB color.
//!
//! Run:
//!   cargo run --release --package fabio --example multicolor_badge

use fabio::export::{ValidationLevel, export_3mf, export_stl_by_filament, validate_3mf_archive};
use fabio::prelude::*;
use fabio::render::{ViewKind, render_single};
use std::path::PathBuf;

fn load_font() -> Font {
    Font::from_file("/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf")
        .or_else(|_| Font::from_file("/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"))
        .or_else(|_| Font::system_default())
        .expect("system TrueType font")
}

fn build_ams_coaster(printer: &Printer, font: &Font) -> BuildOutput {
    let green = Filament::from_hex(1, "Forest Green", "#2E5A44");
    let gold = Filament::from_hex(2, "Metallic Gold", "#D4AF37");
    let cream = Filament::from_hex(3, "Warm Cream", "#F4ECD8");

    with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            // 90 mm octagonal-beveled circular coaster, 4.4 mm thick
            let outer = cylinder_segments(45.mm().rad(), 4.4.mm(), 64)
                .align(Align::Bottom, Bed::z0())
                .named("coaster_body");

            // Flush cream outer trim ring (0.80 mm = 4 layers deep on top face)
            let ring_sec = section_difference(
                &circle_section(41.mm().rad(), 64),
                &[circle_section(37.mm().rad(), 64)],
            );
            let cream_ring_raw = extrude(&ring_sec, 0.80.mm())
                .align(Align::Bottom, 3.60.mm())
                .named("cream_trim_ring");

            // Flush metallic gold inner ring + "FABIO" monogram (0.80 mm = 4 layers deep)
            let inner_ring_sec = section_difference(
                &circle_section(34.mm().rad(), 64),
                &[circle_section(31.5.mm().rad(), 64)],
            );
            let gold_ring = extrude(&inner_ring_sec, 0.80.mm()).align(Align::Bottom, 3.60.mm());
            let gold_text = text_solid(
                font,
                "FABIO",
                0.80.mm(),
                &TextOptions {
                    size: 14.mm(),
                    h_align: TextAlign::Center,
                    v_align: TextVAlign::Middle,
                    ..TextOptions::default()
                },
            )
            .expect("FABIO text")
            .align(Align::Bottom, 3.60.mm());
            let gold_raw = gold_ring.union(gold_text).named("gold_inlay");

            // Carve both flush inlays cleanly out of the Forest Green base
            let (body_after_cream, cream_inlay) = flush_inlay(outer, cream_ring_raw);
            let (green_base, gold_inlay) = flush_inlay(body_after_cream, gold_raw);

            check!(
                green_base,
                [watertight(), no_floating_shells(), multicolor_valid()]
            );

            let plate = Plate::new()
                .place_with_filament(
                    green_base,
                    Placement::Exact(RigidTransform::IDENTITY),
                    green.clone(),
                )
                .place_with_filament(
                    gold_inlay,
                    Placement::Exact(RigidTransform::IDENTITY),
                    gold.clone(),
                )
                .place_with_filament(
                    cream_inlay,
                    Placement::Exact(RigidTransform::IDENTITY),
                    cream.clone(),
                );
            BuildOutput::from_plate(plate)
        })
    })
}

fn build_m600_nameplate(printer: &Printer, font: &Font) -> BuildOutput {
    let navy = Filament::from_hex(1, "Navy PLA", "#1E3A5F");
    let gold = Filament::from_hex(2, "Warm Gold", "#E5B83B");

    with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let base_sec = rounded_rect_section(96.mm(), 34.mm(), 5.mm(), 12);
            let base = extrude(&base_sec, 2.0.mm())
                .align(Align::Bottom, Bed::z0())
                .named("nameplate_base");

            let border_sec = section_difference(
                &rounded_rect_section(92.mm(), 30.mm(), 4.mm(), 12),
                &[rounded_rect_section(86.mm(), 24.mm(), 3.mm(), 12)],
            );
            let border = extrude(&border_sec, 1.2.mm()).align(Align::Bottom, 2.0.mm());
            let letters = text_solid(
                font,
                "FABIO CAD",
                1.2.mm(),
                &TextOptions {
                    size: 11.mm(),
                    h_align: TextAlign::Center,
                    v_align: TextVAlign::Middle,
                    ..TextOptions::default()
                },
            )
            .expect("nameplate text")
            .align(Align::Bottom, 2.0.mm());

            let body = Solid::union_all(&[base, border, letters]).named("m600_nameplate");
            check!(body, [single_shell(), watertight(), multicolor_valid()]);

            let plate = Plate::new()
                .place_with_filament(body, OnBed, navy.clone())
                .with_color_change(ColorChange::at_z(2.0.mm(), gold.clone()));
            BuildOutput::from_plate(plate)
        })
    })
}

fn main() {
    let printer = fdm::default_04mm();
    let font = load_font();

    let coaster = build_ams_coaster(&printer, &font);
    let coaster_rep = verify_build(&coaster, &printer);
    assert!(
        coaster_rep.passed,
        "AMS coaster failed: {:#?}",
        coaster_rep.outcomes
    );

    let nameplate = build_m600_nameplate(&printer, &font);
    let nameplate_rep = verify_build(&nameplate, &printer);
    assert!(
        nameplate_rep.passed,
        "M600 nameplate failed: {:#?}",
        nameplate_rep.outcomes
    );

    let out_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/multicolor_badge");
    std::fs::create_dir_all(&out_dir).expect("create target/multicolor_badge");

    let coaster_3mf = out_dir.join("ams_coaster.3mf");
    with_printer(printer.clone(), || {
        export_3mf(&coaster.plate, &coaster_3mf, ValidationLevel::Paranoid).expect("coaster 3mf");
    });
    let c_audit = validate_3mf_archive(&coaster_3mf).expect("coaster audit");
    let stls = export_stl_by_filament(&coaster.plate, &out_dir, "ams_coaster").expect("stl bundle");
    println!(
        "AMS Coaster: 3MF extruders={:?}, {} aligned STL files exported",
        c_audit.extruder_slots,
        stls.len()
    );

    let nameplate_3mf = out_dir.join("m600_nameplate.3mf");
    with_printer(printer.clone(), || {
        export_3mf(&nameplate.plate, &nameplate_3mf, ValidationLevel::Paranoid)
            .expect("nameplate 3mf");
    });
    let n_audit = validate_3mf_archive(&nameplate_3mf).expect("nameplate audit");
    println!(
        "M600 Nameplate: 3MF color_change_layers={:?} mm",
        n_audit.color_change_layers_mm
    );

    let docs_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/examples");
    std::fs::create_dir_all(&docs_dir).expect("create docs/examples");

    render_single(
        &coaster,
        None,
        ViewKind::Iso,
        None,
        1024,
        docs_dir.join("multicolor_ams_coaster.png"),
    )
    .expect("render ams coaster");
    render_single(
        &nameplate,
        None,
        ViewKind::Iso,
        None,
        1024,
        docs_dir.join("multicolor_m600_nameplate.png"),
    )
    .expect("render m600 nameplate");
}
