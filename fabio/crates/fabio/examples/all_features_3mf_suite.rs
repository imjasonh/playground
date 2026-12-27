//! All-Features 3MF Generator & Validator Suite.
//!
//! Generates 4 real `.3mf` archives exercising every major Fabio subsystem:
//! 1. `01_globetrotter_supported_pla.3mf` — `fabio-polyhedra` (`SnubDodecahedron`)
//!    with `generate_supports(SupportConfig::pla_04mm())` and `apply_to_plate(..., true)`
//!    (per-part support settings, interface slowdown modifier volume, PLA cooling).
//! 2. `02_dfam_bracket_petg.3mf` — strong typed units (`Fit`, `Perimeters`, `LayerCount`),
//!    `AutoOrient::for_load`, DfAM (`teardrop_hole`, `heat_set_insert_hole`,
//!    `sacrificial_counterbore`, `mouse_ears`, `elephants_foot_extrude`),
//!    `ModifierSettings::solid_reinforcement()`, and `CoolingProfile::petg()`.
//! 3. `03_asset_ingestion_badge_pla.3mf` — `fabio-import` SVG extrusion, custom TrueType
//!    font text (`text_solid`), heightmap relief (`import_heightmap_grid`), and STL
//!    remix (`import_stl_bytes`) + `BridgeScaffold` native supports + `CoolingProfile::pla()`.
//! 4. `04_procedural_dst_enclosure_abs.3mf` — `fabio::rand` procedural enclosure +
//!    `LayoutSolver` + `KeepOut` clearance + `MinimalPillars` supports +
//!    `CoolingProfile::abs_enclosed()`, exhaustively verified with
//!    `verify_procedural_with_extra(..., check_3mf_roundtrip)`.
//!
//! Each `.3mf` is validated with:
//! - `verify_build` (geometric + FDM + modifier + cooling invariants)
//! - `export_3mf(..., ValidationLevel::Paranoid)`
//! - `validate_3mf_archive(...)` (ZIP + XML + `model_settings.config` + `project_settings.config` round-trip)
//! - `import_3mf_file(...)` (re-import mesh sanity)

use fabio::export::{ValidationLevel, export_3mf, run_slicer_check, validate_3mf_archive};
use fabio::polyhedra::{FaceDown, PolyhedronKind, polyhedron};
use fabio::prelude::*;
use fabio::rand;
use std::path::PathBuf;

fn build_globetrotter_supported(printer: &Printer) -> BuildOutput {
    BuildOutput::eval(vec![], || {
        let poly = polyhedron(
            PolyhedronKind::SnubDodecahedron,
            1.inches().edge_length(),
            FaceDown::Sides(5),
        );
        let vent = hole(6.mm().dia(), 12.mm()).align(Align::Bottom, (-1).mm());
        let planet = poly
            .hollow(15.0 / 16.0)
            .align(Align::Bottom, Bed::z0())
            .subtract(vent)
            .named("globetrotter_planet");
        let sup = generate_supports(planet, printer, &SupportConfig::pla_04mm());
        check!(
            planet,
            [
                watertight(),
                single_shell(),
                no_sealed_voids(0.5.mm3()),
                fits_bed()
            ]
        );
        let plate = Plate::new().place(planet, Placement::Exact(RigidTransform::IDENTITY));
        let plate = sup.apply_to_plate(plate, RigidTransform::IDENTITY, true);
        BuildOutput::from_plate(plate)
    })
}

fn build_dfam_bracket(printer: &Printer) -> BuildOutput {
    BuildOutput::eval(vec![], || {
        let wall = 8.perimeters().to_length(printer);
        let base_h = 12.layers().to_length(printer);
        let bore_d = 3.mm().dia() + Fit::Slip.diametral_clearance(printer);
        let bore_r = bore_d.to_radius();

        let base_sec = rounded_rect_section(44.mm(), 24.mm(), 4.mm(), 12);
        let base = elephants_foot_extrude(&base_sec, base_h, 0.3.mm())
            .align(Align::Bottom, Bed::z0())
            .named("dfam_base");
        let ear_pts = [[-22.0, -12.0], [22.0, -12.0], [-22.0, 12.0], [22.0, 12.0]];
        let ears = mouse_ears(&ear_pts, 4.mm().rad(), 0.2.mm()).align(Align::Bottom, Bed::z0());

        let upright = cuboid(wall, 24.mm(), 28.mm())
            .align(Align::Bottom, base_h)
            .translate((-18).mm(), 0.mm(), 0.mm());
        let gusset = cuboid(12.mm(), 4.mm(), 12.mm())
            .align(Align::Bottom, base_h)
            .translate((-12).mm(), 0.mm(), 0.mm());

        let m3_insert = heat_set_insert_hole(HeatSetInsert::M3, 1.mm(), 24)
            .align(Align::Top, base_h + 0.1.mm())
            .translate(10.mm(), 0.mm(), 0.mm());
        let cbore = sacrificial_counterbore(bore_d, 6.mm().dia(), 1.2.mm(), base_h + 1.mm(), 24)
            .align(Align::Bottom, (-0.5).mm())
            .translate((-4).mm(), 0.mm(), 0.mm());
        let side_hole = teardrop_hole(bore_r, wall + 4.mm(), 24)
            .rotate(0.deg(), 90.deg(), 0.deg())
            .translate((-18).mm(), 0.mm(), 18.mm());

        let bracket = Solid::union_all(&[base, ears, upright, gusset])
            .subtract_all(&[m3_insert, cbore, side_hole])
            .named("dfam_bracket");

        let boss_mod = cuboid(12.mm(), 12.mm(), base_h + 2.mm())
            .align(Align::Bottom, Bed::z0())
            .translate(10.mm(), 0.mm(), 0.mm())
            .named("insert_boss_reinforcement");

        check!(bracket, [watertight(), single_shell(), fits_bed()]);

        let plate = Plate::new()
            .place(
                bracket,
                Placement::AutoOrient(AutoOrient::for_load([1.0, 0.0, 0.0])),
            )
            .add_modifier_for_last(boss_mod, ModifierSettings::solid_reinforcement())
            .with_cooling(CoolingProfile::petg());
        BuildOutput::from_plate(plate)
    })
}

fn build_asset_ingestion_badge(printer: &Printer) -> BuildOutput {
    BuildOutput::eval(vec![], || {
        // 1. SVG emblem
        let svg = r#"<svg xmlns="http://www.w3.org/2000/svg" width="40" height="40" viewBox="0 0 40 40">
            <rect x="2" y="2" width="36" height="36" rx="6" fill="black"/>
            <circle cx="20" cy="20" r="9" fill="white"/>
        </svg>"#;
        let imported_svg = import_svg_str(
            svg,
            &SvgOptions {
                fit_width: Some(36.mm()),
                ..SvgOptions::default()
            },
        )
        .expect("SVG import should succeed");
        let plate_body = extrude(&imported_svg.section, 4.mm())
            .align(Align::Bottom, Bed::z0())
            .named("svg_badge_body");

        // 2. Heightmap relief medallion
        let mut heights = vec![0.0f64; 9 * 9];
        for r in 0..9 {
            for c in 0..9 {
                let dx = c as f64 - 4.0;
                let dy = r as f64 - 4.0;
                heights[r * 9 + c] = (1.0 - (dx * dx + dy * dy).sqrt() / 6.0).clamp(0.0, 1.0);
            }
        }
        let hm = import_heightmap_grid(
            9,
            9,
            &heights,
            &HeightmapOptions {
                width: 14.mm(),
                base_thickness: 1.0.mm(),
                relief_height: 1.5.mm(),
                invert: false,
                ..HeightmapOptions::default()
            },
        )
        .expect("heightmap import should succeed");
        let relief = hm.solid.align(Align::Bottom, 3.5.mm());

        // 3. Inline ASCII STL bracket tab remixed into the badge
        let ascii_stl = "\
solid tab
  facet normal 0 0 -1
    outer loop
      vertex 0 0 0
      vertex 0 8 0
      vertex 10 8 0
    endloop
  endfacet
  facet normal 0 0 -1
    outer loop
      vertex 0 0 0
      vertex 10 8 0
      vertex 10 0 0
    endloop
  endfacet
  facet normal 0 0 1
    outer loop
      vertex 0 0 3
      vertex 10 0 3
      vertex 10 8 3
    endloop
  endfacet
  facet normal 0 0 1
    outer loop
      vertex 0 0 3
      vertex 10 8 3
      vertex 0 8 3
    endloop
  endfacet
  facet normal 0 -1 0
    outer loop
      vertex 0 0 0
      vertex 10 0 0
      vertex 10 0 3
    endloop
  endfacet
  facet normal 0 -1 0
    outer loop
      vertex 0 0 0
      vertex 10 0 3
      vertex 0 0 3
    endloop
  endfacet
  facet normal 0 1 0
    outer loop
      vertex 0 8 0
      vertex 10 8 3
      vertex 10 8 0
    endloop
  endfacet
  facet normal 0 1 0
    outer loop
      vertex 0 8 0
      vertex 0 8 3
      vertex 10 8 3
    endloop
  endfacet
  facet normal -1 0 0
    outer loop
      vertex 0 0 0
      vertex 0 0 3
      vertex 0 8 3
    endloop
  endfacet
  facet normal -1 0 0
    outer loop
      vertex 0 0 0
      vertex 0 8 3
      vertex 0 8 0
    endloop
  endfacet
  facet normal 1 0 0
    outer loop
      vertex 10 0 0
      vertex 10 8 0
      vertex 10 8 3
    endloop
  endfacet
  facet normal 1 0 0
    outer loop
      vertex 10 0 0
      vertex 10 8 3
      vertex 10 0 3
    endloop
  endfacet
endsolid tab
";
        let stl_tab = import_stl_bytes(ascii_stl.as_bytes(), &MeshImportOptions::default())
            .expect("STL import should succeed")
            .solid
            .align(Align::Bottom, 12.mm())
            .translate(14.mm(), 0.mm(), 0.mm());
        let pillar = cuboid(4.mm(), 8.mm(), 12.mm())
            .align(Align::Bottom, Bed::z0())
            .translate(11.mm(), 0.mm(), 0.mm());

        // 4. Optional system TrueType font embossing if available
        let mut parts = vec![plate_body, relief, pillar, stl_tab];
        if let Ok(font) = Font::system_default()
            && let Ok(lbl) = text_solid(
                &font,
                "FAB",
                1.2.mm(),
                &TextOptions {
                    size: 6.mm(),
                    ..TextOptions::default()
                },
            )
        {
            parts.push(
                lbl.align(Align::Bottom, 3.8.mm())
                    .translate(0.mm(), (-13).mm(), 0.mm()),
            );
        }

        let badge = Solid::union_all(&parts).named("asset_ingestion_badge");
        let cfg = SupportConfig {
            style: SupportStyle::BridgeScaffold,
            cooling_profile: Some(CoolingProfile::pla()),
            ..SupportConfig::pla_04mm()
        };
        let sup = generate_supports(badge, printer, &cfg);
        check!(badge, [watertight(), fits_bed()]);

        let plate = Plate::new().place(badge, Placement::Exact(RigidTransform::IDENTITY));
        let plate = sup.apply_to_plate(plate, RigidTransform::IDENTITY, true);
        BuildOutput::from_plate(plate)
    })
}

fn build_procedural_enclosure(printer: &Printer) -> BuildOutput {
    let width_mm = rand::choose("width_mm", &[44, 56]);
    let has_visor = rand::bool("has_visor");
    let wall_mm = rand::choose("wall_mm", &[2, 3]);

    // Use LayoutSolver to place an internal PCB keepout centered inside the enclosure.
    let mut solver = LayoutSolver::new();
    let enc_box = solver.add_box("enclosure", Some([width_mm.mm(), 34.mm(), 20.mm()]));
    let pcb_box = solver.add_box("pcb_keepout", Some([26.mm(), 18.mm(), 6.mm()]));
    solver.fix_min(enc_box, Axis::X, 0.mm());
    solver.fix_min(enc_box, Axis::Y, 0.mm());
    solver.fix_min(enc_box, Axis::Z, 0.mm());
    solver.require_centered_on(pcb_box, enc_box, Axis::X);
    solver.require_centered_on(pcb_box, enc_box, Axis::Y);
    solver.require_inside(pcb_box, enc_box, (wall_mm + 1).mm());
    let sol = solver.solve().expect("layout solver should converge");
    let enc_bb = sol.boxes["enclosure"];
    let pcb_bb = sol.boxes["pcb_keepout"];
    let enc_cx = 0.5 * (enc_bb.min[0] + enc_bb.max[0]);
    let enc_cy = 0.5 * (enc_bb.min[1] + enc_bb.max[1]);
    let pcb_cx = 0.5 * (pcb_bb.min[0] + pcb_bb.max[0]);
    let pcb_cy = 0.5 * (pcb_bb.min[1] + pcb_bb.max[1]);
    let pcb_cz = 0.5 * (pcb_bb.min[2] + pcb_bb.max[2]);

    let outer = cuboid(width_mm.mm(), 34.mm(), 20.mm()).align(Align::Bottom, Bed::z0());
    let cavity = cuboid_void(
        (width_mm - 2 * wall_mm).mm(),
        (34 - 2 * wall_mm).mm(),
        20.mm(),
    )
    .align(Align::Bottom, wall_mm.mm());
    let mut body = outer.subtract(cavity);
    if has_visor {
        let visor = cuboid(16.mm(), 10.mm(), 3.mm())
            .align(Align::Bottom, 17.mm())
            .translate(0.mm(), 20.mm(), 0.mm());
        body = body.union(visor);
    }
    let body = body.named("procedural_enclosure");

    let pcb_ko = keepout_box(26.mm(), 18.mm(), 6.mm()).named("pcb_envelope");
    let pcb_xf =
        RigidTransform::translation((pcb_cx - enc_cx).mm(), (pcb_cy - enc_cy).mm(), pcb_cz.mm());
    let asm = Assembly::new()
        .add_solid(body, RigidTransform::IDENTITY)
        .add_keepout(pcb_ko, pcb_xf);

    let cfg = SupportConfig {
        style: SupportStyle::MinimalPillars,
        ..SupportConfig::abs_enclosed()
    };
    let sup = generate_supports(body, printer, &cfg);

    check!(
        body,
        [watertight(), single_shell(), fits_bed(), keepout_disjoint()]
    );

    let plate = Plate::new().place(body, Placement::Exact(RigidTransform::IDENTITY));
    let plate = sup.apply_to_plate(plate, RigidTransform::IDENTITY, true);
    BuildOutput::new(asm, plate)
}

fn export_and_audit(name: &str, out: &BuildOutput, printer: &Printer, dir: &std::path::Path) {
    let vrep = verify_build(out, printer);
    assert!(
        vrep.passed,
        "{name} failed verify_build:\n{}",
        vrep.format_human(&out.provenance)
    );
    let path = dir.join(name);
    let erep = export_3mf(&out.plate, &path, ValidationLevel::Paranoid)
        .unwrap_or_else(|e| panic!("{name} Paranoid 3MF export failed: {e}"));
    let audit = validate_3mf_archive(&path)
        .unwrap_or_else(|e| panic!("{name} archive round-trip audit failed: {e}"));
    let reimported = import_3mf_file(&path, &MeshImportOptions::default())
        .unwrap_or_else(|e| panic!("{name} import_3mf_file round-trip failed: {e}"));
    assert!(
        reimported.original_triangles > 0,
        "{name} re-imported 3MF had 0 triangles"
    );
    let require_slicer = std::env::var("FABIO_REQUIRE_SLICER").as_deref() == Ok("1");
    let slicer_tag = match run_slicer_check(&path, None) {
        Some(sc) => {
            assert!(
                sc.ok,
                "{name} failed headless {} slice:\nstdout:\n{}\nstderr:\n{}",
                sc.slicer, sc.stdout_tail, sc.stderr_tail
            );
            format!("{}:OK", sc.slicer)
        }
        None => {
            assert!(
                !require_slicer,
                "FABIO_REQUIRE_SLICER=1 set, but neither orca-slicer nor prusa-slicer was found on PATH"
            );
            "slicer:none".to_string()
        }
    };
    println!(
        "[OK] {name:<36} {:>7} B | meshes={:<2} tris={:<6} | normal={:<2} mod={:<2} | model_keys={:<2} proj_keys={:<2} | {slicer_tag}",
        erep.bytes,
        audit.mesh_objects,
        audit.total_triangles,
        audit.normal_parts,
        audit.modifier_parts,
        audit.model_settings_keys,
        audit.project_settings_keys,
    );
}

fn main() {
    let printer = fdm::default_04mm();
    let out_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/validated_3mf");
    std::fs::create_dir_all(&out_dir).expect("create validated_3mf dir");

    println!(
        "Generating and validating all-features 3MF suite in {}",
        out_dir.display()
    );
    export_and_audit(
        "01_globetrotter_supported_pla.3mf",
        &build_globetrotter_supported(&printer),
        &printer,
        &out_dir,
    );
    export_and_audit(
        "02_dfam_bracket_petg.3mf",
        &build_dfam_bracket(&printer),
        &printer,
        &out_dir,
    );
    export_and_audit(
        "03_asset_ingestion_badge_pla.3mf",
        &build_asset_ingestion_badge(&printer),
        &printer,
        &out_dir,
    );

    // Exhaustive DST sweep with Paranoid 3MF round-trip validation on EVERY state!
    let dst = verify_procedural_with_extra(
        || build_procedural_enclosure(&printer),
        &printer,
        64,
        false,
        check_3mf_roundtrip,
    );
    assert!(
        dst.passed,
        "Procedural enclosure DST failed: {:?}",
        dst.first_failure
    );
    println!(
        "[DST OK] procedural_enclosure: mode={:?}, states_verified={}, est_card={}",
        dst.mode, dst.states_verified, dst.estimated_cardinality
    );

    let enc_out = BuildOutput::eval(vec![1, 1, 1], || build_procedural_enclosure(&printer));
    export_and_audit(
        "04_procedural_dst_enclosure_abs.3mf",
        &enc_out,
        &printer,
        &out_dir,
    );
}
