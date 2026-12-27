//! Functional Heavy-Duty Wall-Mount Shelf Bracket exercising Fabio's FDM DfAM toolkit end-to-end:
//!
//! 1. Authored in natural in-use wall-mounted `Assembly` coordinates (vertical wall flange +
//!    horizontal cantilever shelf arm + central stiffening gusset).
//! 2. `Printer::wall_thickness` for exact extrusion-line multiple flanges/ribs.
//! 3. `teardrop_hole` for self-supporting horizontal mounting bores.
//! 4. `heat_set_insert_hole(HeatSetInsert::M3)` for brass threaded inserts on the shelf arm.
//! 5. `Placement::AutoOrient(AutoOrient::for_load([1.0, 0.0, 0.0]))` automatically rotates the
//!    bracket onto its flat side so continuous XY filament strands wrap around the L-corner
//!    for maximum bending strength with zero supports!
//! 6. `Plate::add_modifier_for_last(..., ModifierSettings::solid_reinforcement())` attaches
//!    100%-infill, 5-wall slicer modifier volumes around the corner root and bolt bosses,
//!    automatically inheriting the `AutoOrient` transform and exporting `Metadata/model_settings.config`.
//! 7. Exhaustive DST verifying `watertight`, `single_shell`, `no_hanging_islands`,
//!    `max_overhang(48.deg())`, `tip_stability(4.mm())`, `min_bed_contact`, and `fits_bed`.

use fabio::export::{ValidationLevel, export_3mf};
use fabio::prelude::*;
use fabio::rand;
use fabio::render::{render_assembly_sheet, render_sheet};
use fabio::verify::{DstMode, inspect_build, verify_procedural};
use std::path::PathBuf;
use std::time::Instant;

fn build_wall_bracket() -> BuildOutput {
    random_part("dfam_wall_bracket", || {
        let p = Printer::current();
        let arm_len = [65.0, 85.0, 105.0][rand::int("arm_len", 0..=2) as usize];
        let wall_h = [60.0, 80.0][rand::int("wall_h", 0..=1) as usize];
        let width = [24.0, 32.0][rand::int("width", 0..=1) as usize];
        let thick = p.wall_thickness(14).as_mm_f64().max(5.6); // 14 perimeters = 5.6 mm

        // Author the bracket in natural wall-mounted Assembly coordinates:
        // - Back wall flange lies in YZ at X ∈ [0, thick], Z ∈ [0, wall_h]
        // - Horizontal shelf arm extends along +X at X ∈ [0, arm_len], Z ∈ [wall_h - thick, wall_h]
        // - Triangular stiffening gusset bridges the inner L-corner cleanly!
        let l_profile = polygon_section(&[
            [0.0, 0.0],
            [thick, 0.0],
            [thick, wall_h - thick],
            [arm_len, wall_h - thick],
            [arm_len, wall_h],
            [0.0, wall_h],
        ]);
        let l_body = extrude(&l_profile, width.mm())
            .rotate(90.deg(), 0.deg(), 0.deg())
            .translate(0.mm(), (0.5 * width).mm(), 0.mm())
            .named("bracket_l_frame");

        // Central structural gusset (exact perimeter multiple thickness).
        let gusset_t = p.wall_thickness(12).as_mm_f64().max(4.8);
        let gx = (arm_len - 14.0).min(wall_h - 14.0);
        let gusset_sec = polygon_section(&[
            [thick - 0.5, wall_h - thick - gx],
            [thick + gx, wall_h - thick + 0.5],
            [thick - 0.5, wall_h - thick + 0.5],
        ]);
        let gusset = extrude(&gusset_sec, gusset_t.mm())
            .rotate(90.deg(), 0.deg(), 0.deg())
            .translate(0.mm(), (0.5 * gusset_t).mm(), 0.mm())
            .named("stiffening_gusset");

        // Horizontal wall-mount teardrop holes (along X through the wall flange) so they
        // print cleanly without sagging regardless of whether printed upright or on-side!
        let wall_bolt_1 = teardrop_hole(4.2.mm().dia(), (thick + 4.0).mm(), 24)
            .rotate(0.deg(), 0.deg(), 90.deg())
            .translate((0.5 * thick).mm(), 0.mm(), 14.mm())
            .named("wall_mount_lower");
        let wall_bolt_2 = teardrop_hole(4.2.mm().dia(), (thick + 4.0).mm(), 24)
            .rotate(0.deg(), 0.deg(), 90.deg())
            .translate((0.5 * thick).mm(), 0.mm(), (wall_h - 16.0).mm())
            .named("wall_mount_upper");

        // Brass M3 heat-set insert pockets on the top shelf surface (Z = wall_h)!
        let ins_1 = heat_set_insert_hole(HeatSetInsert::M3, 0.5.mm(), 24)
            .translate((arm_len - 12.0).mm(), (-0.24 * width).mm(), wall_h.mm())
            .named("shelf_insert_left");
        let ins_2 = heat_set_insert_hole(HeatSetInsert::M3, 0.5.mm(), 24)
            .translate((arm_len - 12.0).mm(), (0.24 * width).mm(), wall_h.mm())
            .named("shelf_insert_right");

        let bracket = l_body
            .union(gusset)
            .subtract_all(&[wall_bolt_1, wall_bolt_2, ins_1, ins_2])
            .named("dfam_wall_bracket");

        // Slicer reinforcement modifier volume wrapping the high-stress inner corner root
        // (authored in the exact same Assembly coordinates — AutoOrient carries it along!).
        let corner_reinforcement = cuboid(22.mm(), (width + 2.0).mm(), 22.mm())
            .translate(9.mm(), 0.mm(), (wall_h - 9.0).mm())
            .named("corner_root_reinforcement");
        let tip_reinforcement = cuboid(16.mm(), (width + 2.0).mm(), (thick + 2.0).mm())
            .translate((arm_len - 12.0).mm(), 0.mm(), (wall_h - 0.5 * thick).mm())
            .named("insert_zone_reinforcement");

        let asm = Assembly::new().add_solid(bracket, RigidTransform::IDENTITY);

        // AutoOrient automatically rotates the wall-mounted L-bracket onto its flat side
        // so the primary bending load along X lies purely in strong XY filament strands
        // with ZERO overhangs!
        let plate = Plate::new()
            .place(
                bracket,
                Placement::AutoOrient(AutoOrient::for_load([1.0, 0.0, 0.0])),
            )
            .add_modifier_for_last(
                corner_reinforcement,
                ModifierSettings::solid_reinforcement(),
            )
            .add_modifier_for_last(tip_reinforcement, ModifierSettings::solid_reinforcement());

        check!(
            bracket,
            [
                watertight(),
                single_shell(),
                no_floating_shells(),
                no_sealed_voids(0.5.mm3()),
                no_hanging_islands(),
                max_overhang(48.deg()),
                tip_stability(4.mm()),
                min_bed_contact(400.mm2()),
                fits_bed(),
            ]
        );

        BuildOutput::new(asm, plate)
    })
}

fn main() {
    let printer = fdm::default_04mm();
    let t0 = Instant::now();
    let p_clone = printer.clone();
    let dst = verify_procedural(
        move || with_printer(p_clone.clone(), build_wall_bracket),
        &printer,
        200,
        false,
    );
    println!(
        "dfam_wall_bracket DST: {:?} passed={} states_verified={}/{} in {:.2}s",
        dst.mode,
        dst.passed,
        dst.states_verified,
        dst.estimated_cardinality,
        t0.elapsed().as_secs_f64()
    );
    if !dst.passed {
        if let Some(fail) = &dst.first_failure {
            eprintln!("FIRST FAILURE choices={:?}:", fail.choices);
            for out in &fail.report.outcomes {
                if out.is_fail() {
                    eprintln!("  FAIL {}: {}", out.check_name, out.message);
                }
            }
        }
        std::process::exit(1);
    }
    assert_eq!(dst.mode, DstMode::Exhaustive);
    assert_eq!(dst.states_verified, 12);

    let sample = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![1, 1, 1], build_wall_bracket)
    });
    let info = inspect_build(&sample, Some(10.0));
    let xf = sample.plate.items[0].transform;
    println!(
        "dfam_wall_bracket: auto_orient_rot={:?} plate={:.1}x{:.1}x{:.1}mm vol={:.0}mm3 modifiers={}",
        xf.rotate_deg,
        info.size_mm[0],
        info.size_mm[1],
        info.size_mm[2],
        info.volume_mm3,
        sample.plate.modifiers.len()
    );

    let out_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/examples");
    let docs_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/examples");
    render_assembly_sheet(
        &sample,
        None,
        1024,
        docs_dir.join("dfam_wall_bracket_assembly.png"),
    )
    .expect("assembly sheet render should succeed");
    render_sheet(
        &sample,
        None,
        None,
        1024,
        docs_dir.join("dfam_wall_bracket_plate_autoorient.png"),
    )
    .expect("plate sheet render should succeed");

    let threemf = out_dir.join("dfam_wall_bracket.3mf");
    let exp = export_3mf(&sample.plate, &threemf, ValidationLevel::Paranoid)
        .expect("Paranoid 3MF export with modifiers should succeed");
    println!(
        "wrote {} ({} bytes, {} objects including {} modifiers)",
        threemf.display(),
        exp.bytes,
        exp.object_count,
        sample.plate.modifiers.len()
    );
}
