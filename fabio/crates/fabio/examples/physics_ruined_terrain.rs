//! Warhammer 40,000 (11th Edition) Physics-Blasted Gothic Ruin Terrain in `fabio`.
//!
//! Combines **full 11th Edition Event Companion rules compliance** with **real
//! `rapier3d-f64` Voronoi fracture & gravity-settled physics destruction**:
//! - **Official 11th Edition `LargeL` footprint:** `11.5" × 7"` (`292.1 × 177.8 mm`)
//!   verified with `within_footprint(footprint_poly, 12.7.mm())` (`0.5"` edge margin).
//! - **Playable `FLOOR_Z = 82.0 mm` (`> 3"`) Plunging Fire second floor:**
//!   `DECK_DEPTH = 65.0 mm` slide-in locking upper deck (fits 32/40/50 mm bases),
//!   supported by continuous 39.5° interior corbel ledgers and anti-tip locking pockets
//!   protected from fracturing via `BlastConfig::protected_boxes`.
//! - **Dual `Assembly` + flat-pack `Plate`:** renders the assembled ruin with the
//!   second floor seated at `Z = 82.0 mm`, while exporting a flat-pack build plate
//!   with the ruin and slide-in deck side-by-side (`min_plate_clearance(3.0.mm())`,
//!   `fits_bed()` on `220 × 220 mm`, Paranoid `.3mf`, and live `prusa-slicer:OK`).

use std::path::PathBuf;
use std::time::Instant;

use fabio::export::{ValidationLevel, export_3mf, run_slicer_check, validate_3mf_archive};
use fabio::physics::{BlastConfig, blast_and_settle};
use fabio::prelude::*;
use fabio::render::{ViewKind, render_assembly_sheet, render_assembly_single, render_single};

// ---------------------------------------------------------------------------
// 11th Edition Warhammer 40,000 Rules Constants (mm) — identical to warhammer_terrain.rs
// ---------------------------------------------------------------------------
const WALL_T: f64 = 7.2; // Structural masonry wall thickness
const FLOOR_Z: f64 = 82.0; // > 76.2 mm (3") triggers 11th Ed Plunging Fire (+1 BS)
const FLOOR_T: f64 = 4.6; // Slide-in upper deck thickness
const DECK_DEPTH: f64 = 65.0; // Unobstructed upper deck depth (32/40/50 mm bases)
const CURB_H: f64 = 3.2; // Low exposed-edge curb
const EDGE_MARGIN_MM: f64 = 12.7; // 0.5" minimum clearance inside official 11th Ed footprint
const LEDGE_W: f64 = 10.0; // Continuous 39.5° interior deck ledger reach
const TAB_W: f64 = 14.0; // Anti-tip deck locking tab width
const TAB_DEPTH: f64 = 3.0; // Locking tab embed depth into wall pocket
const FIT_TOL: f64 = 0.35; // Slide-in deck clearance tolerance

const LONG_L: f64 = 192.0; // Fits cleanly inside 292.1 mm footprint + 220 mm bed
const SHORT_L: f64 = 114.0; // Fits cleanly inside 177.8 mm footprint + 220 mm bed
const WALL_H: f64 = 142.0; // Full two-story Gothic cathedral height
const DECK_A: f64 = 88.0; // Deck span along long wing (+X)
const DECK_B: f64 = 82.0; // Deck span along short wing (+Y)
const TAB_XS_A: &[f64] = &[32.0, 68.0];
const TAB_XS_B: &[f64] = &[30.0, 62.0];

/// Builds one intact 2-story Gothic wall wing along +X (`0..len`, thickness `WALL_T` along +Y),
/// including the continuous 39.5° interior deck ledger and anti-tip locking tab pockets at `FLOOR_Z`.
fn gothic_wing_40k(len: f64, height: f64, n_bays: usize, deck_len: f64, tab_xs: &[f64]) -> Solid {
    let mut parts = vec![
        // Main structural wall slab
        cuboid(len.mm(), WALL_T.mm(), height.mm())
            .align(Align::Bottom, Bed::z0())
            .translate((0.5 * len).mm(), (0.5 * WALL_T).mm(), 0.mm()),
        // Flared ground plinth
        cuboid((len + 2.0).mm(), (WALL_T + 2.2).mm(), 8.mm())
            .align(Align::Bottom, Bed::z0())
            .translate((0.5 * len).mm(), (0.5 * WALL_T).mm(), 0.mm()),
        // Mid-story profiled stringcourse cornice at FLOOR_Z
        cuboid((len + 1.6).mm(), (WALL_T + 2.4).mm(), 4.2.mm())
            .align(Align::Bottom, (FLOOR_Z - 2.0).mm())
            .translate((0.5 * len).mm(), (0.5 * WALL_T).mm(), 0.mm()),
        // Upper parapet cornice
        cuboid((len + 1.6).mm(), (WALL_T + 2.4).mm(), 4.0.mm())
            .align(Align::Bottom, (height - 4.0).mm())
            .translate((0.5 * len).mm(), (0.5 * WALL_T).mm(), 0.mm()),
    ];

    // Continuous 39.5° self-supporting interior corbel ledger supporting the slide-in deck
    // at Z = FLOOR_Z - FLOOR_T (77.4 mm) along `0..deck_len`.
    let ledge_h = LEDGE_W * 1.22; // ~39.5° overhang angle -> 100% support-free FDM
    let ledger_sec = polygon_section(&[
        [WALL_T - 0.5, FLOOR_Z - FLOOR_T - ledge_h],
        [WALL_T + LEDGE_W, FLOOR_Z - FLOOR_T],
        [WALL_T - 0.5, FLOOR_Z - FLOOR_T],
    ]);
    let ledger = extrude(&ledger_sec, deck_len.mm())
        .rotate(90.deg(), 0.deg(), 90.deg())
        .translate(0.mm(), 0.mm(), 0.mm());
    parts.push(ledger);

    // Exterior chamfered buttresses between bays
    let bay_w = len / (n_bays as f64);
    for i in 0..=n_bays {
        let bx = (i as f64) * bay_w;
        let b_lower = cuboid(8.6.mm(), 5.4.mm(), (FLOOR_Z + 2.0).mm())
            .align(Align::Bottom, Bed::z0())
            .translate(bx.mm(), (-2.2).mm(), 0.mm());
        let b_upper = cuboid(6.8.mm(), 4.0.mm(), (height - 2.0).mm())
            .align(Align::Bottom, Bed::z0())
            .translate(bx.mm(), (-1.6).mm(), 0.mm());
        parts.push(b_lower);
        parts.push(b_upper);
    }

    // Gothic pointed lancet windows on ground & upper stories
    let mut cuts: Vec<Void> = Vec::new();
    for i in 0..n_bays {
        let cx = ((i as f64) + 0.5) * bay_w;
        let arch_g = pointed_arch_section(18.mm(), 40.mm(), 11.mm(), 12);
        let win_g = extrude(&arch_g, (WALL_T + 8.0).mm())
            .rotate(90.deg(), 0.deg(), 0.deg())
            .translate(cx.mm(), (WALL_T + 4.0).mm(), 16.mm())
            .as_void();
        cuts.push(win_g);

        let arch_u = pointed_arch_section(16.mm(), 32.mm(), 10.mm(), 12);
        let win_u = extrude(&arch_u, (WALL_T + 8.0).mm())
            .rotate(90.deg(), 0.deg(), 0.deg())
            .translate(cx.mm(), (WALL_T + 4.0).mm(), (FLOOR_Z + 12.0).mm())
            .as_void();
        cuts.push(win_u);
    }

    // Anti-tip locking tab pockets recessed into interior wall face right above the ledger
    for &tx in tab_xs {
        let pocket = cuboid_void(
            (TAB_W + 2.0 * FIT_TOL).mm(),
            (TAB_DEPTH + 1.5).mm(),
            (FLOOR_T + 2.0 * FIT_TOL).mm(),
        )
        .align(Align::Bottom, (FLOOR_Z - FLOOR_T - FIT_TOL).mm())
        .translate(tx.mm(), (WALL_T - 0.5 * TAB_DEPTH + 0.5).mm(), 0.mm());
        cuts.push(pocket);
    }

    // Horizontal ashlar masonry course grooves along exterior face
    let mut z = 14.0;
    while z < height - 6.0 {
        let groove = cuboid_void((len + 2.0).mm(), 1.2.mm(), 0.9.mm())
            .align(Align::Bottom, z.mm())
            .translate((0.5 * len).mm(), 0.2.mm(), 0.mm());
        cuts.push(groove);
        z += 7.0;
    }

    Solid::union_all(&parts).subtract_all(&cuts)
}

/// Builds the intact 11th Edition 40k `LargeL` Gothic corner bastion (without the slide-in deck).
fn build_intact_40k_large_l() -> Solid {
    let wing_a = gothic_wing_40k(LONG_L, WALL_H, 5, DECK_A, TAB_XS_A);
    let wing_b = gothic_wing_40k(SHORT_L, WALL_H, 3, DECK_B, TAB_XS_B)
        .mirror([0.0, 1.0, 0.0])
        .rotate(0.deg(), 0.deg(), 90.deg());

    // Corner octagonal watchtower pier
    let corner_tower = cylinder_segments(10.5.mm().rad(), (WALL_H + 10.0).mm(), 8)
        .align(Align::Bottom, Bed::z0())
        .translate(2.mm(), 2.mm(), 0.mm());

    Solid::union_all(&[wing_a, wing_b, corner_tower])
        .align(Align::Bottom, Bed::z0())
        .named("intact_40k_large_l")
}

/// Builds the slide-in 11th Edition Plunging Fire second-story deck (`FLOOR_Z = 82.0 mm`,
/// `DECK_DEPTH = 65.0 mm` for 32/40/50 mm miniature bases) with anti-tip locking tabs,
/// flagstone paver grooves, and a low `3.2 mm` edge curb.
fn build_40k_floor_deck() -> Solid {
    let x0 = WALL_T + FIT_TOL;
    let y0 = WALL_T + FIT_TOL;
    let x1 = DECK_A - 1.0;
    let y1 = DECK_B - 1.0;
    let cx = (x0 + DECK_DEPTH).min(x1);
    let cy = (y0 + DECK_DEPTH).min(y1);

    // Chamfered L-corner playable deck polygon (`>= 65 mm` deep across the corner!)
    let deck_sec = polygon_section(&[
        [x0, y0],
        [x1, y0],
        [x1, y0 + 42.0],
        [cx, cy],
        [x0 + 42.0, y1],
        [x0, y1],
    ]);
    let mut parts = vec![extrude(&deck_sec, FLOOR_T.mm()).align(Align::Bottom, Bed::z0())];

    // Low 3.2 mm parapet curb along the exposed courtyard edge
    let curb_strip = polygon_section(&[
        [x1 - 3.6, y0 + 38.0],
        [x1, y0 + 42.0],
        [cx, cy],
        [x0 + 42.0, y1],
        [x0 + 38.0, y1 - 3.6],
        [cx - 2.6, cy - 2.6],
    ]);
    parts.push(extrude(&curb_strip, CURB_H.mm()).align(Align::Bottom, FLOOR_T.mm()));

    // Anti-tip locking tabs engaging the wall pockets along wing A (-Y) and wing B (-X)
    for &tx in TAB_XS_A {
        let tab = cuboid(TAB_W.mm(), (TAB_DEPTH + 1.2).mm(), (FLOOR_T - 0.4).mm())
            .align(Align::Bottom, 0.2.mm())
            .translate(tx.mm(), (y0 - 0.5 * TAB_DEPTH + 0.4).mm(), 0.mm());
        parts.push(tab);
    }
    for &ty in TAB_XS_B {
        let tab = cuboid((TAB_DEPTH + 1.2).mm(), TAB_W.mm(), (FLOOR_T - 0.4).mm())
            .align(Align::Bottom, 0.2.mm())
            .translate((x0 - 0.5 * TAB_DEPTH + 0.4).mm(), ty.mm(), 0.mm());
        parts.push(tab);
    }

    // 25.4 mm (1") flagstone paver V-grooves on top surface
    let mut cuts: Vec<Void> = Vec::new();
    for gx in [32.0, 58.0] {
        cuts.push(
            cuboid_void(1.0.mm(), (y1 - y0).mm(), 0.8.mm())
                .align(Align::Bottom, (FLOOR_T - 0.6).mm())
                .translate(gx.mm(), (0.5 * (y0 + y1)).mm(), 0.mm()),
        );
    }
    for gy in [32.0, 58.0] {
        cuts.push(
            cuboid_void((x1 - x0).mm(), 1.0.mm(), 0.8.mm())
                .align(Align::Bottom, (FLOOR_T - 0.6).mm())
                .translate((0.5 * (x0 + x1)).mm(), gy.mm(), 0.mm()),
        );
    }

    Solid::union_all(&parts)
        .subtract_all(&cuts)
        .named("plunging_fire_deck_82mm")
}

fn main() {
    // Official 11th Edition `LargeL` footprint: 11.5" × 7" (292.1 × 177.8 mm)
    let footprint_poly = vec![[0.0, 0.0], [292.1, 0.0], [292.1, 177.8], [0.0, 177.8]];
    // Placement of the ruin inside the 292.1 × 177.8 mm footprint with >= 12.7 mm (0.5") margin
    let asm_origin = [28.0, 26.0];
    // Safe local XY polygon: strictly inside BOTH the official 292.1 × 177.8 mm footprint
    // (shrunk by EDGE_MARGIN_MM) AND a 220 × 220 mm printer bed!
    let max_local_x = (292.1 - asm_origin[0] - EDGE_MARGIN_MM - 3.0).min(206.0);
    let max_local_y = (177.8 - asm_origin[1] - EDGE_MARGIN_MM - 3.0).min(206.0);
    let safe_local_fp = vec![
        [-10.0, -8.0],
        [max_local_x, -8.0],
        [max_local_x, max_local_y],
        [-10.0, max_local_y],
    ];

    // Protected structural boxes: keep the entire second-floor deck ledger + locking pockets
    // (Z <= FLOOR_Z + 8.0 mm along DECK_A and DECK_B) 100% intact so the slide-in Plunging Fire
    // deck ALWAYS seats and locks with exact 0.35 mm tolerance!
    let protected_deck_mount = vec![
        (
            [-12.0, -10.0, 0.0],
            [DECK_A + 6.0, WALL_T + LEDGE_W + 4.0, FLOOR_Z + 8.0],
        ),
        (
            [-12.0, -10.0, 0.0],
            [WALL_T + LEDGE_W + 4.0, DECK_B + 6.0, FLOOR_Z + 8.0],
        ),
    ];

    // Flat-pack deck placement on the build plate: keep settled rubble out of this XY zone
    // so the flat-pack ruin + slide-in deck maintain >= 3.0 mm clearance on the 220×220 bed!
    let deck_plate_pos = RigidTransform::translation(28.mm(), 28.mm(), 0.mm());
    let flat_pack_deck_keepout = vec![([22.0, 22.0, 0.0], [122.0, 118.0, 30.0])];

    let mut printer = fdm::default_04mm();
    printer.name = "fdm-220mm".to_string();
    printer.bed_size = [220.mm(), 220.mm(), 250.mm()];

    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let out_dir = repo_root.join("target/physics_terrain");
    let img_dir = repo_root.join("docs/examples");
    std::fs::create_dir_all(&out_dir).expect("create target/physics_terrain");
    std::fs::create_dir_all(&img_dir).expect("create docs/examples");

    let build_scene =
        |blasts: &[BlastConfig]| -> (BuildOutput, Option<fabio::physics::BlastStats>) {
            let mut last_stats = None;
            let out = BuildOutput::eval(vec![], || {
                let mut ruin = build_intact_40k_large_l();
                for cfg in blasts {
                    let res = blast_and_settle(ruin, cfg);
                    last_stats = Some(res.stats.clone());
                    ruin = res.ruined_solid;
                }
                let ruin = ruin.named("gothic_40k_physics_ruin");
                let deck = build_40k_floor_deck();

                // Assembled 11th Edition 40k view: ruin + Plunging Fire deck seated at Z = 82.0 mm!
                let asm_xform =
                    RigidTransform::translation(asm_origin[0].mm(), asm_origin[1].mm(), 0.mm());
                let deck_asm_xform = RigidTransform::translation(
                    asm_origin[0].mm(),
                    asm_origin[1].mm(),
                    (FLOOR_Z - FLOOR_T).mm(),
                );
                let asm = Assembly::new()
                    .add_solid(ruin, asm_xform)
                    .add_solid(deck, deck_asm_xform);

                // Flat-pack build plate: ruin + slide-in deck side-by-side on 220×220 bed
                let plate = Plate::new()
                    .place(ruin, Placement::Exact(RigidTransform::IDENTITY))
                    .place(deck, Placement::Exact(deck_plate_pos))
                    .with_cooling(CoolingProfile::pla());

                check!(
                    ruin,
                    [
                        watertight(),
                        no_floating_shells(),
                        min_plate_clearance(3.0.mm()),
                        within_footprint(footprint_poly.clone(), EDGE_MARGIN_MM.mm()),
                        fits_bed(),
                    ]
                );
                BuildOutput::new(asm, plate)
            });
            (out, last_stats)
        };

    // 0. Intact 11th Ed 40k LargeL (Before Blast)
    let (intact_out, _) = build_scene(&[]);
    let intact_rep = verify_build(&intact_out, &printer);
    assert!(
        intact_rep.passed,
        "intact 40k LargeL failed:\n{}",
        intact_rep.format_human(&intact_out.provenance)
    );
    render_assembly_single(
        &intact_out,
        ViewKind::Iso,
        None,
        1024,
        img_dir.join("physics_terrain_1_intact.png"),
    )
    .expect("render intact 40k LargeL");

    // 1–3. Three 11th Edition 40k Physics-Blasted Scenarios (all keeping Z=82mm Plunging Fire deck!)
    let scenarios: Vec<(&str, Vec<BlastConfig>)> = vec![
        (
            "1_upper_nave_strike",
            vec![BlastConfig {
                epicenter: [148.0, 8.0, 98.0],
                vaporize_radius_mm: 24.0,
                fracture_radius_mm: 78.0,
                anchor_z_mm: 16.0,
                cell_count: 54,
                course_bias_z: 1.65,
                blast_speed_mms: 460.0,
                upward_lift: 0.22,
                sim_seconds: 3.0,
                min_shard_volume_mm3: 35.0,
                embed_mm: 0.45,
                footprint_margin_mm: 4.0,
                footprint_polygon_mm: Some(safe_local_fp.clone()),
                protected_boxes: protected_deck_mount.clone(),
                keepout_boxes: flat_pack_deck_keepout.clone(),
                support_scree_mounds: true,
                seed: 40_011,
            }],
        ),
        (
            "2_parapet_and_wing_collapse",
            vec![
                BlastConfig {
                    epicenter: [36.0, 8.0, 128.0],
                    vaporize_radius_mm: 22.0,
                    fracture_radius_mm: 64.0,
                    anchor_z_mm: FLOOR_Z + 8.0,
                    cell_count: 46,
                    course_bias_z: 1.6,
                    blast_speed_mms: 430.0,
                    upward_lift: 0.20,
                    sim_seconds: 2.5,
                    min_shard_volume_mm3: 35.0,
                    embed_mm: 0.45,
                    footprint_margin_mm: 4.0,
                    footprint_polygon_mm: Some(safe_local_fp.clone()),
                    protected_boxes: protected_deck_mount.clone(),
                    keepout_boxes: flat_pack_deck_keepout.clone(),
                    support_scree_mounds: true,
                    seed: 40_022,
                },
                BlastConfig {
                    epicenter: [152.0, 8.0, 72.0],
                    vaporize_radius_mm: 22.0,
                    fracture_radius_mm: 66.0,
                    anchor_z_mm: 14.0,
                    cell_count: 48,
                    course_bias_z: 1.65,
                    blast_speed_mms: 460.0,
                    upward_lift: 0.22,
                    sim_seconds: 2.5,
                    min_shard_volume_mm3: 35.0,
                    embed_mm: 0.45,
                    footprint_margin_mm: 4.0,
                    footprint_polygon_mm: Some(safe_local_fp.clone()),
                    protected_boxes: protected_deck_mount.clone(),
                    keepout_boxes: flat_pack_deck_keepout.clone(),
                    support_scree_mounds: true,
                    seed: 40_023,
                },
            ],
        ),
        (
            "3_twin_wing_siege",
            vec![
                BlastConfig {
                    epicenter: [154.0, 8.0, 86.0],
                    vaporize_radius_mm: 24.0,
                    fracture_radius_mm: 72.0,
                    anchor_z_mm: 14.0,
                    cell_count: 50,
                    course_bias_z: 1.65,
                    blast_speed_mms: 450.0,
                    upward_lift: 0.20,
                    sim_seconds: 2.5,
                    min_shard_volume_mm3: 35.0,
                    embed_mm: 0.45,
                    footprint_margin_mm: 4.0,
                    footprint_polygon_mm: Some(safe_local_fp.clone()),
                    protected_boxes: protected_deck_mount.clone(),
                    keepout_boxes: flat_pack_deck_keepout.clone(),
                    support_scree_mounds: true,
                    seed: 40_044,
                },
                BlastConfig {
                    epicenter: [8.0, 102.0, 114.0],
                    vaporize_radius_mm: 20.0,
                    fracture_radius_mm: 56.0,
                    anchor_z_mm: FLOOR_Z + 8.0,
                    cell_count: 42,
                    course_bias_z: 1.6,
                    blast_speed_mms: 430.0,
                    upward_lift: 0.20,
                    sim_seconds: 2.5,
                    min_shard_volume_mm3: 35.0,
                    embed_mm: 0.45,
                    footprint_margin_mm: 4.0,
                    footprint_polygon_mm: Some(safe_local_fp.clone()),
                    protected_boxes: protected_deck_mount.clone(),
                    keepout_boxes: flat_pack_deck_keepout.clone(),
                    support_scree_mounds: true,
                    seed: 40_055,
                },
            ],
        ),
    ];

    for (name, blasts) in scenarios {
        let t0 = Instant::now();
        let (blasted_out, last_stats) = build_scene(&blasts);
        let elapsed = t0.elapsed();
        let stats = last_stats.expect("blast stats");
        let rep = verify_build(&blasted_out, &printer);
        assert!(
            rep.passed,
            "{name} failed verify_build:\n{}",
            rep.format_human(&blasted_out.provenance)
        );

        let three_mf = out_dir.join(format!("physics_40k_{name}.3mf"));
        export_3mf(&blasted_out.plate, &three_mf, ValidationLevel::Paranoid)
            .expect("export 40k physics terrain 3mf");
        let audit = validate_3mf_archive(&three_mf).expect("audit 40k physics terrain 3mf");
        let slicer_tag = match run_slicer_check(&three_mf, None) {
            Some(sc) => {
                assert!(
                    sc.ok,
                    "prusa-slicer failed on {name}:\n{}\n{}",
                    sc.stdout_tail, sc.stderr_tail
                );
                format!("{}:OK", sc.slicer)
            }
            None => "slicer:SKIPPED".to_string(),
        };

        // Assembled 40k view (with Z=82 mm Plunging Fire second floor seated in place!)
        render_assembly_single(
            &blasted_out,
            ViewKind::Iso,
            None,
            1024,
            img_dir.join(format!("physics_40k_{name}_assembled.png")),
        )
        .expect("render assembled PNG");

        if name == "1_upper_nave_strike" {
            render_assembly_sheet(
                &blasted_out,
                None,
                1200,
                img_dir.join("physics_40k_1_assembled_sheet.png"),
            )
            .expect("render assembled 4-view sheet");
            render_single(
                &blasted_out,
                None,
                ViewKind::Iso,
                None,
                1024,
                img_dir.join("physics_40k_1_flatpack_plate.png"),
            )
            .expect("render flat-pack plate PNG");
        }

        println!(
            "[OK] 40k_{name:<28} {:>5.2}s | spawned={:<2} kept={:<2} steps={:<3} | tris={:<6} | {slicer_tag}",
            elapsed.as_secs_f64(),
            stats.shards_spawned,
            stats.shards_kept,
            stats.sim_steps,
            audit.total_triangles
        );
    }
}
