//! Physics-driven Gothic Ruin Destruction showcase:
//!
//! 1. Builds an **intact** two-story Gothic L-corner bastion (ashlar courses,
//!    pointed lancet windows, chamfered buttresses, stringcourse cornices,
//!    interior upper-story ledge).
//! 2. Fractures the upper impact zone into anisotropic 3D Voronoi masonry slabs,
//!    detonates an artillery shell in deterministic `rapier3d-f64` rigid-body
//!    physics, and lets the debris tumble and settle by gravity onto the courtyard.
//! 3. Fuses the settled rubble into a watertight, bed-flat, FDM-printable solid,
//!    verifies it with `verify_build`, exports a `Paranoid` `.3mf`, slices it in
//!    live `prusa-slicer`, and renders before/after PNGs.

use std::path::PathBuf;
use std::time::Instant;

use fabio::export::{ValidationLevel, export_3mf, run_slicer_check, validate_3mf_archive};
use fabio::physics::{BlastConfig, blast_and_settle};
use fabio::prelude::*;
use fabio::render::{ViewKind, render_sheet, render_single};

const WALL_T: f64 = 7.2;
const WALL_H: f64 = 112.0;
const LONG_L: f64 = 148.0;
const SHORT_L: f64 = 104.0;
const FLOOR_Z: f64 = 66.0;

/// Builds a single intact Gothic wall segment along +X (from `0` to `len`, thickness `WALL_T` along +Y).
fn gothic_wall(len: f64, height: f64, n_bays: usize) -> Solid {
    let mut parts = vec![
        // Main structural wall slab
        cuboid(len.mm(), WALL_T.mm(), height.mm())
            .align(Align::Bottom, Bed::z0())
            .translate((0.5 * len).mm(), (0.5 * WALL_T).mm(), 0.mm()),
        // Flared ground plinth (self-supporting 45° chamfer via stepped band)
        cuboid((len + 2.0).mm(), (WALL_T + 2.4).mm(), 8.mm())
            .align(Align::Bottom, Bed::z0())
            .translate((0.5 * len).mm(), (0.5 * WALL_T).mm(), 0.mm()),
        // Mid-story profiled stringcourse cornice at FLOOR_Z
        cuboid((len + 1.6).mm(), (WALL_T + 2.6).mm(), 4.2.mm())
            .align(Align::Bottom, (FLOOR_Z - 2.0).mm())
            .translate((0.5 * len).mm(), (0.5 * WALL_T).mm(), 0.mm()),
        // Upper parapet cornice
        cuboid((len + 1.6).mm(), (WALL_T + 2.6).mm(), 4.0.mm())
            .align(Align::Bottom, (height - 4.0).mm())
            .translate((0.5 * len).mm(), (0.5 * WALL_T).mm(), 0.mm()),
    ];

    // Exterior chamfered buttresses between bays
    let bay_w = len / (n_bays as f64);
    for i in 0..=n_bays {
        let bx = (i as f64) * bay_w;
        let b_lower = cuboid(8.4.mm(), 5.4.mm(), (FLOOR_Z + 2.0).mm())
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
        // Ground-floor pointed arch window
        let arch_g = pointed_arch_section(16.mm(), 34.mm(), 10.mm(), 12);
        let win_g = extrude(&arch_g, (WALL_T + 8.0).mm())
            .rotate(90.deg(), 0.deg(), 0.deg())
            .translate(cx.mm(), (WALL_T + 4.0).mm(), 15.mm())
            .as_void();
        cuts.push(win_g);

        // Upper-story pointed arch window
        let arch_u = pointed_arch_section(14.mm(), 28.mm(), 9.mm(), 12);
        let win_u = extrude(&arch_u, (WALL_T + 8.0).mm())
            .rotate(90.deg(), 0.deg(), 0.deg())
            .translate(cx.mm(), (WALL_T + 4.0).mm(), (FLOOR_Z + 8.0).mm())
            .as_void();
        cuts.push(win_u);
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

/// Builds the complete intact (un-ruined) two-story Gothic L-corner cathedral bastion.
fn build_intact_gothic_bastion() -> Solid {
    let wall_x = gothic_wall(LONG_L, WALL_H, 4);
    let wall_y = gothic_wall(SHORT_L, WALL_H, 3).rotate(0.deg(), 0.deg(), 90.deg());

    // Corner octagonal watchtower pier with battlements
    let corner_tower = cylinder_segments(10.5.mm().rad(), (WALL_H + 10.0).mm(), 8)
        .align(Align::Bottom, Bed::z0())
        .translate(2.mm(), 2.mm(), 0.mm());

    // Courtyard flagstone base slab (2.4 mm thick) so fallen rubble settles onto a real floor
    let courtyard = cuboid((LONG_L + 6.0).mm(), (SHORT_L + 6.0).mm(), 2.4.mm())
        .align(Align::Bottom, Bed::z0())
        .translate(
            (0.5 * LONG_L - 2.0).mm(),
            (0.5 * SHORT_L - 2.0).mm(),
            0.mm(),
        );

    // Interior upper-story fighting deck supported by a 45° corbel ledger
    let deck = cuboid(76.mm(), 52.mm(), 4.2.mm())
        .align(Align::Bottom, (FLOOR_Z - 2.0).mm())
        .translate(42.mm(), 30.mm(), 0.mm());

    Solid::union_all(&[wall_x, wall_y, corner_tower, courtyard, deck])
        .named("intact_gothic_bastion")
}

fn main() {
    let printer = fdm::default_04mm();
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let out_dir = repo_root.join("target/physics_terrain");
    let img_dir = repo_root.join("docs/examples");
    std::fs::create_dir_all(&out_dir).expect("create target/physics_terrain");
    std::fs::create_dir_all(&img_dir).expect("create docs/examples");

    // 1. Build & render BEFORE (intact gothic bastion)
    let intact_out = BuildOutput::eval(vec![], || {
        let intact = build_intact_gothic_bastion();
        check!(intact, [watertight(), no_floating_shells(), fits_bed()]);
        BuildOutput::from_plate(
            Plate::new()
                .place(intact, Placement::Exact(RigidTransform::IDENTITY))
                .with_cooling(CoolingProfile::pla()),
        )
    });
    let intact_rep = verify_build(&intact_out, &printer);
    assert!(
        intact_rep.passed,
        "intact bastion failed verify_build:\n{}",
        intact_rep.format_human(&intact_out.provenance)
    );
    render_single(
        &intact_out,
        None,
        ViewKind::Iso,
        None,
        1024,
        img_dir.join("physics_terrain_1_intact.png"),
    )
    .expect("render intact PNG");

    // 2. Run 4 distinct physics-blasted destruction scenarios!
    let fp_poly = vec![
        [-5.0, -5.0],
        [LONG_L + 1.0, -5.0],
        [LONG_L + 1.0, SHORT_L + 1.0],
        [-5.0, SHORT_L + 1.0],
    ];

    let scenarios: Vec<(&str, Vec<BlastConfig>)> = vec![
        (
            "1_upper_nave_strike",
            vec![BlastConfig {
                epicenter: [96.0, 10.0, 82.0],
                vaporize_radius_mm: 22.0,
                fracture_radius_mm: 68.0,
                anchor_z_mm: 16.0,
                cell_count: 54,
                course_bias_z: 1.65,
                blast_speed_mms: 460.0,
                upward_lift: 0.22,
                sim_seconds: 3.0,
                min_shard_volume_mm3: 30.0,
                embed_mm: 0.45,
                footprint_margin_mm: 4.0,
                footprint_polygon_mm: Some(fp_poly.clone()),
                support_scree_mounds: true,
                seed: 40_011,
            }],
        ),
        (
            "2_corner_tower_collapse",
            vec![BlastConfig {
                epicenter: [16.0, 16.0, 72.0],
                vaporize_radius_mm: 24.0,
                fracture_radius_mm: 72.0,
                anchor_z_mm: 14.0,
                cell_count: 58,
                course_bias_z: 1.55,
                blast_speed_mms: 420.0,
                upward_lift: 0.18,
                sim_seconds: 3.0,
                min_shard_volume_mm3: 30.0,
                embed_mm: 0.45,
                footprint_margin_mm: 4.0,
                footprint_polygon_mm: Some(fp_poly.clone()),
                support_scree_mounds: true,
                seed: 40_022,
            }],
        ),
        (
            "3_ground_vehicle_breach",
            vec![BlastConfig {
                epicenter: [76.0, 6.0, 32.0],
                vaporize_radius_mm: 24.0,
                fracture_radius_mm: 64.0,
                anchor_z_mm: 3.0,
                cell_count: 56,
                course_bias_z: 1.75,
                blast_speed_mms: 500.0,
                upward_lift: 0.28,
                sim_seconds: 3.0,
                min_shard_volume_mm3: 30.0,
                embed_mm: 0.45,
                footprint_margin_mm: 4.0,
                footprint_polygon_mm: Some(fp_poly.clone()),
                support_scree_mounds: true,
                seed: 40_033,
            }],
        ),
        (
            "4_twin_shell_siege",
            vec![
                BlastConfig {
                    epicenter: [104.0, 8.0, 76.0],
                    vaporize_radius_mm: 20.0,
                    fracture_radius_mm: 60.0,
                    anchor_z_mm: 12.0,
                    cell_count: 48,
                    course_bias_z: 1.65,
                    blast_speed_mms: 440.0,
                    upward_lift: 0.20,
                    sim_seconds: 2.5,
                    min_shard_volume_mm3: 30.0,
                    embed_mm: 0.45,
                    footprint_margin_mm: 4.0,
                    footprint_polygon_mm: Some(fp_poly.clone()),
                    support_scree_mounds: true,
                    seed: 40_044,
                },
                BlastConfig {
                    epicenter: [10.0, 72.0, 68.0],
                    vaporize_radius_mm: 20.0,
                    fracture_radius_mm: 58.0,
                    anchor_z_mm: 12.0,
                    cell_count: 46,
                    course_bias_z: 1.65,
                    blast_speed_mms: 440.0,
                    upward_lift: 0.20,
                    sim_seconds: 2.5,
                    min_shard_volume_mm3: 30.0,
                    embed_mm: 0.45,
                    footprint_margin_mm: 4.0,
                    footprint_polygon_mm: Some(fp_poly.clone()),
                    support_scree_mounds: true,
                    seed: 40_055,
                },
            ],
        ),
    ];

    for (name, blasts) in scenarios {
        let t0 = Instant::now();
        let mut last_stats = None;
        let blasted_out = BuildOutput::eval(vec![], || {
            let mut cur = build_intact_gothic_bastion();
            for cfg in &blasts {
                let res = blast_and_settle(cur, cfg);
                last_stats = Some(res.stats.clone());
                cur = res.ruined_solid;
            }
            check!(cur, [watertight(), no_floating_shells(), fits_bed()]);
            BuildOutput::from_plate(
                Plate::new()
                    .place(cur, Placement::Exact(RigidTransform::IDENTITY))
                    .with_cooling(CoolingProfile::pla()),
            )
        });
        let elapsed = t0.elapsed();
        let stats = last_stats.expect("blast stats");
        let rep = verify_build(&blasted_out, &printer);
        assert!(
            rep.passed,
            "{name} failed verify_build:\n{}",
            rep.format_human(&blasted_out.provenance)
        );

        let three_mf = out_dir.join(format!("physics_{name}.3mf"));
        export_3mf(&blasted_out.plate, &three_mf, ValidationLevel::Paranoid)
            .expect("export physics terrain 3mf");
        let audit = validate_3mf_archive(&three_mf).expect("audit physics terrain 3mf");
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

        render_single(
            &blasted_out,
            None,
            ViewKind::Iso,
            None,
            1024,
            img_dir.join(format!("physics_gallery_{name}.png")),
        )
        .expect("render scenario iso PNG");

        if name == "1_upper_nave_strike" {
            render_single(
                &blasted_out,
                None,
                ViewKind::Iso,
                None,
                1024,
                img_dir.join("physics_terrain_2_blasted_iso.png"),
            )
            .expect("render blasted iso PNG");
            render_sheet(
                &blasted_out,
                None,
                None,
                1200,
                img_dir.join("physics_terrain_3_blasted_sheet.png"),
            )
            .expect("render blasted 4-view sheet PNG");
        }

        println!(
            "[OK] {name:<26} {:>5.2}s | spawned={:<2} kept={:<2} steps={:<3} | tris={:<6} | {slicer_tag}",
            elapsed.as_secs_f64(),
            stats.shards_spawned,
            stats.shards_kept,
            stats.sim_steps,
            audit.total_triangles
        );
    }
}
