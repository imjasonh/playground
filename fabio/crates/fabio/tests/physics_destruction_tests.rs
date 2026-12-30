//! Integration tests for `fabio-physics`: deterministic Voronoi fracturing,
//! `rapier3d-f64` artillery blast & gravity settling, footprint culling,
//! watertight/non-floating printability, and live `prusa-slicer` slicing.

use fabio::export::{ValidationLevel, export_3mf, run_slicer_check, validate_3mf_archive};
use fabio::physics::{BlastConfig, blast_and_settle};
use fabio::prelude::*;

#[test]
fn physics_blast_is_deterministic_watertight_and_sliceable() {
    let printer = fdm::default_04mm();

    let run_once = || {
        let mut stats = None;
        let out = BuildOutput::eval(vec![], || {
            let wall_a = cuboid(80.mm(), 7.mm(), 64.mm())
                .align(Align::Bottom, Bed::z0())
                .translate(40.mm(), 3.5.mm(), 0.mm());
            let wall_b = cuboid(7.mm(), 60.mm(), 64.mm())
                .align(Align::Bottom, Bed::z0())
                .translate(3.5.mm(), 30.mm(), 0.mm());
            let base = cuboid(84.mm(), 64.mm(), 2.4.mm())
                .align(Align::Bottom, Bed::z0())
                .translate(40.mm(), 30.mm(), 0.mm());
            let intact = Solid::union_all(&[wall_a, wall_b, base]).named("test_ruin");

            let cfg = BlastConfig {
                epicenter: [52.0, 6.0, 48.0],
                vaporize_radius_mm: 14.0,
                fracture_radius_mm: 42.0,
                anchor_z_mm: 10.0,
                cell_count: 28,
                course_bias_z: 1.5,
                blast_speed_mms: 400.0,
                upward_lift: 0.2,
                sim_seconds: 2.5,
                min_shard_volume_mm3: 25.0,
                embed_mm: 0.4,
                footprint_margin_mm: 4.0,
                footprint_polygon_mm: None,
                support_scree_mounds: true,
                seed: 1337,
                ..BlastConfig::default()
            };
            let res = blast_and_settle(intact, &cfg);
            stats = Some(res.stats.clone());
            check!(
                res.ruined_solid,
                [watertight(), no_floating_shells(), fits_bed()]
            );
            BuildOutput::from_plate(
                Plate::new()
                    .place(res.ruined_solid, Placement::Exact(RigidTransform::IDENTITY))
                    .with_cooling(CoolingProfile::pla()),
            )
        });
        (out, stats.unwrap())
    };

    let (out1, stats1) = run_once();
    let (out2, stats2) = run_once();

    // Exact determinism across repeated runs with the same seed.
    assert_eq!(stats1.shards_spawned, stats2.shards_spawned);
    assert_eq!(stats1.shards_kept, stats2.shards_kept);
    assert_eq!(stats1.sim_steps, stats2.sim_steps);
    assert_eq!(
        out1.plate.combined_manifold().num_tri(),
        out2.plate.combined_manifold().num_tri()
    );
    assert!(
        stats1.shards_spawned >= 4,
        "expected fractured masonry shards to spawn, got {:?}",
        stats1
    );
    assert!(
        stats1.shards_kept >= 1,
        "expected settled rubble shards to land inside footprint, got {:?}",
        stats1
    );

    let rep = verify_build(&out1, &printer);
    assert!(
        rep.passed,
        "physics blasted ruin failed verify_build:\n{}",
        rep.format_human(&out1.provenance)
    );

    let tmp = std::env::temp_dir().join("fabio_test_physics_ruin.3mf");
    export_3mf(&out1.plate, &tmp, ValidationLevel::Paranoid).expect("export physics ruin 3mf");
    let audit = validate_3mf_archive(&tmp).expect("audit physics ruin 3mf");
    assert!(audit.total_triangles > 100);
    if let Some(sc) = run_slicer_check(&tmp, None) {
        assert!(
            sc.ok,
            "prusa-slicer failed on physics ruin:\n{}\n{}",
            sc.stdout_tail, sc.stderr_tail
        );
    }
    let _ = std::fs::remove_file(&tmp);
}
