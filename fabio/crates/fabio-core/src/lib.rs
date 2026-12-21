//! Core eDSL, fixed-point units, arena-backed `Copy` handles, dual coordinate
//! spaces (`Assembly` vs. `Plate`), provenance tracking, and quantized DST
//! randomness for `fabio`.

pub mod check_spec;
pub mod geometry;
pub mod printer;
pub mod provenance;
pub mod rand;
pub mod scene;
pub mod units;

pub use check_spec::{
    CheckKind, CheckRequest, keepout_disjoint, max_overhang, min_bed_contact, min_clearance,
    min_wall_thickness, no_floating_shells, no_hanging_islands, register_checks, single_shell,
};
pub use geometry::{
    Aabb3, Align, Bed, Context, Datum, EvalWarning, FaceCell, FaceDir, FaceRef, KeepOut, NodeId,
    SceneNode, Shape, ShapeRole, Solid, Void, allow_check, circle_section, clear_part_cache, cube,
    cuboid, cuboid_void, cylinder, cylinder_tapered, default_clearance, extrude, hole, keepout_box,
    part, part_cache_len, random_part, rect_section, revolve, spacer, sphere, with_active_ctx,
    with_active_ctx_mut, with_context,
};
pub use printer::{Printer, fdm, with_printer};
pub use provenance::{CallSiteId, ProvenanceTable, SourceSpan, Suppression};
pub use rand::{ChoiceRecord, ChoiceTape};
pub use scene::{
    Assembly, BuildOutput, OnBed, PlacedKeepOut, PlacedSolid, Placement, Plate, RigidTransform,
    single_part,
};
pub use units::{Angle, Area, Length, UnitExt, Volume};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixed_point_units_avoid_float_drift() {
        let wall = 8 * 0.4.mm();
        assert_eq!(wall, 3.2.mm());
        assert_eq!(wall.um(), 3_200);
        assert_eq!((2.0.mm() + 0.4.mm() + 0.4.mm()).um(), 2_800);
    }

    #[test]
    fn provenance_survives_booleans() {
        let out = BuildOutput::eval(vec![], || {
            let base = cuboid(20.mm(), 20.mm(), 10.mm()).named("base");
            let cut = hole(3.mm(), 14.mm()).named("bolt_hole");
            let body = base.subtract(cut).named("bracket");
            BuildOutput::from_plate(Plate::new().place(body, OnBed))
        });

        let mesh = out.plate.combined_manifold().get_mesh_gl64(0);
        assert!(mesh.tri_verts.len() / 3 > 12);
        let fallback = CallSiteId(0);
        let tri_sites = out.provenance.map_mesh_triangles(&mesh, fallback);
        assert_eq!(tri_sites.len(), mesh.tri_verts.len() / 3);
        // Should contain triangles attributed to both labeled sources.
        let labels: std::collections::HashSet<String> = tri_sites
            .iter()
            .filter_map(|&id| out.provenance.get(id)?.label.clone())
            .collect();
        assert!(
            !labels.is_empty(),
            "expected provenance labels to survive subtraction"
        );
    }

    #[test]
    fn unused_cutout_emits_warning() {
        let out = BuildOutput::eval(vec![], || {
            let base = cuboid(10.mm(), 10.mm(), 10.mm());
            let miss = cuboid_void(4.mm(), 4.mm(), 4.mm())
                .named("miss_hole")
                .translate(50.mm(), 0.mm(), 0.mm());
            let body = base.subtract(miss);
            BuildOutput::from_plate(Plate::new().place(body, OnBed))
        });
        assert!(
            out.warnings.iter().any(|w| w.code == "UnusedCutout"),
            "expected UnusedCutout warning, got {:?}",
            out.warnings
        );
    }

    #[test]
    #[should_panic(expected = "inside pure part")]
    fn rand_inside_pure_part_panics() {
        let _ = BuildOutput::eval(vec![], || {
            let s = part("bad_pure", 1u64, || {
                let n = rand::int("n", 1..=3);
                cuboid((n * 10).mm(), 10.mm(), 10.mm())
            });
            BuildOutput::from_plate(Plate::new().place(s, OnBed))
        });
    }

    #[test]
    fn pure_part_cache_memoizes() {
        clear_part_cache();
        let before = part_cache_len();
        let _ = BuildOutput::eval(vec![], || {
            let a = part("cached_block_test", (12.mm(), 6.mm()), || {
                cuboid(12.mm(), 6.mm(), 4.mm())
            });
            let b = part("cached_block_test", (12.mm(), 6.mm()), || {
                cuboid(12.mm(), 6.mm(), 4.mm())
            });
            BuildOutput::from_plate(Plate::new().place(a.union(b), OnBed))
        });
        assert!(part_cache_len() > before);
    }

    #[test]
    #[should_panic(expected = "inside pure part")]
    fn random_part_nested_inside_pure_part_still_panics() {
        let _ = BuildOutput::eval(vec![], || {
            let s = part("outer_pure", 42u64, || {
                random_part("inner_random", || {
                    let n = rand::int("n", 1..=3);
                    cuboid((n * 10).mm(), 10.mm(), 10.mm())
                })
            });
            BuildOutput::from_plate(Plate::new().place(s, OnBed))
        });
    }

    #[test]
    fn slot_through_is_symmetric_across_target_thickness() {
        let _ = BuildOutput::eval(vec![], || {
            let panel = cuboid(40.mm(), 6.mm(), 20.mm());
            let cell = panel.face(FaceDir::Front).inset(4.mm()).grid(1, 1, 2.mm())[0];
            let slot = cell.slot_through(panel);
            let pb = panel.bounds();
            let sb = slot.bounds();
            let front_overhang = pb.min[1] - sb.min[1];
            let back_overhang = sb.max[1] - pb.max[1];
            assert!(
                (front_overhang - back_overhang).abs() < 1e-3,
                "expected symmetric slot_through overhang, got front={front_overhang:.3} back={back_overhang:.3}"
            );
            BuildOutput::from_plate(Plate::new().place(panel, OnBed))
        });
    }
}
