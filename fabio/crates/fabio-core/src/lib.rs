//! Core eDSL, fixed-point units, arena-backed `Copy` handles, dual coordinate
//! spaces (`Assembly` vs. `Plate`), provenance tracking, and quantized DST
//! randomness for `fabio`.

pub mod check_spec;
pub mod dfam;
pub mod filament;
pub mod geometry;
pub mod inserts;
pub mod mechanisms;
pub mod printer;
pub mod provenance;
pub mod rand;
pub mod scene;
pub mod units;
pub mod vase;

pub use check_spec::{
    CheckKind, CheckRequest, JointMotion, embedded_inserts_valid, expected_shells, fits_bed,
    keepout_disjoint, max_overhang, min_bed_contact, min_clearance, min_plate_clearance,
    min_wall_thickness, multicolor_valid, no_floating_shells, no_hanging_islands, no_hanging_tips,
    no_sealed_voids, register_checks, retains_keepout, single_shell, swept_clearance,
    swept_prismatic_clearance, swept_revolute_clearance, tip_stability, vase_mode_compatible,
    watertight, within_footprint,
};
pub use dfam::{
    HeatSetInsert, elephants_foot_extrude, heat_set_insert_hole, mouse_ears,
    sacrificial_counterbore, teardrop_hole, teardrop_section,
};
pub use filament::{ColorChange, Filament, flush_inlay};
pub use geometry::{
    Aabb3, Align, Bed, Context, CrossSection, Datum, EvalWarning, FaceCell, FaceDir, FaceRef,
    KeepOut, NodeId, SceneNode, Shape, ShapeRole, Solid, Void, allow_check, chamfered_cuboid,
    circle_section, clear_part_cache, cube, cuboid, cuboid_void, cylinder, cylinder_segments,
    cylinder_tapered, default_clearance, diamond_section, extrude, extrude_options, extrude_void,
    hex_grid_points, hole, hole_segments, keepout_box, manifold_center_of_mass, part,
    part_cache_len, pointed_arch_section, polygon_section, random_part, rect_section,
    regular_polygon_section, revolve, rotate_section, rounded_rect_section, sdf_rounded_rect,
    section_difference, section_intersection, section_offset, section_union, section_with_holes,
    spacer, sphere, square_grid_points, stadium_section, translate_section, with_active_ctx,
    with_active_ctx_mut, with_context,
};
pub use inserts::{
    EmbeddedInsert, InsertKind, InsertReachFace, MagneticPairReport, PauseLayer, Polarity,
    evaluate_magnetic_pair,
};
pub use mechanisms::{
    BayonetLock, BayonetLockSpec, DovetailSlide, DovetailSlideSpec, FilamentPinHingeSpec, GearSpec,
    PipBearing, PipBearingSpec, PipHingeSpec, PipRatchet, PlanetaryGearset, RatchetSpec,
    SnapFitSpec, ThreadSpec, bayonet_lock, dovetail_slide, external_thread, herringbone_gear,
    herringbone_ring_gear, internal_thread_void, involute_gear_section, pip_knuckle_hinge,
    pip_ratchet, pip_roller_bearing, planetary_gearset, snap_fit_hook, spur_gear,
};
pub use printer::{Printer, fdm, with_printer};
pub use provenance::{CallSiteId, ProvenanceTable, SourceSpan, Suppression, format_span_excerpt};
pub use rand::{ChoiceRecord, ChoiceTape};
pub use scene::{
    Assembly, AutoOrient, BuildOutput, CoolingProfile, ModifierSettings, OnBed, PlacedKeepOut,
    PlacedModifier, PlacedSolid, Placement, Plate, RigidTransform, VaseModeConfig, single_part,
};
pub use units::{
    Angle, Area, Circumradius, CountExt, Diameter, DiametralClearance, EdgeLength, Fit, Inradius,
    LayerCount, Length, Midradius, Perimeters, RadialClearance, Radius, UnitExt, Volume,
};
pub use vase::{
    FlutedVaseSpec, RibbedVaseBoxSpec, fluted_vase, loft_radial, loft_sections,
    regular_polygon_ring, ribbed_vase_box, rounded_rect_ring,
};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixed_point_units_avoid_float_drift() {
        let wall = 8 * 0.4.mm();
        assert_eq!(wall, 3.2.mm());
        assert_eq!(wall.um(), 3_200);
        assert_eq!((2.0.mm() + 0.4.mm() + 0.4.mm()).um(), 2_800);
        assert_eq!(1.inches(), 25.4.mm());
        assert_eq!(0.125.inches(), 3.175.mm());

        let p = fdm::default_04mm();
        assert_eq!(4.perimeters().to_length(&p), 1.6.mm());
        assert_eq!(3.layers().to_length(&p), 0.6.mm());

        let bore = 10.mm().dia() + Fit::Slip.diametral_clearance(&p);
        assert_eq!(bore, 10.5.mm().dia());
        let shaft = 5.mm().rad() - Fit::Snug.radial_clearance(&p);
        assert_eq!(shaft, 4.85.mm().rad());

        let r = 10.mm().circumradius();
        assert_eq!(r.to_edge_length(6), 10.mm().edge_length());
        assert!((r.to_inradius(6).as_mm_f64() - 8.660).abs() < 0.01);
        assert!((r.to_inradius(6).to_circumradius(6).as_mm_f64() - 10.0).abs() < 0.01);
    }

    #[test]
    fn provenance_survives_booleans() {
        let out = BuildOutput::eval(vec![], || {
            let base = cuboid(20.mm(), 20.mm(), 10.mm()).named("base");
            let cut = hole(3.mm().rad(), 14.mm()).named("bolt_hole");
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

    #[test]
    fn cached_composite_part_preserves_leaf_provenance_across_evals() {
        clear_part_cache();
        let make = || {
            BuildOutput::eval(vec![], || {
                let p = part("composite_prov_test", 99u64, || {
                    let a = cuboid(20.mm(), 10.mm(), 6.mm()).named("left_wing");
                    let b = cuboid(6.mm(), 10.mm(), 18.mm())
                        .translate(7.mm(), 0.mm(), 6.mm())
                        .named("right_tower");
                    a.union(b)
                });
                BuildOutput::from_plate(Plate::new().place(p, OnBed))
            })
        };
        let _first = make();
        let second = make(); // cache hit in fresh Context
        let mesh = second.plate.combined_manifold().get_mesh_gl64(0);
        let tri_sites = second.provenance.map_mesh_triangles(&mesh, CallSiteId(0));
        let labels: std::collections::HashSet<String> = tri_sites
            .iter()
            .filter_map(|&id| second.provenance.get(id)?.label.clone())
            .collect();
        assert!(
            labels.contains("left_wing") && labels.contains("right_tower"),
            "expected leaf provenance labels to survive cache hit, got {labels:?}"
        );
    }

    #[test]
    fn polygon_section_normalizes_cw_winding_and_rounded_rect_extrudes() {
        let out = BuildOutput::eval(vec![], || {
            // Clockwise square should still extrude to positive volume.
            let cw = polygon_section(&[[0.0, 0.0], [0.0, 10.0], [10.0, 10.0], [10.0, 0.0]]);
            let a = extrude(&cw, 5.mm());
            let rr = rounded_rect_section(20.mm(), 12.mm(), 3.mm(), 6);
            let b = extrude(&rr, 4.mm()).translate(20.mm(), 0.mm(), 0.mm());
            let body = Solid::union_all(&[a, b]);
            assert!(a.volume().as_mm3() > 499.0);
            assert!(b.volume().as_mm3() > 800.0);
            BuildOutput::from_plate(Plate::new().place(body, OnBed))
        });
        assert!(out.plate.combined_manifold().volume() > 1300.0);
    }

    #[test]
    fn perforated_section_with_holes_grids_and_batch_subtract_work() {
        let out = BuildOutput::eval(vec![], || {
            let outer = rounded_rect_section(40.mm(), 30.mm(), 5.mm(), 6);
            let outer_area = outer.area();
            let pts = hex_grid_points(34.mm(), 24.mm(), 4.mm());
            let mut holes = Vec::new();
            let mut hole_area_sum = 0.0;
            for [x, y] in pts {
                if sdf_rounded_rect(x, y, 0.0, 0.0, 40.0, 30.0, 5.0) <= -2.5 {
                    let h = translate_section(
                        &regular_polygon_section(6, 1.0.mm(), 30.deg()),
                        x.mm(),
                        y.mm(),
                    );
                    hole_area_sum += h.area();
                    holes.push(h);
                }
            }
            assert!(holes.len() > 20, "expected dense hex hole grid");
            let plate_sec = section_with_holes(&outer, &holes);
            let plate = extrude(&plate_sec, 2.mm());
            let expected_vol = (outer_area - hole_area_sum) * 2.0;
            assert!(
                (plate.volume().as_mm3() - expected_vol).abs() < 2.0,
                "expected volume ~{expected_vol:.2}, got {:.2}",
                plate.volume().as_mm3()
            );

            // Also test stadium_section + subtract_all.
            let pill = stadium_section(10.mm(), 4.mm(), 8);
            let cut1 = extrude_void(&pill, 4.mm()).translate((-12.0).mm(), 0.mm(), (-1.0).mm());
            let cut2 = extrude_void(&pill, 4.mm()).translate(12.0.mm(), 0.mm(), (-1.0).mm());
            let carved = cuboid(40.mm(), 10.mm(), 2.mm()).subtract_all(&[cut1, cut2]);
            assert!(carved.volume().as_mm3() < 800.0 - 50.0);
            assert!(!square_grid_points(20.mm(), 20.mm(), 4.mm()).is_empty());

            BuildOutput::from_plate(Plate::new().place(plate, OnBed))
        });
        assert_eq!(out.plate.combined_manifold().decompose().len(), 1);
    }

    #[test]
    fn dfam_primitives_and_printer_helpers_work() {
        let p = fdm::default_04mm();
        assert_eq!(p.wall_thickness(4), 1.6.mm());
        assert!(p.compensated_hole_dia(3.0.mm()) > 3.2.mm());
        assert!(p.clearance_hole_dia(3.0.mm()) >= 3.35.mm());
        assert_eq!(3.mm().rad().to_diameter(), 6.mm().dia());
        assert_eq!(6.mm().dia().to_radius(), 3.mm().rad());
        assert_eq!(Radius::from(6.mm().dia()), 3.mm().rad());
        assert_eq!(Diameter::from(3.mm().rad()), 6.mm().dia());

        let out = BuildOutput::eval(vec![], || {
            let block = elephants_foot_extrude(&rect_section(30.mm(), 20.mm()), 14.mm(), 0.35.mm());
            let td = teardrop_hole(6.mm().dia(), 24.mm(), 24).translate(0.mm(), 0.mm(), 7.mm());
            let cb = sacrificial_counterbore(3.2.mm().dia(), 6.0.mm().dia(), 3.2.mm(), 14.mm(), 24)
                .translate((-9).mm(), 0.mm(), 0.mm());
            let ins = heat_set_insert_hole(HeatSetInsert::M3, 1.mm(), 24).translate(
                9.mm(),
                0.mm(),
                14.mm(),
            );
            let ears = mouse_ears(&[[-15.0, -10.0], [15.0, 10.0]], 5.mm().rad(), 0.2.mm());
            let part = block.subtract_all(&[td, cb, ins]).union(ears);
            BuildOutput::from_plate(Plate::new().place(part, OnBed))
        });
        assert!(out.plate.combined_manifold().volume() > 0.0);
    }

    #[test]
    fn auto_orient_flips_inverted_t_bracket() {
        let out = BuildOutput::eval(vec![], || {
            let stem = cuboid(8.mm(), 8.mm(), 20.mm()).translate(0.mm(), 0.mm(), 10.mm());
            let top_flange = cuboid(40.mm(), 30.mm(), 4.mm()).translate(0.mm(), 0.mm(), 22.mm());
            let t_bracket = stem.union(top_flange).named("t_bracket");
            let boss_mod = cuboid(12.mm(), 12.mm(), 8.mm())
                .translate(0.mm(), 0.mm(), 20.mm())
                .named("boss_mod");
            let plate = Plate::new()
                .place(t_bracket, Placement::AutoOrient(AutoOrient::default()))
                .add_modifier_for_last(boss_mod, ModifierSettings::solid_reinforcement());
            BuildOutput::from_plate(plate)
        });
        let xf = out.plate.items[0].transform;
        assert!(
            (xf.rotate_deg[0].abs() - 180.0).abs() < 1.0
                || (xf.rotate_deg[1].abs() - 180.0).abs() < 1.0,
            "AutoOrient should flip inverted T-bracket onto its wide flange, got rot={:?}",
            xf.rotate_deg
        );
        assert_eq!(out.plate.modifiers.len(), 1);
        assert_eq!(out.plate.modifiers[0].transform, xf);
    }
}
