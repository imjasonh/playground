//! Tier-1 FDM invariant checks, `parry3d-f64` spatial queries, `ChoiceTape`
//! parallel DST engine, and structured inspection reports.

pub mod checks;
pub mod dst;
pub mod inspect;
pub mod supports;

pub use checks::{
    CheckOutcome, CheckStatus, CustomValidator, VerifyReport, check_cooling_profile,
    check_embedded_inserts, check_expected_shells, check_fits_bed, check_keepout_disjoint,
    check_max_overhang, check_min_bed_contact, check_min_clearance, check_min_wall_thickness,
    check_modifier_volumes, check_multicolor_plate, check_no_floating_shells,
    check_no_hanging_islands, check_no_hanging_tips, check_no_sealed_voids, check_single_shell,
    check_slicer_modifier_settings, check_watertight, check_within_footprint, verify_build,
    verify_build_with_custom,
};
pub use dst::{DstFailure, DstMode, DstReport, verify_procedural, verify_procedural_with_extra};
pub use inspect::{
    FilamentUsage, InspectReport, PairwiseDistance, PartSummary, PrintEstimate,
    PrintEstimateConfig, SliceSummary, estimate_print, inspect_build, inspect_build_filtered,
    measure_pairwise_distance,
};
pub use supports::{
    SupportConfig, SupportPoint, SupportReason, SupportResult, SupportStats, SupportStyle,
    generate_supports,
};

#[cfg(test)]
mod tests {
    use super::*;
    use fabio_core::{
        Align, Assembly, Bed, BuildOutput, OnBed, Placement, Plate, RigidTransform, Shape, UnitExt,
        check, cuboid, cuboid_void, cylinder_tapered, expected_shells, extrude_void, fdm,
        keepout_box, keepout_disjoint, max_overhang, min_clearance, min_wall_thickness,
        no_floating_shells, no_hanging_islands, no_hanging_tips, no_sealed_voids, rand,
        random_part, single_shell, stadium_section, watertight, within_footprint,
    };

    /// Golden fixture 1: detached floating shell fails `no_floating_shells`.
    #[test]
    fn golden_floating_shell_fails() {
        let out = BuildOutput::eval(vec![], || {
            let base = cuboid(20.mm(), 20.mm(), 4.mm()).align(Align::Bottom, Bed::z0());
            let floater = cuboid(6.mm(), 6.mm(), 4.mm()).align(Align::Bottom, 15.mm());
            let body = base.union(floater);
            check!(body, [no_floating_shells()]);
            BuildOutput::from_plate(
                Plate::new().place(body, Placement::Exact(RigidTransform::IDENTITY)),
            )
        });
        let rep = verify_build(&out, &fdm::default_04mm());
        assert!(!rep.passed);
        assert!(
            rep.outcomes
                .iter()
                .any(|o| o.check_name == "no_floating_shells" && o.is_fail())
        );
    }

    /// Golden fixture 2: mid-air hanging arch keystone fails `no_hanging_islands`.
    #[test]
    fn golden_hanging_island_fails() {
        let out = BuildOutput::eval(vec![], || {
            let base = cuboid(40.mm(), 10.mm(), 4.mm()).align(Align::Bottom, Bed::z0());
            let keystone = cuboid(6.mm(), 6.mm(), 4.mm()).align(Align::Bottom, 12.mm());
            let body = base.union(keystone);
            check!(body, [no_hanging_islands()]);
            BuildOutput::from_plate(
                Plate::new().place(body, Placement::Exact(RigidTransform::IDENTITY)),
            )
        });
        let rep = verify_build(&out, &fdm::default_04mm());
        assert!(!rep.passed);
        assert!(
            rep.outcomes
                .iter()
                .any(|o| o.check_name == "no_hanging_islands" && o.is_fail())
        );
    }

    /// Golden fixture 3: 90° lip fails `max_overhang(45.deg())`.
    #[test]
    fn golden_overhang_lip_fails() {
        let out = BuildOutput::eval(vec![], || {
            let stem = cuboid(10.mm(), 10.mm(), 12.mm()).align(Align::Bottom, Bed::z0());
            let lip = cuboid(30.mm(), 10.mm(), 4.mm())
                .align(Align::Bottom, 12.mm())
                .named("overhang_lip");
            let body = stem.union(lip);
            check!(body, [max_overhang(45.deg())]);
            BuildOutput::from_plate(Plate::new().place(body, OnBed))
        });
        let rep = verify_build(&out, &fdm::default_04mm());
        assert!(!rep.passed);
        let ov = rep
            .outcomes
            .iter()
            .find(|o| o.check_name == "max_overhang")
            .unwrap();
        assert!(ov.is_fail());
        assert!(!ov.failing_tris.is_empty());
        assert!(ov.margin < 0.0);
    }

    /// Golden fixture 4: colliding `KeepOut` fails `keepout_disjoint`.
    #[test]
    fn golden_keepout_collision_fails() {
        let out = BuildOutput::eval(vec![], || {
            let wall = cuboid(20.mm(), 20.mm(), 10.mm()).named("wall");
            let pcb = keepout_box(10.mm(), 10.mm(), 4.mm()).named("pcb_keepout");
            let asm = Assembly::new()
                .add_solid(wall, RigidTransform::IDENTITY)
                .add_keepout(pcb, RigidTransform::IDENTITY);
            check!(wall, [keepout_disjoint()]);
            BuildOutput::new(asm, Plate::new().place(wall, OnBed))
        });
        let rep = verify_build(&out, &fdm::default_04mm());
        assert!(!rep.passed);
        assert!(
            rep.outcomes
                .iter()
                .any(|o| o.check_name == "keepout_disjoint" && o.is_fail())
        );
    }

    /// Golden fixture 5: thin 0.3 mm wall fails `min_wall_thickness(0.8.mm())`.
    #[test]
    fn golden_thin_wall_fails() {
        let out = BuildOutput::eval(vec![], || {
            let fin = cuboid(20.mm(), 0.3.mm(), 15.mm()).named("thin_fin");
            check!(fin, [min_wall_thickness(0.8.mm())]);
            BuildOutput::from_plate(Plate::new().place(fin, OnBed))
        });
        let rep = verify_build(&out, &fdm::default_04mm());
        assert!(!rep.passed);
        let w = rep
            .outcomes
            .iter()
            .find(|o| o.check_name == "min_wall_thickness")
            .unwrap();
        assert!(w.is_fail());
        assert!(w.margin < 0.0);
    }

    #[test]
    fn dst_catches_single_state_failure() {
        let rep = verify_procedural(
            || {
                random_part("test_dst", || {
                    let h = rand::int("h", 4..=7);
                    let w = rand::int("w", 10..=12);
                    let base = cuboid(w.mm(), 10.mm(), h.mm()).align(Align::Bottom, Bed::z0());
                    // Inject a single-state failure when h == 7 && w == 12.
                    let body = if h == 7 && w == 12 {
                        let extra = cuboid(4.mm(), 4.mm(), 4.mm()).align(Align::Bottom, 20.mm());
                        base.union(extra)
                    } else {
                        base
                    };
                    check!(body, [single_shell()]);
                    BuildOutput::from_plate(Plate::new().place(body, OnBed))
                })
            },
            &fdm::default_04mm(),
            100,
            false,
        );
        assert!(!rep.passed);
        assert_eq!(rep.mode, DstMode::Exhaustive);
        let fail = rep
            .first_failure
            .expect("should report failing choice tuple");
        assert!(fail.labels.iter().any(|l| l == "h=7"));
        assert!(fail.labels.iter().any(|l| l == "w=12"));
    }

    #[test]
    fn single_floating_shell_fails_no_hanging_islands() {
        let out = BuildOutput::eval(vec![], || {
            let floater = cuboid(10.mm(), 10.mm(), 5.mm()).align(Align::Bottom, 12.mm());
            check!(floater, [no_hanging_islands()]);
            BuildOutput::from_plate(
                Plate::new().place(floater, Placement::Exact(RigidTransform::IDENTITY)),
            )
        });
        let rep = verify_build(&out, &fdm::default_04mm());
        assert!(!rep.passed);
        assert!(
            rep.outcomes
                .iter()
                .any(|o| o.check_name == "no_hanging_islands" && o.is_fail())
        );
    }

    #[test]
    fn min_clearance_checks_requested_pair_only() {
        let out = BuildOutput::eval(vec![], || {
            let a = cuboid(10.mm(), 10.mm(), 10.mm()).named("a");
            let b = cuboid(10.mm(), 10.mm(), 10.mm())
                .translate(20.mm(), 0.mm(), 0.mm())
                .named("b");
            // Unrelated colliding pair (c, d) should not fail check!(a, [min_clearance(b, ...)]).
            let c = cuboid(10.mm(), 10.mm(), 10.mm())
                .translate(0.mm(), 40.mm(), 0.mm())
                .named("c");
            let d = cuboid(10.mm(), 10.mm(), 10.mm())
                .translate(2.mm(), 40.mm(), 0.mm())
                .named("d");
            let asm = Assembly::new()
                .add_solid(a, RigidTransform::IDENTITY)
                .add_solid(b, RigidTransform::IDENTITY)
                .add_solid(c, RigidTransform::IDENTITY)
                .add_solid(d, RigidTransform::IDENTITY);
            check!(a, [min_clearance(b, 5.mm())]);
            BuildOutput::new(asm, Plate::new().place(a, OnBed))
        });
        let rep = verify_build(&out, &fdm::default_04mm());
        assert!(
            rep.passed,
            "expected targeted clearance check to pass, got {:?}",
            rep.outcomes
        );
    }

    #[test]
    fn dst_explores_conditional_choice_branches_exhaustively() {
        let rep = verify_procedural(
            || {
                random_part("conditional_dst", || {
                    let has_fin = rand::bool("has_fin");
                    let base = cuboid(20.mm(), 20.mm(), 6.mm()).align(Align::Bottom, Bed::z0());
                    let body = if has_fin {
                        // Decision only exists when `has_fin == true` (not seen on default [0] probe!).
                        let n = rand::int("n", 1..=3);
                        if n == 3 {
                            let floater =
                                cuboid(4.mm(), 4.mm(), 4.mm()).align(Align::Bottom, 18.mm());
                            base.union(floater)
                        } else {
                            let fin = cuboid((4 + n * 2).mm(), 4.mm(), 10.mm())
                                .align(Align::Bottom, Bed::z0());
                            base.union(fin)
                        }
                    } else {
                        base
                    };
                    check!(body, [single_shell()]);
                    BuildOutput::from_plate(Plate::new().place(body, OnBed))
                })
            },
            &fdm::default_04mm(),
            100,
            false,
        );
        assert_eq!(rep.mode, DstMode::Exhaustive);
        assert_eq!(rep.states_verified, 4, "1 (false) + 3 (true, n=1..=3)");
        assert!(!rep.passed, "should catch failure on has_fin=true, n=3");
        let fail = rep.first_failure.expect("missing failure");
        assert!(fail.labels.iter().any(|l| l == "has_fin=true"));
        assert!(fail.labels.iter().any(|l| l == "n=3"));
    }

    #[test]
    fn supported_bridge_within_max_bridge_passes_max_overhang() {
        let out = BuildOutput::eval(vec![], || {
            // Two pillars 8 mm apart (< default 12 mm max_bridge) with a flat bridge deck across.
            let left = cuboid(4.mm(), 10.mm(), 12.mm())
                .translate((-6).mm(), 0.mm(), 6.mm())
                .named("left_pillar");
            let right = cuboid(4.mm(), 10.mm(), 12.mm())
                .translate(6.mm(), 0.mm(), 6.mm())
                .named("right_pillar");
            let deck = cuboid(16.mm(), 10.mm(), 3.mm())
                .align(Align::Bottom, 12.mm())
                .named("bridge_deck");
            let body = left.union(right).union(deck);
            check!(body, [max_overhang(45.deg())]);
            BuildOutput::from_plate(Plate::new().place(body, OnBed))
        });
        let rep = verify_build(&out, &fdm::default_04mm());
        assert!(
            rep.passed,
            "supported 8mm bridge should pass max_overhang, got {:?}",
            rep.outcomes
        );
    }

    #[test]
    fn oversized_part_fails_fits_bed_check() {
        let out = BuildOutput::eval(vec![], || {
            let huge = cuboid(300.mm(), 40.mm(), 10.mm()).named("oversized_bar");
            check!(huge, [single_shell()]);
            BuildOutput::from_plate(Plate::new().place(huge, OnBed))
        });
        let rep = verify_build(&out, &fdm::default_04mm());
        assert!(!rep.passed);
        let fb = rep
            .outcomes
            .iter()
            .find(|o| o.check_name == "fits_bed")
            .expect("fits_bed should run automatically");
        assert!(fb.is_fail());
        assert!(fb.margin < -49.0);
    }

    #[test]
    fn per_part_single_shell_check_targets_own_solid_on_multi_part_plate() {
        let out = BuildOutput::eval(vec![], || {
            let a = cuboid(12.mm(), 12.mm(), 6.mm()).named("part_a");
            let b = cuboid(12.mm(), 12.mm(), 6.mm()).named("part_b");
            check!(a, [single_shell()]);
            let plate = Plate::new()
                .place(a, OnBed)
                .place(b, Placement::RightOf { gap: 5.mm() });
            BuildOutput::from_plate(plate)
        });
        let rep = verify_build(&out, &fdm::default_04mm());
        assert!(
            rep.passed,
            "single_shell on part_a should target part_a alone, got {:?}",
            rep.outcomes
        );
    }

    #[test]
    fn inspect_computes_true_volumetric_com_and_pairwise_distance() {
        let out = BuildOutput::eval(vec![], || {
            // Heavy left block (x in [-20, 0]) + tiny right block (x in [0, 20]):
            // AABB center is x=0, but volumetric CoM must be strictly negative!
            let heavy = cuboid(20.mm(), 20.mm(), 20.mm())
                .translate((-10).mm(), 0.mm(), 10.mm())
                .named("heavy");
            let light = cuboid(20.mm(), 2.mm(), 2.mm())
                .translate(10.mm(), 0.mm(), 1.mm())
                .named("light");
            let body = heavy.union(light).named("lopsided");
            let sep = cuboid(10.mm(), 10.mm(), 10.mm())
                .translate(30.mm(), 0.mm(), 5.mm())
                .named("neighbor");
            let asm = Assembly::new()
                .add_solid(body, RigidTransform::IDENTITY)
                .add_solid(sep, RigidTransform::IDENTITY);
            let plate = Plate::new().place(body, OnBed).place(sep, OnBed);
            BuildOutput::new(asm, plate)
        });
        let rep = inspect_build_filtered(
            &out,
            Some("lopsided"),
            Some(1.0),
            Some(("lopsided", "neighbor")),
        );
        assert!(
            rep.center_of_mass_mm[0] < -5.0,
            "volumetric CoM should skew toward heavy block, got {:?}",
            rep.center_of_mass_mm
        );
        let pd = rep.pairwise_distance.expect("pairwise distance expected");
        assert!(
            (pd.distance_mm - 5.0).abs() < 1e-2,
            "expected 5.0 mm gap between x=20 and x=25, got {}",
            pd.distance_mm
        );
    }

    #[test]
    fn sealed_internal_void_fails_no_sealed_voids() {
        let out = BuildOutput::eval(vec![], || {
            let block = cuboid(20.mm(), 20.mm(), 20.mm())
                .align(Align::Bottom, Bed::z0())
                .named("hollow_block");
            let pocket = cuboid_void(6.mm(), 6.mm(), 6.mm())
                .translate(0.mm(), 0.mm(), 10.mm())
                .named("trapped_air");
            let body = block.subtract(pocket);
            check!(body, [no_sealed_voids(0.5.mm3())]);
            BuildOutput::from_plate(Plate::new().place(body, OnBed))
        });
        let rep = verify_build(&out, &fdm::default_04mm());
        assert!(!rep.passed, "expected sealed 216 mm³ void to fail");
        assert!(
            rep.outcomes
                .iter()
                .any(|o| o.check_name == "no_sealed_voids" && o.is_fail())
        );
    }

    #[test]
    fn downward_stalactite_cone_fails_no_hanging_tips() {
        let out = BuildOutput::eval(vec![], || {
            let pillar = cuboid(10.mm(), 10.mm(), 20.mm())
                .align(Align::Bottom, Bed::z0())
                .named("pillar");
            let arm = cuboid(20.mm(), 8.mm(), 4.mm())
                .translate(10.mm(), 0.mm(), 18.mm())
                .named("arm");
            // Downward-pointing cone tip hanging in mid-air at z=10mm.
            let stalactite = cylinder_tapered(0.0.mm().rad(), 3.mm().rad(), 6.mm(), 8)
                .translate(15.mm(), 0.mm(), 13.mm())
                .named("stalactite");
            let body = pillar.union(arm).union(stalactite);
            check!(body, [no_hanging_tips()]);
            BuildOutput::from_plate(Plate::new().place(body, OnBed))
        });
        let rep = verify_build(&out, &fdm::default_04mm());
        assert!(
            !rep.passed,
            "expected downward cone tip to fail no_hanging_tips"
        );
        assert!(
            rep.outcomes
                .iter()
                .any(|o| o.check_name == "no_hanging_tips" && o.is_fail())
        );
    }

    #[test]
    fn footprint_escape_fails_within_footprint() {
        let footprint = vec![[0.0, 0.0], [100.0, 0.0], [100.0, 60.0], [0.0, 60.0]];
        let out = BuildOutput::eval(vec![], || {
            // Sits at x in [5, 25] -> only 5 mm from left edge, violating 12.7 mm rule.
            let wall = cuboid(20.mm(), 20.mm(), 20.mm())
                .translate(15.mm(), 30.mm(), 10.mm())
                .named("ruin_wall");
            let asm = Assembly::new().add_solid(wall, RigidTransform::IDENTITY);
            let plate = Plate::new().place(wall, OnBed);
            check!(wall, [within_footprint(footprint.clone(), 12.7.mm())]);
            BuildOutput::new(asm, plate)
        });
        let rep = verify_build(&out, &fdm::default_04mm());
        assert!(
            !rep.passed,
            "expected 5 mm edge clearance to fail 12.7 mm footprint rule"
        );
        let fp = rep
            .outcomes
            .iter()
            .find(|o| o.check_name == "within_footprint")
            .unwrap();
        assert!(fp.is_fail());
        assert!((fp.margin - (5.0 - 12.7)).abs() < 0.05);
    }

    #[test]
    fn two_part_plate_passes_expected_shells_and_watertight() {
        let out = BuildOutput::eval(vec![], || {
            let a = cuboid(16.mm(), 16.mm(), 8.mm())
                .align(Align::Bottom, Bed::z0())
                .named("piece_a");
            let b = cuboid(16.mm(), 16.mm(), 8.mm())
                .translate(30.mm(), 0.mm(), 0.mm())
                .align(Align::Bottom, Bed::z0())
                .named("piece_b");
            check!(a, [watertight(), expected_shells(2), no_floating_shells()]);
            let plate = Plate::new()
                .place(a, Placement::Exact(RigidTransform::IDENTITY))
                .place(b, Placement::Exact(RigidTransform::IDENTITY));
            BuildOutput::new(Assembly::new(), plate)
        });
        let rep = verify_build(&out, &fdm::default_04mm());
        assert!(
            rep.passed,
            "expected 2-part watertight plate to pass: {:?}",
            rep.outcomes
        );
    }

    #[test]
    fn pill_cutout_within_max_bridge_passes_while_wide_slot_fails() {
        let make_wall_with_slot = |slot_w: f64| {
            BuildOutput::eval(vec![], || {
                let wall = cuboid(40.mm(), 3.mm(), 14.mm())
                    .align(Align::Bottom, Bed::z0())
                    .named("side_wall");
                let slot = extrude_void(&stadium_section(slot_w.mm(), 4.mm(), 6), 8.mm())
                    .translate(0.mm(), 0.mm(), (-4.0).mm())
                    .rotate(90.deg(), 0.deg(), 0.deg())
                    .translate(0.mm(), 0.mm(), 7.mm())
                    .named("pill_slot");
                let body = wall.subtract(slot);
                check!(body, [max_overhang(45.deg())]);
                BuildOutput::from_plate(Plate::new().place(body, OnBed))
            })
        };
        let p = fdm::default_04mm(); // max_bridge = 15 mm
        let ok = verify_build(&make_wall_with_slot(13.2), &p);
        assert!(
            ok.passed,
            "13.2 mm pill slot should pass 15 mm bridge limit: {:?}",
            ok.outcomes
        );
        let too_wide = verify_build(&make_wall_with_slot(22.0), &p);
        assert!(
            !too_wide.passed,
            "22 mm pill slot should fail 15 mm bridge limit"
        );
    }

    #[test]
    fn concave_valley_passes_no_hanging_tips_while_stalactite_fails() {
        let p = fdm::default_04mm();

        // A solid block with a V-shaped concave bowl carved into its top face creates a
        // vertex whose Z is strictly below all of its graph neighbors — yet it is solid
        // underneath (upward-facing area-weighted normal), NOT a hanging stalactite!
        let concave_bowl = BuildOutput::eval(vec![], || {
            let base = cuboid(24.mm(), 24.mm(), 14.mm()).align(Align::Bottom, Bed::z0());
            let notch = fabio_core::cylinder_tapered(0.mm().rad(), 8.mm().rad(), 8.mm(), 4)
                .align(Align::Bottom, Bed::z0())
                .translate(0.mm(), 0.mm(), 7.mm());
            let body = base.subtract(notch);
            check!(body, [no_hanging_tips()]);
            BuildOutput::from_plate(Plate::new().place(body, OnBed))
        });
        let bowl_rep = verify_build(&concave_bowl, &p);
        assert!(
            bowl_rep.passed,
            "concave valley on solid stone should not trigger no_hanging_tips: {:?}",
            bowl_rep.outcomes
        );

        // Conversely, an inverted pyramid hanging off a cantilevered arm has a true
        // downward-pointing stalactite vertex with negative Z normal and MUST fail.
        let stalactite = BuildOutput::eval(vec![], || {
            let post = cuboid(10.mm(), 10.mm(), 24.mm())
                .align(Align::Bottom, Bed::z0())
                .translate((-12).mm(), 0.mm(), 0.mm());
            let arm = cuboid(24.mm(), 10.mm(), 4.mm())
                .align(Align::Bottom, Bed::z0())
                .translate(0.mm(), 0.mm(), 20.mm());
            let tip = fabio_core::cylinder_tapered(0.mm().rad(), 4.mm().rad(), 8.mm(), 4)
                .align(Align::Bottom, Bed::z0())
                .translate(8.mm(), 0.mm(), 13.mm());
            let body = fabio_core::Solid::union_all(&[post, arm, tip]);
            check!(body, [no_hanging_tips()]);
            BuildOutput::from_plate(Plate::new().place(body, OnBed))
        });
        let tip_rep = verify_build(&stalactite, &p);
        assert!(
            !tip_rep.passed,
            "downward stalactite tip must fail no_hanging_tips"
        );
    }

    #[test]
    fn tip_stability_detects_top_heavy_cantilever() {
        let p = fdm::default_04mm();
        // Wide stable base passes fabio_core::tip_stability(2.mm()).
        let stable = BuildOutput::eval(vec![], || {
            let b = cuboid(30.mm(), 30.mm(), 20.mm());
            check!(b, [fabio_core::tip_stability(2.mm())]);
            BuildOutput::from_plate(Plate::new().place(b, OnBed))
        });
        assert!(
            verify_build(&stable, &p).passed,
            "stable block should pass tip_stability"
        );

        // Narrow foot with a heavy cantilevered upper block whose CoM overhangs past the foot!
        let unstable = BuildOutput::eval(vec![], || {
            let foot = cuboid(6.mm(), 10.mm(), 10.mm()).translate(0.mm(), 0.mm(), 5.mm());
            let overhang_mass =
                cuboid(36.mm(), 10.mm(), 12.mm()).translate(15.mm(), 0.mm(), 16.mm());
            let body = foot.union(overhang_mass);
            check!(body, [fabio_core::tip_stability(1.mm())]);
            BuildOutput::from_plate(Plate::new().place(body, OnBed))
        });
        let rep = verify_build(&unstable, &p);
        assert!(
            !rep.passed,
            "top-heavy cantilever whose CoM overhangs outside its foot must fail tip_stability"
        );
    }

    #[test]
    fn teardrop_hole_and_sacrificial_counterbore_pass_overhang_check() {
        let p = fdm::default_04mm();
        let out = BuildOutput::eval(vec![], || {
            let block = fabio_core::elephants_foot_extrude(
                &fabio_core::rect_section(30.mm(), 16.mm()),
                18.mm(),
                0.3.mm(),
            );
            let td = fabio_core::teardrop_hole(6.mm().dia(), 20.mm(), 24).translate(
                (-6).mm(),
                0.mm(),
                9.mm(),
            );
            let cb = fabio_core::sacrificial_counterbore(
                3.2.mm().dia(),
                6.0.mm().dia(),
                4.mm(),
                18.mm(),
                24,
            )
            .translate(7.mm(), 0.mm(), 0.mm());
            let body = block.subtract_all(&[td, cb]);
            check!(
                body,
                [
                    watertight(),
                    single_shell(),
                    max_overhang(48.deg()),
                    fabio_core::tip_stability(2.mm())
                ]
            );
            BuildOutput::from_plate(Plate::new().place(body, OnBed))
        });
        let rep = verify_build(&out, &p);
        assert!(
            rep.passed,
            "teardrop hole + sacrificial counterbore + elephant's foot chamfer should pass all FDM checks: {:?}",
            rep.outcomes
        );
    }

    #[test]
    fn native_supports_skip_self_supporting_cube_and_bridge_arch() {
        let p = fdm::default_04mm();
        let _ = BuildOutput::eval(vec![], || {
            let cube = cuboid(24.mm(), 24.mm(), 24.mm()).align(Align::Bottom, Bed::z0());
            let res = generate_supports(cube, &p, &SupportConfig::pla_04mm());
            assert!(res.supports.is_none() && res.touchpoints.is_empty());

            // 10 mm bridge arch (< 12 mm max_bridge) -> 0 supports
            let lp = cuboid(8.mm(), 14.mm(), 18.mm())
                .align(Align::Bottom, Bed::z0())
                .translate((-9).mm(), 0.mm(), 0.mm());
            let rp = cuboid(8.mm(), 14.mm(), 18.mm())
                .align(Align::Bottom, Bed::z0())
                .translate(9.mm(), 0.mm(), 0.mm());
            let span = cuboid(26.mm(), 14.mm(), 4.mm()).align(Align::Bottom, 18.mm());
            let arch = fabio_core::Solid::union_all(&[lp, rp, span]);
            let arch_res = generate_supports(arch, &p, &SupportConfig::pla_04mm());
            assert_eq!(arch_res.stats.touchpoint_count, 0);

            BuildOutput::from_plate(Plate::new().place(cube, OnBed))
        });
    }

    #[test]
    fn native_supports_organic_tree_merges_trunks_and_stays_watertight() {
        let p = fdm::default_04mm();
        let out = BuildOutput::eval(vec![], || {
            let stem = cuboid(12.mm(), 12.mm(), 26.mm()).align(Align::Bottom, Bed::z0());
            let canopy = cuboid(42.mm(), 42.mm(), 4.mm()).align(Align::Bottom, 26.mm());
            let part = stem.union(canopy);
            let tree = generate_supports(part, &p, &SupportConfig::pla_04mm());
            let pillars = generate_supports(
                part,
                &p,
                &SupportConfig {
                    style: SupportStyle::MinimalPillars,
                    ..SupportConfig::pla_04mm()
                },
            );
            let sup = tree.supports.expect("canopy should generate supports");
            assert!(tree.stats.touchpoint_count >= 4);
            assert!(
                tree.stats.trunk_count < pillars.stats.trunk_count,
                "OrganicTree should merge trunks: tree={} vs pillars={}",
                tree.stats.trunk_count,
                pillars.stats.trunk_count
            );
            assert!(tree.stats.max_branch_angle_deg <= 45.0);
            check!(sup, [watertight()]);
            BuildOutput::from_plate(
                Plate::new()
                    .place(part, Placement::Exact(RigidTransform::IDENTITY))
                    .place(sup, Placement::Exact(RigidTransform::IDENTITY)),
            )
        });
        assert!(verify_build(&out, &p).passed);
    }
}
