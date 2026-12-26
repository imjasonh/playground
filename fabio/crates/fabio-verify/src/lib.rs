//! Tier-1 FDM invariant checks, `parry3d-f64` spatial queries, `ChoiceTape`
//! parallel DST engine, and structured inspection reports.

pub mod checks;
pub mod dst;
pub mod inspect;

pub use checks::{
    CheckOutcome, CheckStatus, CustomValidator, VerifyReport, check_fits_bed,
    check_keepout_disjoint, check_max_overhang, check_min_bed_contact, check_min_clearance,
    check_min_wall_thickness, check_no_floating_shells, check_no_hanging_islands,
    check_single_shell, verify_build, verify_build_with_custom,
};
pub use dst::{DstFailure, DstMode, DstReport, verify_procedural};
pub use inspect::{
    InspectReport, PairwiseDistance, PartSummary, SliceSummary, inspect_build,
    inspect_build_filtered, measure_pairwise_distance,
};

#[cfg(test)]
mod tests {
    use super::*;
    use fabio_core::{
        Align, Assembly, Bed, BuildOutput, OnBed, Placement, Plate, RigidTransform, Shape, UnitExt,
        check, cuboid, fdm, keepout_box, keepout_disjoint, max_overhang, min_clearance,
        min_wall_thickness, no_floating_shells, no_hanging_islands, rand, random_part,
        single_shell,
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
}
