//! Layer A (`kasuari` 3D linear layout) and Layer B (`sketch-solver` 2D nonlinear
//! geometric sketch) constraint solvers with `#[track_caller]` conflict reporting.

pub mod layout;
pub mod sketch;

pub use layout::{Axis, ConflictRule, LayoutBox, LayoutConflict, LayoutSolution, LayoutSolver};
pub use sketch::{Sketch2d, SketchRuleSpan, SketchSolution};
pub use sketch_solver::{Along, Constraint, EntityId, Pair, Status};

#[cfg(test)]
mod tests {
    use super::*;
    use fabio_core::UnitExt;

    #[test]
    fn layout_solver_places_pcb_inside_enclosure() {
        let mut layout = LayoutSolver::new();
        let enclosure = layout.add_box("enclosure", Some([80.mm(), 50.mm(), 20.mm()]));
        let pcb = layout.add_box("pcb", Some([60.mm(), 30.mm(), 1.6.mm()]));
        layout.fix_min(enclosure, Axis::X, 0.mm());
        layout.fix_min(enclosure, Axis::Y, 0.mm());
        layout.fix_min(enclosure, Axis::Z, 0.mm());
        layout.require_inside(pcb, enclosure, 4.mm());

        let sol = layout.solve().expect("layout should be satisfiable");
        let eb = sol.boxes["enclosure"];
        let pb = sol.boxes["pcb"];
        assert!(pb.min[0] >= eb.min[0] + 4.0 - 1e-6);
        assert!(pb.max[0] <= eb.max[0] - 4.0 + 1e-6);
        assert!(pb.min[2] >= eb.min[2] + 4.0 - 1e-6);
    }

    #[test]
    fn layout_solver_isolates_minimal_conflicting_core() {
        let mut layout = LayoutSolver::new();
        let lid = layout.add_box("lid", None);
        layout.fix_min(lid, Axis::Z, 0.mm());
        layout.require_min_extent(lid, Axis::Z, 12.mm());
        layout.require_max_extent(lid, Axis::Z, 8.mm());

        let err = layout
            .solve()
            .expect_err("conflicting height bounds must fail");
        assert!(
            err.core.len() >= 2,
            "expected at least 2 conflicting rules, got {:?}",
            err.core
        );
        let text = err.to_string();
        assert!(text.contains("12.00 mm") && text.contains("8.00 mm"));
    }

    #[test]
    fn sketch_solver_solves_right_triangle_to_cross_section() {
        let mut s = Sketch2d::new();
        let o = s.point(Some([0.mm(), 0.mm()])).unwrap();
        let a = s.point(Some([38.mm(), 1.mm()])).unwrap();
        let b = s.point(Some([39.mm(), 28.mm()])).unwrap();
        let base = s.line(o, a).unwrap();
        let side = s.line(a, b).unwrap();
        s.fix(o).unwrap();
        s.horizontal(base).unwrap();
        s.vertical(side).unwrap();
        s.length(base, 40.mm()).unwrap();
        s.distance(a, b, 30.mm(), Along::Y).unwrap();

        let sol = s.solve();
        assert_eq!(sol.status, "solved");
        assert_eq!(sol.dof, 0);
        let cs = sol.to_cross_section(&[0, 1, 2]);
        assert!((cs.area() - 600.0).abs() < 1e-3);
    }

    #[test]
    fn layout_solver_reports_unconstrained_axes() {
        let mut layout = LayoutSolver::new();
        let b = layout.add_box("floating", None);
        layout.fix_min(b, Axis::Z, 0.mm());
        let sol = layout.solve().expect("should solve");
        assert!(
            sol.free_warnings
                .iter()
                .any(|w| w.contains("floating.x_min")),
            "expected unconstrained warning for floating.x_min, got {:?}",
            sol.free_warnings
        );
    }

    #[test]
    fn layout_solver_ignores_duplicate_constraint() {
        let mut layout = LayoutSolver::new();
        let b = layout.add_box("dup", Some([10.mm(), 10.mm(), 10.mm()]));
        layout.fix_min(b, Axis::Z, 0.mm());
        layout.fix_min(b, Axis::Z, 0.mm());
        let sol = layout
            .solve()
            .expect("duplicate constraint should not conflict");
        assert!((sol.boxes["dup"].min[2] - 0.0).abs() < 1e-6);
    }

    #[test]
    fn layout_solver_detects_floating_fixed_size_box_and_centers_boxes() {
        let mut layout = LayoutSolver::new();
        let outer = layout.add_box("outer", Some([80.mm(), 40.mm(), 20.mm()]));
        let inner = layout.add_box("inner", Some([20.mm(), 10.mm(), 10.mm()]));
        layout.fix_min(outer, Axis::X, 0.mm());
        layout.fix_min(outer, Axis::Y, 0.mm());
        layout.fix_min(outer, Axis::Z, 0.mm());
        layout.require_centered_on(inner, outer, Axis::X);
        layout.require_centered_on(inner, outer, Axis::Y);
        // Intentionally leave `inner` floating along Z.
        let sol = layout.solve().expect("should solve");
        let ib = sol.boxes["inner"];
        assert!((ib.min[0] - 30.0).abs() < 1e-6);
        assert!((ib.max[0] - 50.0).abs() < 1e-6);
        assert!(
            sol.free_warnings.iter().any(|w| w.contains("inner.z_min")),
            "expected free warning on inner.z_min, got {:?}",
            sol.free_warnings
        );
        assert!(
            !sol.free_warnings.iter().any(|w| w.contains("inner.x_min")),
            "inner.x_min should be fully constrained, got {:?}",
            sol.free_warnings
        );
    }
}
