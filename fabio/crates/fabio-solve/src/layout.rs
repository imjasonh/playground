//! Layer A: 3D axis-aligned linear layout and clearance solver backed by `kasuari`.
//!
//! Captures `#[track_caller]` provenance for every rule and isolates minimal
//! unsatisfiable cores on conflict via greedy deletion filtering.

use fabio_core::{Aabb3, Length};
use kasuari::WeightedRelation::{EQ, GE, LE};
use kasuari::{AddConstraintError, Constraint, Expression, Solver, Strength, Variable};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::panic::Location;

/// Axis selector for 3D layout constraints.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Axis {
    X,
    Y,
    Z,
}

/// Six linear variables bounding one axis-aligned box in millimeters.
#[derive(Clone, Copy, Debug)]
pub struct LayoutBox {
    pub id: usize,
    pub x_min: Variable,
    pub x_max: Variable,
    pub y_min: Variable,
    pub y_max: Variable,
    pub z_min: Variable,
    pub z_max: Variable,
}

impl LayoutBox {
    pub fn min_var(&self, axis: Axis) -> Variable {
        match axis {
            Axis::X => self.x_min,
            Axis::Y => self.y_min,
            Axis::Z => self.z_min,
        }
    }

    pub fn max_var(&self, axis: Axis) -> Variable {
        match axis {
            Axis::X => self.x_max,
            Axis::Y => self.y_max,
            Axis::Z => self.z_max,
        }
    }
}

/// Recorded source rule for diagnostics and minimal unsatisfiable core extraction.
#[derive(Clone, Debug)]
struct TrackedRule {
    constraint: Constraint,
    label: String,
    file: String,
    line: u32,
    column: u32,
    required: bool,
}

/// A single rule participating in an unsatisfiable conflict core.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConflictRule {
    pub label: String,
    pub file: String,
    pub line: u32,
    pub column: u32,
}

impl ConflictRule {
    pub fn display_loc(&self) -> String {
        format!("{}:{}:{}", self.file, self.line, self.column)
    }
}

/// Conflict report returned when hard layout rules cannot be jointly satisfied.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize, thiserror::Error)]
#[error("layout solver conflict involving {} rule(s): {}", core.len(), format_core(core))]
pub struct LayoutConflict {
    pub core: Vec<ConflictRule>,
}

impl LayoutConflict {
    /// Renders a multi-span compiler-style diagnostic citing all conflicting
    /// layout rules with source excerpts when available on disk.
    pub fn format_diagnostic(&self) -> String {
        let mut out = format!(
            "error[LAYOUT]: conflicting layout constraints ({} rule(s) in minimal core)\n",
            self.core.len()
        );
        for rule in &self.core {
            out.push_str(&fabio_core::format_span_excerpt(
                &rule.file,
                rule.line,
                rule.column,
                &rule.label,
            ));
            out.push('\n');
        }
        out
    }
}

fn format_core(core: &[ConflictRule]) -> String {
    core.iter()
        .map(|r| format!("{} ({})", r.label, r.display_loc()))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Solved layout snapshot containing concrete millimeter bounds and any
/// under-constrained warnings.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LayoutSolution {
    pub boxes: HashMap<String, Aabb3>,
    pub free_warnings: Vec<String>,
}

/// 3D axis-aligned linear layout builder backed by `kasuari`.
pub struct LayoutSolver {
    names: Vec<String>,
    boxes: Vec<LayoutBox>,
    rules: Vec<TrackedRule>,
    constrained_vars: std::collections::HashSet<Variable>,
}

impl Default for LayoutSolver {
    fn default() -> Self {
        Self::new()
    }
}

impl LayoutSolver {
    pub fn new() -> Self {
        Self {
            names: Vec::new(),
            boxes: Vec::new(),
            rules: Vec::new(),
            constrained_vars: std::collections::HashSet::new(),
        }
    }

    /// Registers a named 3D layout box, optionally fixing its dimensions.
    #[track_caller]
    pub fn add_box(&mut self, name: impl Into<String>, size: Option<[Length; 3]>) -> LayoutBox {
        let name = name.into();
        let id = self.boxes.len();
        let b = LayoutBox {
            id,
            x_min: Variable::new(),
            x_max: Variable::new(),
            y_min: Variable::new(),
            y_max: Variable::new(),
            z_min: Variable::new(),
            z_max: Variable::new(),
        };
        self.names.push(name.clone());
        self.boxes.push(b);

        // Enforce non-negative extents on every box (without marking the axes
        // as user-constrained for under-constrained DOF warnings).
        self.push_implicit_rule(
            (b.x_max - b.x_min) | GE(Strength::REQUIRED) | 0.0,
            format!("{name}.width >= 0"),
            Location::caller(),
        );
        self.push_implicit_rule(
            (b.y_max - b.y_min) | GE(Strength::REQUIRED) | 0.0,
            format!("{name}.depth >= 0"),
            Location::caller(),
        );
        self.push_implicit_rule(
            (b.z_max - b.z_min) | GE(Strength::REQUIRED) | 0.0,
            format!("{name}.height >= 0"),
            Location::caller(),
        );

        if let Some([sx, sy, sz]) = size {
            let loc = Location::caller();
            self.push_rule(
                (b.x_max - b.x_min) | EQ(Strength::REQUIRED) | sx.as_mm_f64(),
                format!("{name}.width == {:.2} mm", sx.as_mm_f64()),
                true,
                loc,
            );
            self.push_rule(
                (b.y_max - b.y_min) | EQ(Strength::REQUIRED) | sy.as_mm_f64(),
                format!("{name}.depth == {:.2} mm", sy.as_mm_f64()),
                true,
                loc,
            );
            self.push_rule(
                (b.z_max - b.z_min) | EQ(Strength::REQUIRED) | sz.as_mm_f64(),
                format!("{name}.height == {:.2} mm", sz.as_mm_f64()),
                true,
                loc,
            );
        }

        b
    }

    /// Adds a hard (`REQUIRED`) raw kasuari constraint with caller attribution.
    #[track_caller]
    pub fn require(&mut self, constraint: Constraint, label: impl Into<String>) {
        self.push_rule(constraint, label.into(), true, Location::caller());
    }

    /// Adds a soft (`WEAK`) preference constraint with caller attribution.
    #[track_caller]
    pub fn prefer(&mut self, constraint: Constraint, label: impl Into<String>) {
        self.push_rule(constraint, label.into(), false, Location::caller());
    }

    /// Constrains `b`'s minimum coordinate along `axis` to equal `value`.
    #[track_caller]
    pub fn fix_min(&mut self, b: LayoutBox, axis: Axis, value: Length) {
        let name = self.names[b.id].clone();
        self.push_rule(
            b.min_var(axis) | EQ(Strength::REQUIRED) | value.as_mm_f64(),
            format!("{name}.{axis:?}_min == {:.2} mm", value.as_mm_f64()),
            true,
            Location::caller(),
        );
    }

    /// Constrains `b`'s maximum coordinate along `axis` to equal `value`.
    #[track_caller]
    pub fn fix_max(&mut self, b: LayoutBox, axis: Axis, value: Length) {
        let name = self.names[b.id].clone();
        self.push_rule(
            b.max_var(axis) | EQ(Strength::REQUIRED) | value.as_mm_f64(),
            format!("{name}.{axis:?}_max == {:.2} mm", value.as_mm_f64()),
            true,
            Location::caller(),
        );
    }

    /// Constrains `b`'s extent along `axis` to be at least `min_len`.
    #[track_caller]
    pub fn require_min_extent(&mut self, b: LayoutBox, axis: Axis, min_len: Length) {
        let name = self.names[b.id].clone();
        let diff: Expression = b.max_var(axis) - b.min_var(axis);
        self.push_rule(
            diff | GE(Strength::REQUIRED) | min_len.as_mm_f64(),
            format!("{name}.{axis:?}_len >= {:.2} mm", min_len.as_mm_f64()),
            true,
            Location::caller(),
        );
    }

    /// Constrains `b`'s extent along `axis` to be at most `max_len`.
    #[track_caller]
    pub fn require_max_extent(&mut self, b: LayoutBox, axis: Axis, max_len: Length) {
        let name = self.names[b.id].clone();
        let diff: Expression = b.max_var(axis) - b.min_var(axis);
        self.push_rule(
            diff | LE(Strength::REQUIRED) | max_len.as_mm_f64(),
            format!("{name}.{axis:?}_len <= {:.2} mm", max_len.as_mm_f64()),
            true,
            Location::caller(),
        );
    }

    /// Constrains `upper` to sit at least `gap` past `lower` along `axis`.
    #[track_caller]
    pub fn require_min_gap(&mut self, lower: LayoutBox, upper: LayoutBox, axis: Axis, gap: Length) {
        let ln = self.names[lower.id].clone();
        let un = self.names[upper.id].clone();
        let expr: Expression = upper.min_var(axis) - lower.max_var(axis);
        self.push_rule(
            expr | GE(Strength::REQUIRED) | gap.as_mm_f64(),
            format!(
                "{un}.{axis:?}_min >= {ln}.{axis:?}_max + {:.2} mm",
                gap.as_mm_f64()
            ),
            true,
            Location::caller(),
        );
    }

    /// Constrains `inner` to stay completely inside `outer` with at least `margin`
    /// clearance on all six faces.
    #[track_caller]
    pub fn require_inside(&mut self, inner: LayoutBox, outer: LayoutBox, margin: Length) {
        let inn = self.names[inner.id].clone();
        let out = self.names[outer.id].clone();
        let m = margin.as_mm_f64();
        let loc = Location::caller();
        for axis in [Axis::X, Axis::Y, Axis::Z] {
            self.push_rule(
                (inner.min_var(axis) - outer.min_var(axis)) | GE(Strength::REQUIRED) | m,
                format!("{inn}.{axis:?}_min >= {out}.{axis:?}_min + {m:.2} mm"),
                true,
                loc,
            );
            self.push_rule(
                (outer.max_var(axis) - inner.max_var(axis)) | GE(Strength::REQUIRED) | m,
                format!("{out}.{axis:?}_max >= {inn}.{axis:?}_max + {m:.2} mm"),
                true,
                loc,
            );
        }
    }

    /// Constrains `inner` to be centered on `outer` along `axis`.
    #[track_caller]
    pub fn require_centered_on(&mut self, inner: LayoutBox, outer: LayoutBox, axis: Axis) {
        let inn = self.names[inner.id].clone();
        let out = self.names[outer.id].clone();
        let expr: Expression = (inner.min_var(axis) + inner.max_var(axis))
            - (outer.min_var(axis) + outer.max_var(axis));
        self.push_rule(
            expr | EQ(Strength::REQUIRED) | 0.0,
            format!("{inn}.{axis:?}_center == {out}.{axis:?}_center"),
            true,
            Location::caller(),
        );
    }

    fn push_implicit_rule(
        &mut self,
        constraint: Constraint,
        label: String,
        loc: &'static Location<'static>,
    ) {
        self.rules.push(TrackedRule {
            constraint,
            label,
            file: loc.file().to_string(),
            line: loc.line(),
            column: loc.column(),
            required: true,
        });
    }

    fn push_rule(
        &mut self,
        constraint: Constraint,
        label: String,
        required: bool,
        loc: &'static Location<'static>,
    ) {
        for term in constraint.expr().terms.iter() {
            self.constrained_vars.insert(term.variable);
        }
        self.rules.push(TrackedRule {
            constraint,
            label,
            file: loc.file().to_string(),
            line: loc.line(),
            column: loc.column(),
            required,
        });
    }

    /// Probes whether `var` has a genuine unconstrained degree of freedom by
    /// adding a temporary `WEAK` target at `+10_000` vs `-10_000` on top of all
    /// active rules. Returns `true` if the solved value shifts by `> 1e-3 mm`.
    fn is_variable_free(&self, var: Variable) -> bool {
        let probe = |target: f64| -> f64 {
            let mut s = Solver::new();
            for rule in &self.rules {
                let _ = s.add_constraint(rule.constraint.clone());
            }
            let _ = s.add_constraint(var | EQ(Strength::WEAK) | target);
            s.get_value(var)
        };
        let hi = probe(10_000.0);
        let lo = probe(-10_000.0);
        (hi - lo).abs() > 1e-3
    }

    /// Solves the constraint system. On an unsatisfiable conflict, runs a greedy
    /// deletion filter over required rules to isolate the minimal conflict core.
    pub fn solve(&self) -> Result<LayoutSolution, LayoutConflict> {
        let mut solver = Solver::new();
        let mut active_required: Vec<usize> = Vec::new();

        for (idx, rule) in self.rules.iter().enumerate() {
            match solver.add_constraint(rule.constraint.clone()) {
                Ok(()) => {
                    if rule.required {
                        active_required.push(idx);
                    }
                }
                Err(AddConstraintError::DuplicateConstraint) => {
                    // Identical constraint is already active; not a conflict.
                }
                Err(AddConstraintError::UnsatisfiableConstraint)
                | Err(AddConstraintError::InternalSolverError(_)) => {
                    if rule.required {
                        let mut candidate = active_required.clone();
                        candidate.push(idx);
                        let core_indices = self.extract_minimal_core(&candidate);
                        let core = core_indices
                            .into_iter()
                            .map(|i| ConflictRule {
                                label: self.rules[i].label.clone(),
                                file: self.rules[i].file.clone(),
                                line: self.rules[i].line,
                                column: self.rules[i].column,
                            })
                            .collect();
                        return Err(LayoutConflict { core });
                    }
                }
            }
        }

        let mut boxes = HashMap::with_capacity(self.boxes.len());
        let mut free_warnings = Vec::new();

        for (idx, b) in self.boxes.iter().enumerate() {
            let name = &self.names[idx];
            let aabb = Aabb3 {
                min: [
                    solver.get_value(b.x_min),
                    solver.get_value(b.y_min),
                    solver.get_value(b.z_min),
                ],
                max: [
                    solver.get_value(b.x_max),
                    solver.get_value(b.y_max),
                    solver.get_value(b.z_max),
                ],
            };
            boxes.insert(name.clone(), aabb);

            for (axis_name, var) in [
                ("x_min", b.x_min),
                ("x_max", b.x_max),
                ("y_min", b.y_min),
                ("y_max", b.y_max),
                ("z_min", b.z_min),
                ("z_max", b.z_max),
            ] {
                if !self.constrained_vars.contains(&var) || self.is_variable_free(var) {
                    free_warnings.push(format!("{name}.{axis_name} is unconstrained"));
                }
            }
        }

        Ok(LayoutSolution {
            boxes,
            free_warnings,
        })
    }

    fn is_satisfiable(&self, indices: &[usize]) -> bool {
        let mut solver = Solver::new();
        for &i in indices {
            if solver
                .add_constraint(self.rules[i].constraint.clone())
                .is_err()
            {
                return false;
            }
        }
        true
    }

    /// Greedy deletion filter isolating a minimal unsatisfiable subset of rules.
    fn extract_minimal_core(&self, initial: &[usize]) -> Vec<usize> {
        let mut core: Vec<usize> = initial.to_vec();
        let mut i = 0;
        while i < core.len() {
            let mut trial = Vec::with_capacity(core.len() - 1);
            trial.extend_from_slice(&core[..i]);
            trial.extend_from_slice(&core[i + 1..]);
            if !self.is_satisfiable(&trial) {
                core = trial;
            } else {
                i += 1;
            }
        }
        core
    }
}
