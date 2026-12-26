//! Layer B: 2D nonlinear geometric sketch solver backed by `sketch-solver`,
//! lowering solved closed loops into Manifold `CrossSection` polygons.

use fabio_core::{Angle, Length, polygon_section};
use manifold_rust::cross_section::CrossSection;
use serde::{Deserialize, Serialize};
use sketch_solver::{Along, Constraint, ConstraintId, EntityId, ModelError, Pair, Sketch, Status};
use std::panic::Location;

/// Caller-annotated record for a sketch constraint.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SketchRuleSpan {
    pub index: usize,
    pub label: String,
    pub file: String,
    pub line: u32,
    pub column: u32,
}

/// Solved 2D sketch diagnosis and point positions.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SketchSolution {
    pub status: String,
    pub dof: usize,
    pub free_count: usize,
    pub free_params: Vec<String>,
    pub conflict_rules: Vec<SketchRuleSpan>,
    pub redundant_rules: Vec<SketchRuleSpan>,
    pub points: Vec<[f64; 2]>,
}

impl SketchSolution {
    /// Lowers a closed ordered loop of solved point indices into a CCW-normalized
    /// Manifold [`CrossSection`] ready for `extrude` or `revolve`.
    pub fn to_cross_section(&self, loop_ids: &[usize]) -> CrossSection {
        let poly: Vec<[f64; 2]> = loop_ids
            .iter()
            .filter_map(|&idx| self.points.get(idx).copied())
            .collect();
        polygon_section(&poly)
    }
}

/// Wrapper around [`sketch_solver::Sketch`] adding `#[track_caller]` constraint
/// provenance and `CrossSection` lowering.
pub struct Sketch2d {
    inner: Sketch,
    point_ids: Vec<EntityId>,
    rules: Vec<(ConstraintId, SketchRuleSpan)>,
}

impl Default for Sketch2d {
    fn default() -> Self {
        Self::new()
    }
}

impl Sketch2d {
    pub fn new() -> Self {
        Self {
            inner: Sketch::new(),
            point_ids: Vec::new(),
            rules: Vec::new(),
        }
    }

    pub fn point(&mut self, guess: Option<[Length; 2]>) -> Result<EntityId, ModelError> {
        let g = guess.map(|[x, y]| [x.as_mm_f64(), y.as_mm_f64()]);
        let id = self.inner.point(g)?;
        self.point_ids.push(id);
        Ok(id)
    }

    pub fn line(&mut self, a: EntityId, b: EntityId) -> Result<EntityId, ModelError> {
        self.inner.line(a, b)
    }

    pub fn circle(
        &mut self,
        center: EntityId,
        radius: Option<Length>,
    ) -> Result<EntityId, ModelError> {
        self.inner.circle(center, radius.map(|r| r.as_mm_f64()))
    }

    pub fn arc(
        &mut self,
        center: EntityId,
        start: EntityId,
        end: EntityId,
        clockwise: bool,
    ) -> Result<EntityId, ModelError> {
        self.inner.arc(center, start, end, clockwise)
    }

    #[track_caller]
    pub fn add(
        &mut self,
        constraint: Constraint,
        label: impl Into<String>,
    ) -> Result<(), ModelError> {
        let loc = Location::caller();
        let idx = self.rules.len();
        let cid = self.inner.add(constraint)?;
        self.rules.push((
            cid,
            SketchRuleSpan {
                index: idx,
                label: label.into(),
                file: loc.file().to_string(),
                line: loc.line(),
                column: loc.column(),
            },
        ));
        Ok(())
    }

    #[track_caller]
    pub fn fix(&mut self, pt: EntityId) -> Result<(), ModelError> {
        self.add(
            Constraint::Fix {
                entity: pt,
                at: None,
            },
            "fix",
        )
    }

    #[track_caller]
    pub fn coincident(&mut self, a: EntityId, b: EntityId) -> Result<(), ModelError> {
        self.add(Constraint::Coincident(a, b), "coincident")
    }

    #[track_caller]
    pub fn horizontal(&mut self, line: EntityId) -> Result<(), ModelError> {
        self.add(Constraint::Horizontal(Pair::Line(line)), "horizontal")
    }

    #[track_caller]
    pub fn vertical(&mut self, line: EntityId) -> Result<(), ModelError> {
        self.add(Constraint::Vertical(Pair::Line(line)), "vertical")
    }

    #[track_caller]
    pub fn length(&mut self, line: EntityId, value: Length) -> Result<(), ModelError> {
        self.add(
            Constraint::Length {
                line,
                value: value.as_mm_f64(),
            },
            format!("length == {:.2} mm", value.as_mm_f64()),
        )
    }

    #[track_caller]
    pub fn distance(
        &mut self,
        a: EntityId,
        b: EntityId,
        value: Length,
        along: Along,
    ) -> Result<(), ModelError> {
        self.add(
            Constraint::Distance {
                a,
                b,
                value: value.as_mm_f64(),
                along,
            },
            format!("distance == {:.2} mm", value.as_mm_f64()),
        )
    }

    #[track_caller]
    pub fn perpendicular(&mut self, a: EntityId, b: EntityId) -> Result<(), ModelError> {
        self.add(Constraint::Perpendicular(a, b), "perpendicular")
    }

    #[track_caller]
    pub fn parallel(&mut self, a: EntityId, b: EntityId) -> Result<(), ModelError> {
        self.add(Constraint::Parallel(a, b), "parallel")
    }

    #[track_caller]
    pub fn tangent(&mut self, a: EntityId, b: EntityId) -> Result<(), ModelError> {
        self.add(Constraint::Tangent(a, b), "tangent")
    }

    #[track_caller]
    pub fn equal(&mut self, a: EntityId, b: EntityId) -> Result<(), ModelError> {
        self.add(Constraint::Equal(a, b), "equal")
    }

    #[track_caller]
    pub fn radius(&mut self, curve: EntityId, value: Length) -> Result<(), ModelError> {
        self.add(
            Constraint::Radius {
                curve,
                value: value.as_mm_f64(),
            },
            format!("radius == {:.2} mm", value.as_mm_f64()),
        )
    }

    #[track_caller]
    pub fn angle(&mut self, from: EntityId, to: EntityId, angle: Angle) -> Result<(), ModelError> {
        self.add(
            Constraint::Angle {
                from,
                to,
                degrees: angle.as_deg_f64(),
            },
            format!("angle == {:.2}°", angle.as_deg_f64()),
        )
    }

    fn rule_for(&self, cid: ConstraintId) -> Option<SketchRuleSpan> {
        self.rules
            .iter()
            .find(|(id, _)| *id == cid)
            .map(|(_, span)| span.clone())
    }

    pub fn solve(&self) -> SketchSolution {
        let sol = self.inner.solve();
        let status = match sol.status {
            Status::Solved => "solved".to_string(),
            Status::NotConverged => "not_converged".to_string(),
        };
        let conflict_rules = sol
            .conflicts
            .iter()
            .filter_map(|dep| match dep.source {
                sketch_solver::Source::Constraint(cid) => self.rule_for(cid),
                sketch_solver::Source::Arc(_) => None,
            })
            .collect();
        let redundant_rules = sol
            .redundant
            .iter()
            .filter_map(|dep| match dep.source {
                sketch_solver::Source::Constraint(cid) => self.rule_for(cid),
                sketch_solver::Source::Arc(_) => None,
            })
            .collect();
        let free_params = sol.free.iter().map(|p| format!("{p:?}")).collect();
        let points = self
            .point_ids
            .iter()
            .filter_map(|&id| sol.point(id))
            .collect();

        SketchSolution {
            status,
            dof: sol.dof,
            free_count: sol.free.len(),
            free_params,
            conflict_rules,
            redundant_rules,
            points,
        }
    }
}
