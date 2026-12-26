//! Dual coordinate spaces: [`Assembly`] (in-use mating coordinates) and [`Plate`]
//! (build-bed printing coordinates) over shared immutable geometry handles.

use crate::check_spec::CheckRequest;
use crate::geometry::{
    Aabb3, Context, EvalWarning, KeepOut, NodeId, Solid, with_active_ctx, with_context,
};
use crate::provenance::{ProvenanceTable, Suppression};
use crate::rand::ChoiceTape;
use crate::units::{Angle, Length};
use manifold_rust::linalg::Vec3;
use manifold_rust::manifold::Manifold;
use serde::{Deserialize, Serialize};
use std::sync::Arc;

/// Rigid placement transform (Euler degrees + translation in mm).
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct RigidTransform {
    pub translate: [f64; 3],
    pub rotate_deg: [f64; 3],
}

impl Default for RigidTransform {
    fn default() -> Self {
        Self::IDENTITY
    }
}

impl RigidTransform {
    pub const IDENTITY: Self = Self {
        translate: [0.0; 3],
        rotate_deg: [0.0; 3],
    };

    pub fn translation(x: Length, y: Length, z: Length) -> Self {
        Self {
            translate: [x.as_mm_f64(), y.as_mm_f64(), z.as_mm_f64()],
            rotate_deg: [0.0; 3],
        }
    }

    pub fn rotation(rx: Angle, ry: Angle, rz: Angle) -> Self {
        Self {
            translate: [0.0; 3],
            rotate_deg: [rx.as_deg_f64(), ry.as_deg_f64(), rz.as_deg_f64()],
        }
    }

    /// Creates a rigid transform applying Euler `rotate` followed by `translate`.
    pub fn from_parts(translate: [Length; 3], rotate: [Angle; 3]) -> Self {
        Self {
            translate: [
                translate[0].as_mm_f64(),
                translate[1].as_mm_f64(),
                translate[2].as_mm_f64(),
            ],
            rotate_deg: [
                rotate[0].as_deg_f64(),
                rotate[1].as_deg_f64(),
                rotate[2].as_deg_f64(),
            ],
        }
    }

    pub fn apply(&self, m: &Manifold) -> Manifold {
        let mut out = m.clone();
        if self.rotate_deg[0] != 0.0 || self.rotate_deg[1] != 0.0 || self.rotate_deg[2] != 0.0 {
            out = out.rotate(self.rotate_deg[0], self.rotate_deg[1], self.rotate_deg[2]);
        }
        if self.translate[0] != 0.0 || self.translate[1] != 0.0 || self.translate[2] != 0.0 {
            out = out.translate(Vec3::new(
                self.translate[0],
                self.translate[1],
                self.translate[2],
            ));
        }
        out
    }
}

/// Build-bed placement strategy for [`Plate::place`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Placement {
    /// Keep X/Y as authored and shift Z so the lowest point rests on Z = 0.
    OnBed,
    /// Place at exact translation, without auto-dropping to Z = 0.
    Exact(RigidTransform),
    /// Flip upside down (`rotate_x(180°)`) and rest on Z = 0.
    FlipZ,
    /// Place to the right (`+X`) of the previous part with `gap` clearance, resting on Z = 0.
    RightOf { gap: Length },
}

/// Shorthand for [`Placement::OnBed`].
#[allow(non_upper_case_globals)]
pub const OnBed: Placement = Placement::OnBed;

/// Placed entry inside an [`Assembly`] or [`Plate`].
#[derive(Clone)]
pub struct PlacedSolid {
    pub name: String,
    pub node_id: NodeId,
    pub call_site: crate::provenance::CallSiteId,
    pub manifold: Arc<Manifold>,
    pub transform: RigidTransform,
}

impl std::fmt::Debug for PlacedSolid {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PlacedSolid")
            .field("name", &self.name)
            .field("node_id", &self.node_id)
            .field("call_site", &self.call_site)
            .field("transform", &self.transform)
            .finish()
    }
}

/// Placed protected clearance envelope inside an [`Assembly`].
#[derive(Clone)]
pub struct PlacedKeepOut {
    pub name: String,
    pub node_id: NodeId,
    pub call_site: crate::provenance::CallSiteId,
    pub manifold: Arc<Manifold>,
    pub transform: RigidTransform,
}

impl std::fmt::Debug for PlacedKeepOut {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PlacedKeepOut")
            .field("name", &self.name)
            .field("node_id", &self.node_id)
            .field("call_site", &self.call_site)
            .field("transform", &self.transform)
            .finish()
    }
}

/// In-use mating coordinate space. Assembly invariants (`keepout_disjoint`,
/// mating clearances) run here.
#[derive(Clone, Debug, Default)]
pub struct Assembly {
    pub solids: Vec<PlacedSolid>,
    pub keepouts: Vec<PlacedKeepOut>,
}

impl Assembly {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_solid(mut self, solid: Solid, transform: RigidTransform) -> Self {
        let (manifold, name, call_site) = with_active_ctx(|ctx| {
            let n = ctx.node(solid.0);
            (
                Arc::new(transform.apply(&n.manifold)),
                n.name
                    .clone()
                    .unwrap_or_else(|| format!("part_{}", self.solids.len() + 1)),
                n.call_site,
            )
        });
        self.solids.push(PlacedSolid {
            name,
            node_id: solid.0,
            call_site,
            manifold,
            transform,
        });
        self
    }

    pub fn add_keepout(mut self, keepout: KeepOut, transform: RigidTransform) -> Self {
        let (manifold, name, call_site) = with_active_ctx(|ctx| {
            let n = ctx.node(keepout.0);
            (
                Arc::new(transform.apply(&n.manifold)),
                n.name
                    .clone()
                    .unwrap_or_else(|| format!("keepout_{}", self.keepouts.len() + 1)),
                n.call_site,
            )
        });
        self.keepouts.push(PlacedKeepOut {
            name,
            node_id: keepout.0,
            call_site,
            manifold,
            transform,
        });
        self
    }

    pub fn bounds(&self) -> Aabb3 {
        let mut iter = self
            .solids
            .iter()
            .map(|s| Aabb3::from_manifold(&s.manifold))
            .chain(
                self.keepouts
                    .iter()
                    .map(|k| Aabb3::from_manifold(&k.manifold)),
            );
        let Some(first) = iter.next() else {
            return Aabb3::EMPTY;
        };
        iter.fold(first, |acc, b| acc.union(&b))
    }
}

/// Build-bed coordinate space. Printability invariants and 3MF export run here.
#[derive(Clone, Debug, Default)]
pub struct Plate {
    pub items: Vec<PlacedSolid>,
}

impl Plate {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn place(mut self, solid: Solid, placement: Placement) -> Self {
        let (raw, name, call_site) = with_active_ctx(|ctx| {
            let n = ctx.node(solid.0);
            (
                Arc::clone(&n.manifold),
                n.name
                    .clone()
                    .unwrap_or_else(|| format!("part_{}", self.items.len() + 1)),
                n.call_site,
            )
        });

        let transform = match placement {
            Placement::OnBed => {
                let b = Aabb3::from_manifold(&raw);
                RigidTransform {
                    translate: [0.0, 0.0, -b.min[2]],
                    rotate_deg: [0.0; 3],
                }
            }
            Placement::Exact(t) => t,
            Placement::FlipZ => {
                let flipped = raw.rotate(180.0, 0.0, 0.0);
                let b = Aabb3::from_manifold(&flipped);
                RigidTransform {
                    translate: [0.0, 0.0, -b.min[2]],
                    rotate_deg: [180.0, 0.0, 0.0],
                }
            }
            Placement::RightOf { gap } => {
                let cur_max_x = self
                    .items
                    .iter()
                    .map(|p| Aabb3::from_manifold(&p.manifold).max[0])
                    .fold(f64::NEG_INFINITY, f64::max);
                let b = Aabb3::from_manifold(&raw);
                let dx = if cur_max_x.is_finite() {
                    (cur_max_x + gap.as_mm_f64()) - b.min[0]
                } else {
                    0.0
                };
                RigidTransform {
                    translate: [dx, 0.0, -b.min[2]],
                    rotate_deg: [0.0; 3],
                }
            }
        };

        let placed = Arc::new(transform.apply(&raw));
        self.items.push(PlacedSolid {
            name,
            node_id: solid.0,
            call_site,
            manifold: placed,
            transform,
        });
        self
    }

    /// Combines all placed items on the plate into a single `Manifold` (preserving
    /// disconnected shells for multi-body print-in-place checks).
    pub fn combined_manifold(&self) -> Manifold {
        if self.items.is_empty() {
            return Manifold::empty();
        }
        let parts: Vec<Manifold> = self.items.iter().map(|i| (*i.manifold).clone()).collect();
        Manifold::compose(&parts)
    }

    pub fn bounds(&self) -> Aabb3 {
        let Some(first) = self
            .items
            .first()
            .map(|i| Aabb3::from_manifold(&i.manifold))
        else {
            return Aabb3::EMPTY;
        };
        self.items[1..].iter().fold(first, |acc, i| {
            acc.union(&Aabb3::from_manifold(&i.manifold))
        })
    }
}

/// Complete output of evaluating a model entry point.
#[derive(Clone, Debug)]
pub struct BuildOutput {
    pub assembly: Assembly,
    pub plate: Plate,
    pub checks: Vec<CheckRequest>,
    pub warnings: Vec<EvalWarning>,
    pub provenance: ProvenanceTable,
    pub suppressions: Vec<Suppression>,
    pub choices: ChoiceTape,
}

impl BuildOutput {
    pub fn from_plate(plate: Plate) -> Self {
        Self {
            assembly: Assembly::new(),
            plate,
            checks: Vec::new(),
            warnings: Vec::new(),
            provenance: ProvenanceTable::new(),
            suppressions: Vec::new(),
            choices: ChoiceTape::new(),
        }
    }

    pub fn new(assembly: Assembly, plate: Plate) -> Self {
        Self {
            assembly,
            plate,
            checks: Vec::new(),
            warnings: Vec::new(),
            provenance: ProvenanceTable::new(),
            suppressions: Vec::new(),
            choices: ChoiceTape::new(),
        }
    }

    /// Attaches provenance, checks, warnings, and suppressions from `ctx`.
    pub fn with_context_data(mut self, ctx: Context, choices: ChoiceTape) -> Self {
        self.checks = ctx.checks;
        self.warnings = ctx.warnings;
        self.suppressions = ctx.provenance.suppressions().to_vec();
        self.provenance = ctx.provenance;
        self.choices = choices;
        self
    }

    /// Evaluates a model closure in a fresh isolated context and `ChoiceTape`.
    pub fn eval(replay_choices: Vec<usize>, f: impl FnOnce() -> BuildOutput) -> Self {
        let ((mut out, ctx), tape) =
            crate::rand::with_choice_tape(replay_choices, || with_context(f));
        out.checks = ctx.checks;
        out.warnings = ctx.warnings;
        out.suppressions = ctx.provenance.suppressions().to_vec();
        out.provenance = ctx.provenance;
        out.choices = tape;
        out
    }

    /// Helper to rotate a placement by `angle` around Z.
    pub fn rot_z(angle: Angle) -> RigidTransform {
        RigidTransform {
            translate: [0.0; 3],
            rotate_deg: [0.0, 0.0, angle.as_deg_f64()],
        }
    }
}

/// Convenience helper for converting a single `Solid` straight into a `BuildOutput`.
pub fn single_part(solid: Solid) -> BuildOutput {
    BuildOutput::from_plate(Plate::new().place(solid, OnBed))
}
