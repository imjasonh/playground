//! Declarative check specifications registered via `check!` and evaluated by
//! `fabio-verify`.

use crate::geometry::{NodeId, Shape, with_active_ctx_mut};
use crate::scene::VaseModeConfig;
use crate::units::{Angle, Area, Length, Volume};
use serde::{Deserialize, Serialize};
use std::panic::Location;

/// Rigid-body kinematic motion path for swept joint clearance checks.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub enum JointMotion {
    /// Revolute joint rotating around an axis passing through `origin_mm` from `start_deg` to `end_deg`.
    Revolute {
        origin_mm: [f64; 3],
        axis: [f64; 3],
        start_deg: f64,
        end_deg: f64,
    },
    /// Prismatic (linear slide / insertion) joint translating along `axis` from `start_mm` to `end_mm`.
    Prismatic {
        axis: [f64; 3],
        start_mm: f64,
        end_mm: f64,
    },
}

/// A Tier-1 FDM invariant specification attached to a target shape.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum CheckKind {
    SingleShell,
    ExpectedShells(usize),
    Watertight,
    NoFloatingShells,
    NoSealedVoids {
        max_void_mm3: f64,
    },
    NoHangingTips,
    NoHangingIslands,
    MaxOverhang(Angle),
    MinBedContact(Area),
    MinClearance {
        other: NodeId,
        min: Length,
    },
    SweptClearance {
        other: NodeId,
        target_motion: Option<JointMotion>,
        other_motion: Option<JointMotion>,
        steps: usize,
        min: Length,
    },
    MinPlateClearance(Length),
    KeepoutDisjoint,
    RetainsKeepout {
        keepout_name: String,
        min_overhang: Length,
    },
    MinWallThickness(Length),
    FitsBed,
    WithinFootprint {
        polygon_mm: Vec<[f64; 2]>,
        min_margin: Length,
    },
    TipStability {
        min_margin: Length,
    },
    VaseModeCompatible(VaseModeConfig),
    EmbeddedInsertsValid,
    MulticolorValid,
}

impl CheckKind {
    pub fn name(&self) -> &'static str {
        match self {
            CheckKind::SingleShell => "single_shell",
            CheckKind::ExpectedShells(_) => "expected_shells",
            CheckKind::Watertight => "watertight",
            CheckKind::NoFloatingShells => "no_floating_shells",
            CheckKind::NoSealedVoids { .. } => "no_sealed_voids",
            CheckKind::NoHangingTips => "no_hanging_tips",
            CheckKind::NoHangingIslands => "no_hanging_islands",
            CheckKind::MaxOverhang(_) => "max_overhang",
            CheckKind::MinBedContact(_) => "min_bed_contact",
            CheckKind::MinClearance { .. } => "min_clearance",
            CheckKind::SweptClearance { .. } => "swept_clearance",
            CheckKind::MinPlateClearance(_) => "min_plate_clearance",
            CheckKind::KeepoutDisjoint => "keepout_disjoint",
            CheckKind::RetainsKeepout { .. } => "retains_keepout",
            CheckKind::MinWallThickness(_) => "min_wall_thickness",
            CheckKind::FitsBed => "fits_bed",
            CheckKind::WithinFootprint { .. } => "within_footprint",
            CheckKind::TipStability { .. } => "tip_stability",
            CheckKind::VaseModeCompatible(_) => "vase_mode_compatible",
            CheckKind::EmbeddedInsertsValid => "embedded_inserts_valid",
            CheckKind::MulticolorValid => "multicolor_valid",
        }
    }
}

/// A queued check targeting a specific `NodeId` and originating source line.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct CheckRequest {
    pub target: NodeId,
    pub kind: CheckKind,
    pub file: String,
    pub line: u32,
    pub column: u32,
}

/// Registers a list of invariant checks against `target` in the active context.
#[track_caller]
pub fn register_checks(target: impl Shape, kinds: impl IntoIterator<Item = CheckKind>) {
    let loc = Location::caller();
    let target_id = target.node_id();
    with_active_ctx_mut(|ctx| {
        for kind in kinds {
            ctx.checks.push(CheckRequest {
                target: target_id,
                kind,
                file: loc.file().to_string(),
                line: loc.line(),
                column: loc.column(),
            });
        }
    });
}

pub const fn single_shell() -> CheckKind {
    CheckKind::SingleShell
}

pub const fn expected_shells(expected: usize) -> CheckKind {
    CheckKind::ExpectedShells(expected)
}

pub const fn watertight() -> CheckKind {
    CheckKind::Watertight
}

pub const fn no_floating_shells() -> CheckKind {
    CheckKind::NoFloatingShells
}

/// Rejects internal sealed negative-volume voids exceeding `max_void` (default
/// `0.5 mm³` in `printcheck`, catching unintentional hollow pockets).
pub fn no_sealed_voids(max_void: Volume) -> CheckKind {
    CheckKind::NoSealedVoids {
        max_void_mm3: max_void.as_mm3().max(0.0),
    }
}

/// Rejects downward-pointing stalactite vertices strictly lower in Z than every
/// adjacent vertex in the mesh above the first layer.
pub const fn no_hanging_tips() -> CheckKind {
    CheckKind::NoHangingTips
}

pub const fn no_hanging_islands() -> CheckKind {
    CheckKind::NoHangingIslands
}

pub const fn max_overhang(deg: Angle) -> CheckKind {
    CheckKind::MaxOverhang(deg)
}

pub const fn min_bed_contact(area: Area) -> CheckKind {
    CheckKind::MinBedContact(area)
}

pub fn min_clearance(other: impl Shape, min: Length) -> CheckKind {
    CheckKind::MinClearance {
        other: other.node_id(),
        min,
    }
}

/// Verifies that the target shape (optionally moving along `target_motion`) and `other`
/// (optionally moving along `other_motion`) maintain at least `min` clearance across
/// `steps + 1` evenly-spaced poses (`t ∈ [0.0, 1.0]`).
///
/// Supports both single-axis joints (one stationary, one moving) and coupled dual-axis
/// mechanisms (both moving simultaneously, e.g. a dual-pin book spine or meshing gears).
pub fn swept_clearance(
    other: impl Shape,
    target_motion: Option<JointMotion>,
    other_motion: Option<JointMotion>,
    steps: usize,
    min: Length,
) -> CheckKind {
    CheckKind::SweptClearance {
        other: other.node_id(),
        target_motion,
        other_motion,
        steps: steps.max(1),
        min,
    }
}

/// Convenience constructor for a stationary target checked against `other` rotating around
/// `(origin_mm, axis)` from `start_deg` to `end_deg` across `steps + 1` poses.
pub fn swept_revolute_clearance(
    other: impl Shape,
    origin_mm: [f64; 3],
    axis: [f64; 3],
    start_deg: f64,
    end_deg: f64,
    steps: usize,
    min: Length,
) -> CheckKind {
    swept_clearance(
        other,
        None,
        Some(JointMotion::Revolute {
            origin_mm,
            axis,
            start_deg,
            end_deg,
        }),
        steps,
        min,
    )
}

/// Convenience constructor for a stationary target checked against `other` sliding linearly
/// along `axis` from `start_mm` to `end_mm` across `steps + 1` poses.
pub fn swept_prismatic_clearance(
    other: impl Shape,
    axis: [f64; 3],
    start_mm: f64,
    end_mm: f64,
    steps: usize,
    min: Length,
) -> CheckKind {
    swept_clearance(
        other,
        None,
        Some(JointMotion::Prismatic {
            axis,
            start_mm,
            end_mm,
        }),
        steps,
        min,
    )
}

/// Verifies every distinct pair of parts placed on the build [`Plate`](crate::scene::Plate)
/// maintains at least `min` mm separation so flat-packed pieces do not fuse during printing.
pub const fn min_plate_clearance(min: Length) -> CheckKind {
    CheckKind::MinPlateClearance(min)
}

pub const fn keepout_disjoint() -> CheckKind {
    CheckKind::KeepoutDisjoint
}

/// Verifies the target enclosure physically retains the named `KeepOut` device along `+Z`
/// via opposing inward retaining lips overhanging above the keepout's top face by at least
/// `min_overhang` on at least one opposing axis pair (`±X` or `±Y`).
pub fn retains_keepout(keepout_name: impl Into<String>, min_overhang: Length) -> CheckKind {
    CheckKind::RetainsKeepout {
        keepout_name: keepout_name.into(),
        min_overhang,
    }
}

pub const fn min_wall_thickness(mm: Length) -> CheckKind {
    CheckKind::MinWallThickness(mm)
}

pub const fn fits_bed() -> CheckKind {
    CheckKind::FitsBed
}

/// Verifies every XY vertex of the target stays inside a CCW convex 2D
/// footprint polygon with at least `min_margin` inward clearance.
pub fn within_footprint(polygon_mm: Vec<[f64; 2]>, min_margin: Length) -> CheckKind {
    CheckKind::WithinFootprint {
        polygon_mm,
        min_margin,
    }
}

/// Verifies the part's volumetric center of mass projects inside its `Z = 0`
/// bed-contact convex hull with at least `min_margin` inward distance to every
/// tipping edge, catching tall/top-heavy prints before they detach mid-print.
pub const fn tip_stability(min_margin: Length) -> CheckKind {
    CheckKind::TipStability { min_margin }
}

/// Verifies the part is geometrically compatible with Spiral Vase Mode
/// ("Spiralize Outer Contour"): every horizontal slice above the solid base has
/// exactly 1 simply-connected closed loop (no split islands, handles, or holes),
/// no flat internal/external ledges, and single-wall overhang slopes within the
/// configured [`VaseModeConfig`] step-over limit.
pub const fn vase_mode_compatible(config: VaseModeConfig) -> CheckKind {
    CheckKind::VaseModeCompatible(config)
}

/// Verifies all [`EmbeddedInsert`](crate::inserts::EmbeddedInsert) pockets registered
/// on the [`Plate`](crate::scene::Plate): layer-aligned pause height & nozzle clearance,
/// floor/roof/bridge printability, open-top drop-in access at `Z <= pause_z`, exterior
/// skin thickness, and analytical axial magnetic flux $B(z)$.
pub const fn embedded_inserts_valid() -> CheckKind {
    CheckKind::EmbeddedInsertsValid
}

/// Verifies multi-color filament configuration on the [`Plate`](crate::scene::Plate):
/// valid AMS slots (`1..=16`), non-overlapping distinct-filament volumes, minimum
/// inlay thickness (`>= 2` layers to prevent bleed-through), and valid layer-height
/// `M600` [`ColorChange`](crate::filament::ColorChange) entries.
pub const fn multicolor_valid() -> CheckKind {
    CheckKind::MulticolorValid
}

/// Ergonomic macro matching the design doc:
/// `check!(body, [single_shell(), max_overhang(45.deg())]);`
#[macro_export]
macro_rules! check {
    ($target:expr, [ $($chk:expr),* $(,)? ]) => {
        $crate::check_spec::register_checks($target, vec![ $($chk),* ]);
    };
}
