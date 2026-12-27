//! Declarative check specifications registered via `check!` and evaluated by
//! `fabio-verify`.

use crate::geometry::{NodeId, Shape, with_active_ctx_mut};
use crate::scene::VaseModeConfig;
use crate::units::{Angle, Area, Length, Volume};
use serde::{Deserialize, Serialize};
use std::panic::Location;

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
    MinPlateClearance(Length),
    KeepoutDisjoint,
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
            CheckKind::MinPlateClearance(_) => "min_plate_clearance",
            CheckKind::KeepoutDisjoint => "keepout_disjoint",
            CheckKind::MinWallThickness(_) => "min_wall_thickness",
            CheckKind::FitsBed => "fits_bed",
            CheckKind::WithinFootprint { .. } => "within_footprint",
            CheckKind::TipStability { .. } => "tip_stability",
            CheckKind::VaseModeCompatible(_) => "vase_mode_compatible",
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

/// Verifies every distinct pair of parts placed on the build [`Plate`](crate::scene::Plate)
/// maintains at least `min` mm separation so flat-packed pieces do not fuse during printing.
pub const fn min_plate_clearance(min: Length) -> CheckKind {
    CheckKind::MinPlateClearance(min)
}

pub const fn keepout_disjoint() -> CheckKind {
    CheckKind::KeepoutDisjoint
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

/// Ergonomic macro matching the design doc:
/// `check!(body, [single_shell(), max_overhang(45.deg())]);`
#[macro_export]
macro_rules! check {
    ($target:expr, [ $($chk:expr),* $(,)? ]) => {
        $crate::check_spec::register_checks($target, vec![ $($chk),* ]);
    };
}
