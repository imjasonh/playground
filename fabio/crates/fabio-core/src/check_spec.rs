//! Declarative check specifications registered via `check!` and evaluated by
//! `fabio-verify`.

use crate::geometry::{NodeId, Shape, with_active_ctx_mut};
use crate::units::{Angle, Area, Length};
use serde::{Deserialize, Serialize};
use std::panic::Location;

/// A Tier-1 FDM invariant specification attached to a target shape.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum CheckKind {
    SingleShell,
    NoFloatingShells,
    NoHangingIslands,
    MaxOverhang(Angle),
    MinBedContact(Area),
    MinClearance { other: NodeId, min: Length },
    KeepoutDisjoint,
    MinWallThickness(Length),
    FitsBed,
}

impl CheckKind {
    pub fn name(&self) -> &'static str {
        match self {
            CheckKind::SingleShell => "single_shell",
            CheckKind::NoFloatingShells => "no_floating_shells",
            CheckKind::NoHangingIslands => "no_hanging_islands",
            CheckKind::MaxOverhang(_) => "max_overhang",
            CheckKind::MinBedContact(_) => "min_bed_contact",
            CheckKind::MinClearance { .. } => "min_clearance",
            CheckKind::KeepoutDisjoint => "keepout_disjoint",
            CheckKind::MinWallThickness(_) => "min_wall_thickness",
            CheckKind::FitsBed => "fits_bed",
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

pub const fn no_floating_shells() -> CheckKind {
    CheckKind::NoFloatingShells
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

pub const fn keepout_disjoint() -> CheckKind {
    CheckKind::KeepoutDisjoint
}

pub const fn min_wall_thickness(mm: Length) -> CheckKind {
    CheckKind::MinWallThickness(mm)
}

pub const fn fits_bed() -> CheckKind {
    CheckKind::FitsBed
}

/// Ergonomic macro matching the design doc:
/// `check!(body, [single_shell(), max_overhang(45.deg())]);`
#[macro_export]
macro_rules! check {
    ($target:expr, [ $($chk:expr),* $(,)? ]) => {
        $crate::check_spec::register_checks($target, vec![ $($chk),* ]);
    };
}
