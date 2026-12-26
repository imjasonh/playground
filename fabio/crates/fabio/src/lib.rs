//! Thin model-facing facade for `fabio`.
//!
//! Models import `use fabio::prelude::*;` and `use fabio::rand;`.

pub use fabio_core as core;
pub use fabio_core::BuildOutput;
pub use fabio_core::rand;
pub use fabio_export as export;
pub use fabio_render as render;
pub use fabio_solve as solve;
pub use fabio_verify as verify;

/// Canonical prelude for authoring parametric and procedural 3D models.
pub mod prelude {
    pub use fabio_core::check;
    pub use fabio_core::{
        Aabb3, Align, Angle, Area, Assembly, Bed, BuildOutput, CallSiteId, CheckKind, CheckRequest,
        Datum, FaceCell, FaceDir, FaceRef, KeepOut, Length, NodeId, OnBed, Placement, Plate,
        Printer, RigidTransform, Shape, ShapeRole, Solid, UnitExt, Void, Volume, allow_check,
        circle_section, cube, cuboid, cuboid_void, cylinder, cylinder_tapered, default_clearance,
        extrude, extrude_options, fdm, fits_bed, format_span_excerpt, hole, keepout_box,
        keepout_disjoint, max_overhang, min_bed_contact, min_clearance, min_wall_thickness,
        no_floating_shells, no_hanging_islands, part, polygon_section, random_part, rect_section,
        revolve, rounded_rect_section, single_part, single_shell, spacer, sphere, with_printer,
    };
    pub use fabio_solve::{
        Axis, LayoutBox, LayoutConflict, LayoutSolution, LayoutSolver, Sketch2d,
    };
    pub use fabio_verify::{CheckOutcome, CheckStatus, VerifyReport, verify_build};
}
