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
        CrossSection, Datum, FaceCell, FaceDir, FaceRef, KeepOut, Length, NodeId, OnBed, Placement,
        Plate, Printer, RigidTransform, Shape, ShapeRole, Solid, UnitExt, Void, Volume,
        allow_check, chamfered_cuboid, circle_section, cube, cuboid, cuboid_void, cylinder,
        cylinder_segments, cylinder_tapered, default_clearance, diamond_section, expected_shells,
        extrude, extrude_options, extrude_void, fdm, fits_bed, format_span_excerpt,
        hex_grid_points, hole, hole_segments, keepout_box, keepout_disjoint, max_overhang,
        min_bed_contact, min_clearance, min_plate_clearance, min_wall_thickness,
        no_floating_shells, no_hanging_islands, no_hanging_tips, no_sealed_voids, part,
        pointed_arch_section, polygon_section, random_part, rect_section, regular_polygon_section,
        revolve, rotate_section, rounded_rect_section, sdf_rounded_rect, section_difference,
        section_intersection, section_offset, section_union, section_with_holes, single_part,
        single_shell, spacer, sphere, square_grid_points, stadium_section, translate_section,
        watertight, with_printer, within_footprint,
    };
    pub use fabio_solve::{
        Axis, LayoutBox, LayoutConflict, LayoutSolution, LayoutSolver, Sketch2d,
    };
    pub use fabio_verify::{CheckOutcome, CheckStatus, VerifyReport, verify_build};
}
