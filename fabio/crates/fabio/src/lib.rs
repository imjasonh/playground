//! Thin model-facing facade for `fabio`.
//!
//! Models import `use fabio::prelude::*;` and `use fabio::rand;`.

pub use fabio_core as core;
pub use fabio_core::BuildOutput;
pub use fabio_core::rand;
pub use fabio_export as export;
pub use fabio_import as import;
pub use fabio_polyhedra as polyhedra;
pub use fabio_render as render;
pub use fabio_solve as solve;
pub use fabio_verify as verify;
pub use fabio_verify::supports;

/// Canonical prelude for authoring parametric and procedural 3D models.
pub mod prelude {
    pub use fabio_core::check;
    pub use fabio_core::{
        Aabb3, Align, Angle, Area, Assembly, AutoOrient, Bed, BuildOutput, CallSiteId, CheckKind,
        CheckRequest, Circumradius, CoolingProfile, CountExt, CrossSection, Datum, Diameter,
        DiametralClearance, EdgeLength, FaceCell, FaceDir, FaceRef, Fit, HeatSetInsert, Inradius,
        KeepOut, LayerCount, Length, Midradius, ModifierSettings, NodeId, OnBed, Perimeters,
        PlacedModifier, Placement, Plate, Printer, RadialClearance, Radius, RigidTransform, Shape,
        ShapeRole, Solid, UnitExt, Void, Volume, allow_check, chamfered_cuboid, circle_section,
        cube, cuboid, cuboid_void, cylinder, cylinder_segments, cylinder_tapered,
        default_clearance, diamond_section, elephants_foot_extrude, expected_shells, extrude,
        extrude_options, extrude_void, fdm, fits_bed, format_span_excerpt, heat_set_insert_hole,
        hex_grid_points, hole, hole_segments, keepout_box, keepout_disjoint, max_overhang,
        min_bed_contact, min_clearance, min_plate_clearance, min_wall_thickness, mouse_ears,
        no_floating_shells, no_hanging_islands, no_hanging_tips, no_sealed_voids, part,
        pointed_arch_section, polygon_section, random_part, rect_section, regular_polygon_section,
        revolve, rotate_section, rounded_rect_section, sacrificial_counterbore, sdf_rounded_rect,
        section_difference, section_intersection, section_offset, section_union,
        section_with_holes, single_part, single_shell, spacer, sphere, square_grid_points,
        stadium_section, teardrop_hole, teardrop_section, tip_stability, translate_section,
        watertight, with_printer, within_footprint,
    };
    pub use fabio_import::{
        Font, HeightmapOptions, ImportError, ImportedHeightmap, ImportedMesh, ImportedSvg,
        MeshImportOptions, SvgOptions, TextAlign, TextOptions, TextVAlign, import_3mf_bytes,
        import_3mf_file, import_heightmap_file, import_heightmap_grid, import_heightmap_png_bytes,
        import_mesh_file, import_obj_file, import_obj_str, import_stl_bytes, import_stl_file,
        import_svg_file, import_svg_str, text_section, text_solid, text_void,
    };
    pub use fabio_solve::{
        Axis, LayoutBox, LayoutConflict, LayoutSolution, LayoutSolver, Sketch2d,
    };
    pub use fabio_verify::{
        CheckOutcome, CheckStatus, SupportConfig, SupportPoint, SupportReason, SupportResult,
        SupportStats, SupportStyle, VerifyReport, generate_supports, verify_build,
    };
}
