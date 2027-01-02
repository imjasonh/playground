//! Thin model-facing facade for `fabio`.
//!
//! Models import `use fabio::prelude::*;` and `use fabio::rand;`.

pub use fabio_core as core;
pub use fabio_core::BuildOutput;
pub use fabio_core::filament;
pub use fabio_core::inserts;
pub use fabio_core::mechanisms;
pub use fabio_core::rand;
pub use fabio_core::vase;
pub use fabio_export as export;
pub use fabio_import as import;
pub use fabio_physics as physics;
pub use fabio_polyhedra as polyhedra;
pub use fabio_render as render;
pub use fabio_solve as solve;
pub use fabio_verify as verify;
pub use fabio_verify::supports;

/// Canonical prelude for authoring parametric and procedural 3D models.
pub mod prelude {
    pub use crate::check_3mf_roundtrip;
    pub use fabio_core::check;
    pub use fabio_core::{
        Aabb3, Align, Angle, Area, Assembly, AutoOrient, BayonetLock, BayonetLockSpec, Bed,
        BuildOutput, CallSiteId, CheckKind, CheckRequest, Circumradius, ColorChange,
        CoolingProfile, CountExt, CrossSection, Datum, Diameter, DiametralClearance, DovetailSlide,
        DovetailSlideSpec, EdgeLength, EmbeddedInsert, FaceCell, FaceDir, FaceRef, Filament,
        FilamentPinHingeSpec, Fit, FlutedVaseSpec, GearSpec, HeatSetInsert, Inradius, InsertKind,
        InsertReachFace, JointMotion, KeepOut, LayerCount, Length, MagneticPairReport, Midradius,
        ModifierSettings, NodeId, OnBed, PauseLayer, Perimeters, PipBearing, PipBearingSpec,
        PipHingeSpec, PipRatchet, PlacedModifier, Placement, PlanetaryGearset, Plate, Polarity,
        Printer, RadialClearance, Radius, RatchetSpec, RibbedVaseBoxSpec, RigidTransform, Shape,
        ShapeRole, SnapFitSpec, Solid, ThreadSpec, UnitExt, VaseModeConfig, Void, Volume,
        allow_check, bayonet_lock, chamfered_cuboid, circle_section, cube, cuboid, cuboid_void,
        cylinder, cylinder_segments, cylinder_tapered, default_clearance, diamond_section,
        dovetail_slide, elephants_foot_extrude, embedded_inserts_valid, evaluate_magnetic_pair,
        expected_shells, external_thread, extrude, extrude_options, extrude_void, fdm, fits_bed,
        flush_inlay, fluted_vase, format_span_excerpt, heat_set_insert_hole, herringbone_gear,
        herringbone_ring_gear, hex_grid_points, hole, hole_segments, internal_thread_void,
        involute_gear_section, keepout_box, keepout_disjoint, loft_radial, loft_sections,
        max_overhang, min_bed_contact, min_clearance, min_plate_clearance, min_wall_thickness,
        mouse_ears, multicolor_valid, no_floating_shells, no_hanging_islands, no_hanging_tips,
        no_sealed_voids, part, pip_knuckle_hinge, pip_ratchet, pip_roller_bearing,
        planetary_gearset, pointed_arch_section, polygon_section, random_part, rect_section,
        regular_polygon_ring, regular_polygon_section, retains_keepout, revolve, ribbed_vase_box,
        rotate_section, rounded_rect_ring, rounded_rect_section, sacrificial_counterbore,
        sdf_rounded_rect, section_difference, section_intersection, section_offset, section_union,
        section_with_holes, single_part, single_shell, snap_fit_hook, spacer, sphere, spur_gear,
        square_grid_points, stadium_section, swept_clearance, swept_prismatic_clearance,
        swept_revolute_clearance, teardrop_hole, teardrop_section, tip_stability,
        translate_section, vase_mode_compatible, watertight, with_printer, within_footprint,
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
        CheckOutcome, CheckStatus, DstMode, DstReport, FilamentUsage, PrintEstimate,
        PrintEstimateConfig, SupportConfig, SupportPoint, SupportReason, SupportResult,
        SupportStats, SupportStyle, VerifyReport, estimate_print, generate_supports, verify_build,
        verify_procedural, verify_procedural_with_extra,
    };
}

/// Custom validator suitable for [`verify::verify_build_with_custom`] and
/// [`verify::verify_procedural_with_extra`]: exports `out.plate` to an in-memory
/// `.3mf` archive at `ValidationLevel::Paranoid` and runs a full round-trip audit
/// ([`export::validate_3mf_bytes`]) verifying meshes, `Metadata/model_settings.config`,
/// and `Metadata/project_settings.config`.
pub fn check_3mf_roundtrip(out: &BuildOutput, _printer: &core::Printer) -> verify::CheckOutcome {
    match export::export_3mf_to_bytes(&out.plate, export::ValidationLevel::Paranoid)
        .and_then(|bytes| export::validate_3mf_bytes(&bytes))
    {
        Ok(audit) => verify::CheckOutcome {
            check_name: "3mf_paranoid_roundtrip".to_string(),
            status: verify::CheckStatus::Pass,
            margin: audit.total_triangles as f64,
            unit: "tris".to_string(),
            region: None,
            culprits: vec![],
            culprit_spans: vec![],
            failing_tris: vec![],
            message: format!(
                "Paranoid 3MF round-trip OK ({} bytes, {} mesh objs, {} tris, {} normal / {} modifier parts, {} model_settings keys, {} project_settings keys)",
                audit.bytes,
                audit.mesh_objects,
                audit.total_triangles,
                audit.normal_parts,
                audit.modifier_parts,
                audit.model_settings_keys,
                audit.project_settings_keys,
            ),
            help: None,
        },
        Err(e) => verify::CheckOutcome {
            check_name: "3mf_paranoid_roundtrip".to_string(),
            status: verify::CheckStatus::Fail,
            margin: -1.0,
            unit: "error".to_string(),
            region: None,
            culprits: vec![],
            culprit_spans: vec![],
            failing_tris: vec![],
            message: format!("3MF Paranoid round-trip failed: {e}"),
            help: Some(
                "inspect mesh manifoldness, ModifierSettings, and CoolingProfile before exporting"
                    .to_string(),
            ),
        },
    }
}
