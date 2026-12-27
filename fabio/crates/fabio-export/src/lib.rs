//! Strict Core 3MF v1.4.0 exporter backed by `lib3mf-core`, plus optional
//! headless OrcaSlicer / PrusaSlicer CLI validation.

use fabio_core::Plate;
use lib3mf_core::model::{
    BuildItem, Component, Components, Geometry, Mesh, Model, Object, ObjectType, ResourceId, Unit,
};
pub use lib3mf_core::validation::ValidationLevel;
use manifold_rust::manifold::Manifold;
use serde::{Deserialize, Serialize};
use std::fs::File;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Error returned during 3MF conversion, validation, or archive writing.
#[derive(Debug, thiserror::Error)]
pub enum ExportError {
    #[error("plate is empty; nothing to export")]
    EmptyPlate,
    #[error("lib3mf error: {0}")]
    Lib3mf(#[from] lib3mf_core::error::Lib3mfError),
    #[error("3MF validation failed at {level:?} with {error_count} error(s): {summary}")]
    ValidationFailed {
        level: ValidationLevel,
        error_count: usize,
        summary: String,
    },
    #[error("3MF archive audit failed: {0}")]
    ArchiveAuditFailed(String),
    #[error("IO error: {0}")]
    Io(#[from] std::io::Error),
}

/// Summary of an exported `.3mf` artifact and validation checks.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ExportReport {
    pub path: PathBuf,
    pub bytes: u64,
    pub object_count: usize,
    pub triangle_count: usize,
    pub validation_level: String,
    pub validation_errors: usize,
    pub validation_warnings: usize,
    pub slicer_check: Option<SlicerCheckResult>,
}

/// Optional result from invoking a local headless slicer CLI.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SlicerCheckResult {
    pub slicer: String,
    pub ok: bool,
    pub estimated_time: Option<String>,
    pub filament_grams: Option<f64>,
    pub warnings: Vec<String>,
    pub stdout_tail: String,
    pub stderr_tail: String,
}

fn manifold_to_3mf_mesh(m: &Manifold) -> Mesh {
    let gl = m.get_mesh_gl64(0);
    let num_prop = gl.num_prop as usize;
    let mut mesh = Mesh::new();
    if num_prop < 3 {
        return mesh;
    }
    let num_verts = gl.vert_properties.len() / num_prop;
    mesh.vertices.reserve(num_verts);
    for v in 0..num_verts {
        let base = v * num_prop;
        let x = gl.vert_properties[base] as f32;
        let y = gl.vert_properties[base + 1] as f32;
        let z = gl.vert_properties[base + 2] as f32;
        mesh.add_vertex(
            if x.is_finite() { x } else { 0.0 },
            if y.is_finite() { y } else { 0.0 },
            if z.is_finite() { z } else { 0.0 },
        );
    }
    let num_tris = gl.tri_verts.len() / 3;
    mesh.triangles.reserve(num_tris);
    for t in 0..num_tris {
        let base = t * 3;
        let a = gl.tri_verts[base] as u32;
        let b = gl.tri_verts[base + 1] as u32;
        let c = gl.tri_verts[base + 2] as u32;
        if a != b && b != c && c != a {
            mesh.add_triangle(a, b, c);
        }
    }
    mesh
}

/// Builds a `lib3mf_core::model::Model` from a [`Plate`] in millimeters.
///
/// Multi-body plates export each sub-body as its own mesh `Object` grouped as
/// `<components>` inside a single composite parent `Object` referenced by one
/// `<build><item>`, preserving locked assembly positions in slicers.
pub fn build_3mf_model(plate: &Plate) -> Result<(Model, usize), ExportError> {
    if plate.items.is_empty() {
        return Err(ExportError::EmptyPlate);
    }

    let mut model = Model {
        unit: Unit::Millimeter,
        ..Default::default()
    };
    model
        .metadata
        .insert("Application".to_string(), "fabio 0.1.0".to_string());

    let mut next_id: u32 = 1;
    let mut child_ids = Vec::new();
    let mut normal_parts: Vec<(u32, String, fabio_core::ModifierSettings)> = Vec::new();
    let mut modifier_parts: Vec<(u32, String, fabio_core::ModifierSettings)> = Vec::new();
    let mut total_tris = 0usize;

    for item in &plate.items {
        let shells = item.manifold.decompose();
        let bodies = if shells.is_empty() {
            vec![(*item.manifold).clone()]
        } else {
            shells
        };

        for (shell_idx, body) in bodies.iter().enumerate() {
            if body.is_empty() {
                continue;
            }
            let mesh = manifold_to_3mf_mesh(body);
            total_tris += mesh.triangles.len();
            let id = ResourceId(next_id);
            next_id += 1;
            let obj_name = if bodies.len() == 1 {
                item.name.clone()
            } else {
                format!("{}_shell{}", item.name, shell_idx + 1)
            };
            model.resources.add_object(Object {
                id,
                object_type: ObjectType::Model,
                name: Some(obj_name.clone()),
                part_number: None,
                uuid: None,
                pid: None,
                pindex: None,
                thumbnail: None,
                geometry: Geometry::Mesh(mesh),
            })?;
            child_ids.push(id);
            normal_parts.push((id.0, obj_name, item.settings.clone()));
        }
    }

    if child_ids.is_empty() {
        return Err(ExportError::EmptyPlate);
    }

    for modifier in &plate.modifiers {
        if modifier.manifold.is_empty() {
            continue;
        }
        let mesh = manifold_to_3mf_mesh(&modifier.manifold);
        if mesh.triangles.is_empty() {
            continue;
        }
        let id = ResourceId(next_id);
        next_id += 1;
        model.resources.add_object(Object {
            id,
            object_type: ObjectType::Model,
            name: Some(modifier.name.clone()),
            part_number: None,
            uuid: None,
            pid: None,
            pindex: None,
            thumbnail: None,
            geometry: Geometry::Mesh(mesh),
        })?;
        child_ids.push(id);
        modifier_parts.push((id.0, modifier.name.clone(), modifier.settings.clone()));
    }

    let root_object_id = if child_ids.len() == 1 {
        model.build.items.push(BuildItem {
            object_id: child_ids[0],
            uuid: None,
            path: None,
            part_number: None,
            transform: Default::default(),
            printable: Some(true),
        });
        child_ids[0].0
    } else {
        let parent_id = ResourceId(next_id);
        let components = Components {
            components: child_ids
                .iter()
                .map(|&object_id| Component {
                    object_id,
                    path: None,
                    uuid: None,
                    transform: Default::default(),
                })
                .collect(),
        };
        model.resources.add_object(Object {
            id: parent_id,
            object_type: ObjectType::Model,
            name: Some("fabio_plate".to_string()),
            part_number: None,
            uuid: None,
            pid: None,
            pindex: None,
            thumbnail: None,
            geometry: Geometry::Components(components),
        })?;
        model.build.items.push(BuildItem {
            object_id: parent_id,
            uuid: None,
            path: None,
            part_number: None,
            transform: Default::default(),
            printable: Some(true),
        });
        parent_id.0
    };

    let has_part_settings = normal_parts.iter().any(|(_, _, s)| !s.is_empty());
    if !modifier_parts.is_empty() || has_part_settings {
        let xml = build_model_settings_xml(root_object_id, &normal_parts, &modifier_parts);
        model.attachments.insert(
            "Metadata/model_settings.config".to_string(),
            xml.into_bytes(),
        );
    }

    if let Some(cooling) = plate.cooling.as_ref().filter(|c| !c.is_empty()) {
        let json = build_project_settings_json(cooling);
        model.attachments.insert(
            "Metadata/project_settings.config".to_string(),
            json.into_bytes(),
        );
    }

    Ok((model, total_tris))
}

fn xml_escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

fn write_modifier_metadata(out: &mut String, settings: &fabio_core::ModifierSettings) {
    if let Some(pct) = settings.sparse_infill_density_pct {
        out.push_str(&format!(
            "      <metadata key=\"sparse_infill_density\" value=\"{}%\"/>\n",
            pct.min(100)
        ));
    }
    if let Some(loops) = settings.wall_loops {
        out.push_str(&format!(
            "      <metadata key=\"wall_loops\" value=\"{loops}\"/>\n"
        ));
    }
    if let Some(pat) = &settings.infill_pattern {
        out.push_str(&format!(
            "      <metadata key=\"sparse_infill_pattern\" value=\"{}\"/>\n",
            xml_escape(pat)
        ));
    }
    if let Some(sup) = settings.enable_support {
        out.push_str(&format!(
            "      <metadata key=\"enable_support\" value=\"{}\"/>\n",
            if sup { 1 } else { 0 }
        ));
    }
    if let Some(spd) = settings.outer_wall_speed_mms {
        out.push_str(&format!(
            "      <metadata key=\"outer_wall_speed\" value=\"{spd}\"/>\n"
        ));
    }
    if let Some(spd) = settings.inner_wall_speed_mms {
        out.push_str(&format!(
            "      <metadata key=\"inner_wall_speed\" value=\"{spd}\"/>\n"
        ));
    }
    if let Some(spd) = settings.bridge_speed_mms {
        out.push_str(&format!(
            "      <metadata key=\"bridge_speed\" value=\"{spd}\"/>\n"
        ));
    }
    if let Some(spd) = settings.overhang_1_4_speed_mms {
        out.push_str(&format!(
            "      <metadata key=\"overhang_1_4_speed\" value=\"{spd}\"/>\n"
        ));
    }
    if let Some(spd) = settings.overhang_2_4_speed_mms {
        out.push_str(&format!(
            "      <metadata key=\"overhang_2_4_speed\" value=\"{spd}\"/>\n"
        ));
    }
    if let Some(spd) = settings.overhang_3_4_speed_mms {
        out.push_str(&format!(
            "      <metadata key=\"overhang_3_4_speed\" value=\"{spd}\"/>\n"
        ));
    }
    if let Some(spd) = settings.overhang_4_4_speed_mms {
        out.push_str(&format!(
            "      <metadata key=\"overhang_4_4_speed\" value=\"{spd}\"/>\n"
        ));
    }
    if let Some(slow) = settings.slow_down_for_curled_perimeters {
        out.push_str(&format!(
            "      <metadata key=\"slow_down_for_curled_perimeters\" value=\"{}\"/>\n",
            if slow { 1 } else { 0 }
        ));
    }
}

fn build_model_settings_xml(
    root_object_id: u32,
    normal_parts: &[(u32, String, fabio_core::ModifierSettings)],
    modifier_parts: &[(u32, String, fabio_core::ModifierSettings)],
) -> String {
    let mut out = String::from("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<config>\n");
    out.push_str(&format!("  <object id=\"{root_object_id}\">\n"));
    out.push_str("    <metadata key=\"name\" value=\"fabio_plate\"/>\n");
    for (id, name, settings) in normal_parts {
        out.push_str(&format!(
            "    <part id=\"{id}\" subtype=\"normal_part\">\n      <metadata key=\"name\" value=\"{}\"/>\n",
            xml_escape(name)
        ));
        write_modifier_metadata(&mut out, settings);
        out.push_str("    </part>\n");
    }
    for (id, name, settings) in modifier_parts {
        out.push_str(&format!(
            "    <part id=\"{id}\" subtype=\"modifier_part\">\n      <metadata key=\"name\" value=\"{}\"/>\n",
            xml_escape(name)
        ));
        write_modifier_metadata(&mut out, settings);
        out.push_str("    </part>\n");
    }
    out.push_str("  </object>\n</config>\n");
    out
}

/// Builds a Bambu Studio / OrcaSlicer `Metadata/project_settings.config` JSON
/// payload containing filament-level cooling, fan, and minimum-layer-time keys.
fn build_project_settings_json(cooling: &fabio_core::CoolingProfile) -> String {
    let mut map = serde_json::Map::new();
    let mut push_arr = |k: &str, v: String| {
        map.insert(k.to_string(), serde_json::Value::Array(vec![v.into()]));
    };
    if let Some(enabled) = cooling.slow_down_for_layer_cooling {
        push_arr(
            "slow_down_for_layer_cooling",
            if enabled { "1" } else { "0" }.to_string(),
        );
    }
    if let Some(secs) = cooling.slow_down_layer_time_s {
        push_arr("slow_down_layer_time", secs.to_string());
    }
    if let Some(spd) = cooling.slow_down_min_speed_mms {
        push_arr("slow_down_min_speed", spd.to_string());
    }
    if let Some(pct) = cooling.fan_min_speed_pct {
        push_arr("fan_min_speed", pct.min(100).to_string());
    }
    if let Some(pct) = cooling.fan_max_speed_pct {
        push_arr("fan_max_speed", pct.min(100).to_string());
    }
    if let Some(pct) = cooling.overhang_fan_speed_pct {
        push_arr("overhang_fan_speed", pct.min(100).to_string());
    }
    if let Some(pct) = cooling.overhang_fan_threshold_pct {
        push_arr("overhang_fan_threshold", format!("{}%", pct.min(100)));
    }
    if let Some(pct) = cooling.additional_cooling_fan_speed_pct {
        push_arr("additional_cooling_fan_speed", pct.min(100).to_string());
    }
    if let Some(layers) = cooling.close_fan_the_first_x_layers {
        push_arr("close_fan_the_first_x_layers", layers.to_string());
    }
    if let Some(layer) = cooling.full_fan_speed_layer {
        push_arr("full_fan_speed_layer", layer.to_string());
    }
    serde_json::to_string_pretty(&serde_json::Value::Object(map))
        .expect("JSON serialization of CoolingProfile map cannot fail")
}

/// Converts, validates, and writes a [`Plate`] to a `.3mf` archive at `path`.
pub fn export_3mf(
    plate: &Plate,
    path: impl AsRef<Path>,
    level: ValidationLevel,
) -> Result<ExportReport, ExportError> {
    let path = path.as_ref().to_path_buf();
    let (model, triangle_count) = build_3mf_model(plate)?;
    let report = model.validate(level);

    if report.has_errors() {
        let errors: Vec<_> = report
            .items
            .iter()
            .filter(|i| {
                matches!(
                    i.severity,
                    lib3mf_core::validation::ValidationSeverity::Error
                )
            })
            .collect();
        let summary = errors
            .iter()
            .take(5)
            .map(|e| e.message.as_str())
            .collect::<Vec<_>>()
            .join("; ");
        return Err(ExportError::ValidationFailed {
            level,
            error_count: errors.len(),
            summary,
        });
    }

    let warning_count = report
        .items
        .iter()
        .filter(|i| {
            matches!(
                i.severity,
                lib3mf_core::validation::ValidationSeverity::Warning
            )
        })
        .count();

    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent)?;
    }

    let mut file = File::create(&path)?;
    model.write(&mut file)?;
    let bytes = std::fs::metadata(&path)?.len();
    let object_count = model.resources.iter_objects().count();

    Ok(ExportReport {
        path,
        bytes,
        object_count,
        triangle_count,
        validation_level: format!("{level:?}"),
        validation_errors: 0,
        validation_warnings: warning_count,
        slicer_check: None,
    })
}

/// Converts, validates, and writes a [`Plate`] to an in-memory `.3mf` ZIP byte vector.
pub fn export_3mf_to_bytes(plate: &Plate, level: ValidationLevel) -> Result<Vec<u8>, ExportError> {
    let (model, _triangle_count) = build_3mf_model(plate)?;
    let report = model.validate(level);
    if report.has_errors() {
        let errors: Vec<_> = report
            .items
            .iter()
            .filter(|i| {
                matches!(
                    i.severity,
                    lib3mf_core::validation::ValidationSeverity::Error
                )
            })
            .collect();
        let summary = errors
            .iter()
            .take(5)
            .map(|e| e.message.as_str())
            .collect::<Vec<_>>()
            .join("; ");
        return Err(ExportError::ValidationFailed {
            level,
            error_count: errors.len(),
            summary,
        });
    }
    let mut cursor = std::io::Cursor::new(Vec::new());
    model.write(&mut cursor)?;
    Ok(cursor.into_inner())
}

/// Deep round-trip audit report for a written `.3mf` archive.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ArchiveAudit {
    pub bytes: usize,
    pub mesh_objects: usize,
    pub total_triangles: usize,
    pub normal_parts: usize,
    pub modifier_parts: usize,
    pub model_settings_keys: usize,
    pub project_settings_keys: usize,
    pub validation_errors: usize,
    pub validation_warnings: usize,
}

/// Re-reads and deeply audits a `.3mf` archive from raw bytes:
/// 1. Opens the ZIP container and parses `3D/3dmodel.model`.
/// 2. Runs `lib3mf-core` `ValidationLevel::Paranoid` on the re-parsed model.
/// 3. Verifies every mesh has finite vertices, non-degenerate triangles, and valid indices.
/// 4. If `Metadata/model_settings.config` is present, parses it with `bambu_config` and
///    verifies every `<part id="...">` resolves to an actual mesh resource in the model.
/// 5. If `Metadata/project_settings.config` is present, parses it as JSON and verifies
///    every entry is a non-empty string array matching Bambu Studio / OrcaSlicer's schema.
pub fn validate_3mf_bytes(bytes: &[u8]) -> Result<ArchiveAudit, ExportError> {
    use lib3mf_core::archive::{ArchiveReader, ZipArchiver, find_model_path};
    use lib3mf_core::parser::parse_model;
    use std::collections::HashSet;
    use std::io::Cursor;

    let mut archiver = ZipArchiver::new(Cursor::new(bytes))
        .map_err(|e| ExportError::ArchiveAuditFailed(format!("zip open failed: {e}")))?;
    let model_path = find_model_path(&mut archiver)
        .map_err(|e| ExportError::ArchiveAuditFailed(format!("model path lookup failed: {e}")))?;
    let model_bytes = archiver
        .read_entry(&model_path)
        .map_err(|e| ExportError::ArchiveAuditFailed(format!("model entry read failed: {e}")))?;
    let model = parse_model(Cursor::new(&model_bytes))
        .map_err(|e| ExportError::ArchiveAuditFailed(format!("3MF XML parse failed: {e}")))?;

    let report = model.validate(ValidationLevel::Paranoid);
    let validation_errors = report
        .items
        .iter()
        .filter(|i| {
            matches!(
                i.severity,
                lib3mf_core::validation::ValidationSeverity::Error
            )
        })
        .count();
    let validation_warnings = report
        .items
        .iter()
        .filter(|i| {
            matches!(
                i.severity,
                lib3mf_core::validation::ValidationSeverity::Warning
            )
        })
        .count();
    if validation_errors > 0 {
        let summary = report
            .items
            .iter()
            .filter(|i| {
                matches!(
                    i.severity,
                    lib3mf_core::validation::ValidationSeverity::Error
                )
            })
            .take(5)
            .map(|i| i.message.as_str())
            .collect::<Vec<_>>()
            .join("; ");
        return Err(ExportError::ValidationFailed {
            level: ValidationLevel::Paranoid,
            error_count: validation_errors,
            summary,
        });
    }

    let mut mesh_ids: HashSet<u32> = HashSet::new();
    let mut total_triangles = 0usize;
    for obj in model.resources.iter_objects() {
        if let Geometry::Mesh(m) = &obj.geometry {
            mesh_ids.insert(obj.id.0);
            if m.vertices.is_empty() || m.triangles.is_empty() {
                return Err(ExportError::ArchiveAuditFailed(format!(
                    "mesh object {} has empty vertices or triangles",
                    obj.id.0
                )));
            }
            for (vi, v) in m.vertices.iter().enumerate() {
                if !v.x.is_finite() || !v.y.is_finite() || !v.z.is_finite() {
                    return Err(ExportError::ArchiveAuditFailed(format!(
                        "mesh object {} vertex {vi} has non-finite coordinate",
                        obj.id.0
                    )));
                }
            }
            for (ti, t) in m.triangles.iter().enumerate() {
                if t.v1 == t.v2 || t.v2 == t.v3 || t.v3 == t.v1 {
                    return Err(ExportError::ArchiveAuditFailed(format!(
                        "mesh object {} triangle {ti} is degenerate",
                        obj.id.0
                    )));
                }
                if t.v1 as usize >= m.vertices.len()
                    || t.v2 as usize >= m.vertices.len()
                    || t.v3 as usize >= m.vertices.len()
                {
                    return Err(ExportError::ArchiveAuditFailed(format!(
                        "mesh object {} triangle {ti} has out-of-bounds vertex index",
                        obj.id.0
                    )));
                }
            }
            total_triangles += m.triangles.len();
        }
    }

    if mesh_ids.is_empty() {
        return Err(ExportError::ArchiveAuditFailed(
            "3MF archive contains zero mesh objects".to_string(),
        ));
    }

    let mut normal_parts = 0usize;
    let mut modifier_parts = 0usize;
    let mut model_settings_keys = 0usize;
    if let Ok(xml_bytes) = archiver.read_entry("Metadata/model_settings.config") {
        let parsed =
            lib3mf_core::parser::bambu_config::parse_model_settings(&xml_bytes).map_err(|e| {
                ExportError::ArchiveAuditFailed(format!(
                    "Metadata/model_settings.config parse failed: {e}"
                ))
            })?;
        for obj in &parsed.objects {
            for part in &obj.parts {
                if !mesh_ids.contains(&part.id) {
                    return Err(ExportError::ArchiveAuditFailed(format!(
                        "model_settings.config references part id {} which is not a mesh object in 3D/3dmodel.model",
                        part.id
                    )));
                }
                match part.subtype {
                    lib3mf_core::model::stats::PartSubtype::NormalPart => normal_parts += 1,
                    lib3mf_core::model::stats::PartSubtype::ModifierPart => modifier_parts += 1,
                    _ => {}
                }
                model_settings_keys += part.print_overrides.len();
            }
        }
    }

    let mut project_settings_keys = 0usize;
    if let Ok(json_bytes) = archiver.read_entry("Metadata/project_settings.config") {
        let val: serde_json::Value = serde_json::from_slice(&json_bytes).map_err(|e| {
            ExportError::ArchiveAuditFailed(format!(
                "Metadata/project_settings.config JSON parse failed: {e}"
            ))
        })?;
        let obj = val.as_object().ok_or_else(|| {
            ExportError::ArchiveAuditFailed(
                "Metadata/project_settings.config root must be a JSON object".to_string(),
            )
        })?;
        for (k, v) in obj {
            let arr = v.as_array().ok_or_else(|| {
                ExportError::ArchiveAuditFailed(format!(
                    "project_settings.config key '{k}' must be a string array"
                ))
            })?;
            if arr.is_empty() || !arr.iter().all(|e| e.is_string()) {
                return Err(ExportError::ArchiveAuditFailed(format!(
                    "project_settings.config key '{k}' must be a non-empty array of strings"
                )));
            }
            project_settings_keys += 1;
        }
    }

    Ok(ArchiveAudit {
        bytes: bytes.len(),
        mesh_objects: mesh_ids.len(),
        total_triangles,
        normal_parts,
        modifier_parts,
        model_settings_keys,
        project_settings_keys,
        validation_errors,
        validation_warnings,
    })
}

/// Re-reads and deeply audits a `.3mf` archive on disk via [`validate_3mf_bytes`].
pub fn validate_3mf_archive(path: impl AsRef<Path>) -> Result<ArchiveAudit, ExportError> {
    let bytes = std::fs::read(path)?;
    validate_3mf_bytes(&bytes)
}

/// Exports a [`Plate`] as a watertight binary STL file in millimeters.
pub fn export_stl(plate: &Plate, path: impl AsRef<Path>) -> Result<ExportReport, ExportError> {
    use std::io::Write;

    if plate.items.is_empty() {
        return Err(ExportError::EmptyPlate);
    }
    let m = plate.combined_manifold();
    if m.is_empty() {
        return Err(ExportError::EmptyPlate);
    }
    let gl = m.get_mesh_gl64(0);
    let np = gl.num_prop as usize;
    let num_tris = gl.tri_verts.len() / 3;
    if np < 3 || num_tris == 0 {
        return Err(ExportError::EmptyPlate);
    }

    let path = path.as_ref().to_path_buf();
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent)?;
    }

    let mut buf = Vec::with_capacity(84 + num_tris * 50);
    let mut header = [0u8; 80];
    let tag = b"fabio binary STL (millimeters)";
    header[..tag.len()].copy_from_slice(tag);
    buf.extend_from_slice(&header);
    buf.extend_from_slice(&(num_tris as u32).to_le_bytes());

    let vert = |idx: usize| -> [f32; 3] {
        let base = idx * np;
        [
            gl.vert_properties[base] as f32,
            gl.vert_properties[base + 1] as f32,
            gl.vert_properties[base + 2] as f32,
        ]
    };

    for t in 0..num_tris {
        let b = t * 3;
        let a = vert(gl.tri_verts[b] as usize);
        let bv = vert(gl.tri_verts[b + 1] as usize);
        let c = vert(gl.tri_verts[b + 2] as usize);
        let e1 = [bv[0] - a[0], bv[1] - a[1], bv[2] - a[2]];
        let e2 = [c[0] - a[0], c[1] - a[1], c[2] - a[2]];
        let mut n = [
            e1[1] * e2[2] - e1[2] * e2[1],
            e1[2] * e2[0] - e1[0] * e2[2],
            e1[0] * e2[1] - e1[1] * e2[0],
        ];
        let len = (n[0] * n[0] + n[1] * n[1] + n[2] * n[2]).sqrt();
        if len > 1e-12 {
            n[0] /= len;
            n[1] /= len;
            n[2] /= len;
        }
        for v in [n, a, bv, c] {
            for comp in v {
                buf.extend_from_slice(&comp.to_le_bytes());
            }
        }
        buf.extend_from_slice(&0u16.to_le_bytes());
    }

    let mut f = File::create(&path)?;
    f.write_all(&buf)?;
    let bytes = buf.len() as u64;

    Ok(ExportReport {
        path,
        bytes,
        object_count: plate.items.len(),
        triangle_count: num_tris,
        validation_level: "BinarySTL".to_string(),
        validation_errors: 0,
        validation_warnings: 0,
        slicer_check: None,
    })
}

fn parse_slicer_output(stdout: &str, stderr: &str) -> (Option<String>, Option<f64>, Vec<String>) {
    let mut est_time = None;
    let mut grams = None;
    let mut warnings = Vec::new();
    for line in stdout.lines().chain(stderr.lines()) {
        let lower = line.to_ascii_lowercase();
        if (lower.contains("warning") || lower.contains("floating")) && warnings.len() < 10 {
            warnings.push(line.trim().to_string());
        }
        if est_time.is_none()
            && (lower.contains("estimated printing time") || lower.contains("print time"))
            && let Some((_, rhs)) = line.split_once(':')
        {
            let val = rhs.trim();
            if !val.is_empty() {
                est_time = Some(val.to_string());
            }
        }
        if grams.is_none()
            && (lower.contains("filament used [g]") || lower.contains("total filament weight"))
            && let Some((_, rhs)) = line.split_once(':')
        {
            let num: String = rhs
                .chars()
                .skip_while(|c| !c.is_ascii_digit() && *c != '.')
                .take_while(|c| c.is_ascii_digit() || *c == '.')
                .collect();
            if let Ok(g) = num.parse::<f64>() {
                grams = Some(g);
            }
        }
    }
    (est_time, grams, warnings)
}

/// Attempts to invoke a local headless slicer CLI (`orca-slicer` or `prusa-slicer`)
/// against `three_mf_path`. Returns `None` if no supported slicer binary is on `PATH`.
pub fn run_slicer_check(three_mf_path: &Path, profile: Option<&Path>) -> Option<SlicerCheckResult> {
    for bin in ["orca-slicer", "prusa-slicer"] {
        let mut cmd = Command::new(bin);
        if bin == "orca-slicer" {
            cmd.arg("--slice")
                .arg("1")
                .arg("--arrange")
                .arg("0")
                .arg("--export-statistics");
        } else {
            cmd.arg("--export-gcode").arg("--dont-arrange");
        }
        if let Some(prof) = profile {
            cmd.arg("--load").arg(prof);
        }
        cmd.arg(three_mf_path);
        match cmd.output() {
            Ok(out) => {
                let stdout_s = String::from_utf8_lossy(&out.stdout);
                let stderr_s = String::from_utf8_lossy(&out.stderr);
                let (estimated_time, filament_grams, warnings) =
                    parse_slicer_output(&stdout_s, &stderr_s);
                let tail = |s: &str| -> String {
                    s.lines()
                        .rev()
                        .take(15)
                        .collect::<Vec<_>>()
                        .into_iter()
                        .rev()
                        .collect::<Vec<_>>()
                        .join("\n")
                };
                return Some(SlicerCheckResult {
                    slicer: bin.to_string(),
                    ok: out.status.success(),
                    estimated_time,
                    filament_grams,
                    warnings,
                    stdout_tail: tail(&stdout_s),
                    stderr_tail: tail(&stderr_s),
                });
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => {
                return Some(SlicerCheckResult {
                    slicer: bin.to_string(),
                    ok: false,
                    estimated_time: None,
                    filament_grams: None,
                    warnings: vec![e.to_string()],
                    stdout_tail: String::new(),
                    stderr_tail: e.to_string(),
                });
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use fabio_core::{BuildOutput, OnBed, Placement, Plate, Shape, UnitExt, cuboid};

    #[test]
    fn exports_valid_strict_and_paranoid_3mf_for_two_part_plate() {
        let out = BuildOutput::eval(vec![], || {
            let base = cuboid(30.mm(), 20.mm(), 6.mm()).named("enclosure_base");
            let lid = cuboid(30.mm(), 20.mm(), 3.mm()).named("enclosure_lid");
            let plate = Plate::new()
                .place(base, OnBed)
                .place(lid, Placement::RightOf { gap: 5.mm() });
            BuildOutput::from_plate(plate)
        });
        let tmp = std::env::temp_dir().join("fabio_test_two_part.3mf");
        let rep = export_3mf(&out.plate, &tmp, ValidationLevel::Paranoid)
            .expect("Paranoid 3MF export should succeed");
        assert!(rep.bytes > 0);
        // Two mesh objects + one composite parent object.
        assert_eq!(rep.object_count, 3);
        assert_eq!(rep.validation_errors, 0);
        let _ = std::fs::remove_file(&tmp);
    }

    #[test]
    fn exports_valid_binary_stl() {
        let out = BuildOutput::eval(vec![], || {
            let b = cuboid(20.mm(), 10.mm(), 5.mm()).named("block");
            BuildOutput::from_plate(Plate::new().place(b, OnBed))
        });
        let tmp = std::env::temp_dir().join("fabio_test_block.stl");
        let rep = export_stl(&out.plate, &tmp).expect("STL export should succeed");
        assert_eq!(rep.triangle_count, 12);
        assert_eq!(rep.bytes, 84 + 12 * 50);
        let _ = std::fs::remove_file(&tmp);
    }

    #[test]
    fn exports_3mf_with_modifier_volumes_and_bambu_model_settings() {
        let out = BuildOutput::eval(vec![], || {
            let bracket = cuboid(40.mm(), 20.mm(), 8.mm()).named("wall_bracket");
            let boss_zone = cuboid(12.mm(), 12.mm(), 8.mm())
                .translate(10.mm(), 0.mm(), 0.mm())
                .named("bolt_boss_reinforcement");
            let plate = Plate::new().place(bracket, OnBed).add_modifier_for_last(
                boss_zone,
                fabio_core::ModifierSettings::solid_reinforcement(),
            );
            BuildOutput::from_plate(plate)
        });

        let (model, _) = build_3mf_model(&out.plate).expect("build_3mf_model should succeed");
        let xml_bytes = model
            .attachments
            .get("Metadata/model_settings.config")
            .expect("Metadata/model_settings.config attachment should be present");
        let parsed = lib3mf_core::parser::bambu_config::parse_model_settings(xml_bytes)
            .expect("model_settings.config should parse cleanly");
        assert_eq!(parsed.objects.len(), 1);
        let parts = &parsed.objects[0].parts;
        assert_eq!(parts.len(), 2);
        assert_eq!(
            parts[1].subtype,
            lib3mf_core::model::stats::PartSubtype::ModifierPart
        );
        assert_eq!(
            parts[1]
                .print_overrides
                .get("sparse_infill_density")
                .map(String::as_str),
            Some("100%")
        );
        assert_eq!(
            parts[1]
                .print_overrides
                .get("wall_loops")
                .map(String::as_str),
            Some("5")
        );

        let tmp = std::env::temp_dir().join("fabio_test_modifier_plate.3mf");
        let rep = export_3mf(&out.plate, &tmp, ValidationLevel::Paranoid)
            .expect("Paranoid 3MF export with modifier volume should succeed");
        assert!(rep.bytes > 0);
        assert_eq!(rep.validation_errors, 0);
        let _ = std::fs::remove_file(&tmp);
    }

    #[test]
    fn exports_3mf_with_per_part_support_settings_interface_slowdown_and_cooling() {
        let out = BuildOutput::eval(vec![], || {
            let part = cuboid(30.mm(), 20.mm(), 15.mm()).named("overhang_part");
            let sup = cuboid(6.mm(), 6.mm(), 10.mm())
                .translate(10.mm(), 0.mm(), 0.mm())
                .named("fabio_native_supports");
            let zone = cuboid(10.mm(), 10.mm(), 2.mm())
                .translate(10.mm(), 0.mm(), 10.mm())
                .named("fabio_support_interface_slowdown");
            let plate = Plate::new()
                .place(part, OnBed)
                .place_with_settings(
                    sup,
                    OnBed,
                    fabio_core::ModifierSettings::native_support_body(),
                )
                .add_modifier(
                    zone,
                    fabio_core::RigidTransform::IDENTITY,
                    fabio_core::ModifierSettings::support_interface_slowdown(),
                )
                .with_cooling(fabio_core::CoolingProfile::pla_overhang_heavy());
            BuildOutput::from_plate(plate)
        });

        let (model, _) = build_3mf_model(&out.plate).expect("build_3mf_model should succeed");

        // 1. Verify Metadata/model_settings.config has both per-part normal_part overrides
        //    and interface-zone modifier_part speed/overhang slowdown overrides.
        let xml_bytes = model
            .attachments
            .get("Metadata/model_settings.config")
            .expect("Metadata/model_settings.config should be present");
        let parsed = lib3mf_core::parser::bambu_config::parse_model_settings(xml_bytes)
            .expect("model_settings.config should parse cleanly");
        assert_eq!(parsed.objects.len(), 1);
        let parts = &parsed.objects[0].parts;
        assert_eq!(parts.len(), 3);

        // Support mesh (normal_part) disables auto-supports and uses 1 wall / 0% infill / 45 mm/s.
        assert_eq!(
            parts[1].subtype,
            lib3mf_core::model::stats::PartSubtype::NormalPart
        );
        assert_eq!(
            parts[1]
                .print_overrides
                .get("enable_support")
                .map(String::as_str),
            Some("0")
        );
        assert_eq!(
            parts[1]
                .print_overrides
                .get("wall_loops")
                .map(String::as_str),
            Some("1")
        );
        assert_eq!(
            parts[1]
                .print_overrides
                .get("outer_wall_speed")
                .map(String::as_str),
            Some("45")
        );

        // Interface slowdown modifier volume slows down bridges and steep overhangs.
        assert_eq!(
            parts[2].subtype,
            lib3mf_core::model::stats::PartSubtype::ModifierPart
        );
        assert_eq!(
            parts[2]
                .print_overrides
                .get("bridge_speed")
                .map(String::as_str),
            Some("20")
        );
        assert_eq!(
            parts[2]
                .print_overrides
                .get("overhang_4_4_speed")
                .map(String::as_str),
            Some("10")
        );
        assert_eq!(
            parts[2]
                .print_overrides
                .get("slow_down_for_curled_perimeters")
                .map(String::as_str),
            Some("1")
        );

        // 2. Verify Metadata/project_settings.config JSON contains cooling / fan / min layer time.
        let proj_bytes = model
            .attachments
            .get("Metadata/project_settings.config")
            .expect("Metadata/project_settings.config should be present");
        let proj: serde_json::Value = serde_json::from_slice(proj_bytes)
            .expect("project_settings.config should be valid JSON");
        assert_eq!(
            proj["slow_down_for_layer_cooling"],
            serde_json::json!(["1"])
        );
        assert_eq!(proj["slow_down_layer_time"], serde_json::json!(["12"]));
        assert_eq!(proj["slow_down_min_speed"], serde_json::json!(["15"]));
        assert_eq!(proj["overhang_fan_speed"], serde_json::json!(["100"]));
        assert_eq!(proj["overhang_fan_threshold"], serde_json::json!(["10%"]));
        assert_eq!(
            proj["additional_cooling_fan_speed"],
            serde_json::json!(["70"])
        );

        // 3. Full Paranoid 3MF archive validation.
        let tmp = std::env::temp_dir().join("fabio_test_supports_cooling.3mf");
        let rep = export_3mf(&out.plate, &tmp, ValidationLevel::Paranoid)
            .expect("Paranoid 3MF export with supports + cooling should succeed");
        assert!(rep.bytes > 0);
        assert_eq!(rep.validation_errors, 0);
        let _ = std::fs::remove_file(&tmp);
    }
}
