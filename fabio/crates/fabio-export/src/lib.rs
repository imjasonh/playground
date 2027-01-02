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

fn manifold_has_internal_cavity(shells: &[Manifold]) -> bool {
    shells.iter().any(|s| {
        let gl = s.get_mesh_gl64(0);
        let np = gl.num_prop as usize;
        if np < 3 {
            return false;
        }
        let mut vol6 = 0.0;
        for tri in gl.tri_verts.as_chunks::<3>().0 {
            let i0 = tri[0] as usize * np;
            let i1 = tri[1] as usize * np;
            let i2 = tri[2] as usize * np;
            let a = [
                gl.vert_properties[i0],
                gl.vert_properties[i0 + 1],
                gl.vert_properties[i0 + 2],
            ];
            let b = [
                gl.vert_properties[i1],
                gl.vert_properties[i1 + 1],
                gl.vert_properties[i1 + 2],
            ];
            let c = [
                gl.vert_properties[i2],
                gl.vert_properties[i2 + 1],
                gl.vert_properties[i2 + 2],
            ];
            let cx = b[1] * c[2] - b[2] * c[1];
            let cy = b[2] * c[0] - b[0] * c[2];
            let cz = b[0] * c[1] - b[1] * c[0];
            vol6 += a[0] * cx + a[1] * cy + a[2] * cz;
        }
        vol6 < 0.0
    })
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

    let has_multicolor_items = plate.has_multiple_item_colors();
    let has_non_default_slot = plate
        .items
        .iter()
        .any(|i| i.filament.as_ref().is_some_and(|f| f.slot > 1));
    let emit_extruder_slots = has_multicolor_items || has_non_default_slot;
    let has_slicer_overrides = !plate.modifiers.is_empty()
        || plate.items.iter().any(|i| !i.settings.is_empty())
        || emit_extruder_slots;

    let mut total_tris = 0usize;

    if has_slicer_overrides {
        // Slic3r / PrusaSlicer / OrcaSlicer / Bambu Studio universal multi-volume format:
        // concatenate all ModelPart and ParameterModifier meshes into a single <object id="1">
        // with exact triangle index ranges in `Metadata/Slic3r_PE_model.config` so every
        // slicer recognizes modifiers as ParameterModifier volumes and multi-color parts
        // with their assigned AMS/MMU `extruder` slot.
        model
            .metadata
            .insert("slic3rpe:Version3mf".to_string(), "1".to_string());

        let mut merged = Mesh::new();
        let mut volumes: Vec<Slic3rVolume> = Vec::new();

        let mut append_mesh = |mesh: &Mesh,
                               name: String,
                               is_modifier: bool,
                               settings: fabio_core::ModifierSettings,
                               extruder_slot: Option<u8>| {
            if mesh.triangles.is_empty() {
                return;
            }
            let v_offset = merged.vertices.len() as u32;
            let t_start = merged.triangles.len();
            merged.vertices.extend_from_slice(&mesh.vertices);
            for tri in &mesh.triangles {
                merged.add_triangle(tri.v1 + v_offset, tri.v2 + v_offset, tri.v3 + v_offset);
            }
            let t_end = merged.triangles.len() - 1;
            volumes.push(Slic3rVolume {
                name,
                first_id: t_start,
                last_id: t_end,
                is_modifier,
                settings,
                extruder_slot,
            });
        };

        let mut has_normal = false;
        for item in &plate.items {
            let shells = item.manifold.decompose();
            let bodies = if shells.is_empty() || manifold_has_internal_cavity(&shells) {
                vec![(*item.manifold).clone()]
            } else {
                shells
            };
            let slot = if emit_extruder_slots {
                Some(item.filament.as_ref().map(|f| f.slot).unwrap_or(1))
            } else {
                None
            };
            for (shell_idx, body) in bodies.iter().enumerate() {
                if body.is_empty() {
                    continue;
                }
                let mesh = manifold_to_3mf_mesh(body);
                if mesh.triangles.is_empty() {
                    continue;
                }
                has_normal = true;
                total_tris += mesh.triangles.len();
                let obj_name = if bodies.len() == 1 {
                    item.name.clone()
                } else {
                    format!("{}_shell{}", item.name, shell_idx + 1)
                };
                append_mesh(&mesh, obj_name, false, item.settings.clone(), slot);
            }
        }

        if !has_normal {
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
            total_tris += mesh.triangles.len();
            append_mesh(
                &mesh,
                modifier.name.clone(),
                true,
                modifier.settings.clone(),
                None,
            );
        }

        let root_id = ResourceId(1);
        model.resources.add_object(Object {
            id: root_id,
            object_type: ObjectType::Model,
            name: Some("fabio_plate".to_string()),
            part_number: None,
            uuid: None,
            pid: None,
            pindex: None,
            thumbnail: None,
            geometry: Geometry::Mesh(merged),
        })?;
        model.build.items.push(BuildItem {
            object_id: root_id,
            uuid: None,
            path: None,
            part_number: None,
            transform: Default::default(),
            printable: Some(true),
        });

        let slic3r_xml = build_slic3r_model_config_xml(root_id.0, &volumes);
        model.attachments.insert(
            "Metadata/Slic3r_PE_model.config".to_string(),
            slic3r_xml.into_bytes(),
        );
    } else {
        let mut next_id: u32 = 1;
        let mut child_ids = Vec::new();

        for item in &plate.items {
            let shells = item.manifold.decompose();
            let bodies = if shells.is_empty() || manifold_has_internal_cavity(&shells) {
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
                    name: Some(obj_name),
                    part_number: None,
                    uuid: None,
                    pid: None,
                    pindex: None,
                    thumbnail: None,
                    geometry: Geometry::Mesh(mesh),
                })?;
                child_ids.push(id);
            }
        }

        if child_ids.is_empty() {
            return Err(ExportError::EmptyPlate);
        }

        if child_ids.len() == 1 {
            model.build.items.push(BuildItem {
                object_id: child_ids[0],
                uuid: None,
                path: None,
                part_number: None,
                transform: Default::default(),
                printable: Some(true),
            });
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
        }
    }

    let printer = fabio_core::Printer::current();
    let effective_swaps = plate.effective_color_changes(&printer);
    let cooling = plate.cooling.as_ref().filter(|c| !c.is_empty());
    let vase_mode = plate.vase_mode.as_ref();
    let palette = if emit_extruder_slots || !effective_swaps.is_empty() {
        plate.filament_palette()
    } else {
        Vec::new()
    };
    if cooling.is_some() || vase_mode.is_some() || !palette.is_empty() {
        let json = build_project_settings_json(cooling, vase_mode, &palette);
        model.attachments.insert(
            "Metadata/project_settings.config".to_string(),
            json.into_bytes(),
        );
    }
    if let Some(vm) = vase_mode {
        let ini = build_slic3r_vase_config_ini(vm);
        model
            .attachments
            .insert("Metadata/Slic3r_PE.config".to_string(), ini.into_bytes());
    }
    if !plate.inserts.is_empty() || !effective_swaps.is_empty() {
        let pauses = plate.coalesced_pauses(&printer);
        if !pauses.is_empty() || !effective_swaps.is_empty() {
            let xml = build_custom_gcode_per_print_z_xml(&pauses, &effective_swaps, &printer);
            let bytes = xml.into_bytes();
            model.attachments.insert(
                "Metadata/Prusa_Slicer_custom_gcode_per_print_z.xml".to_string(),
                bytes.clone(),
            );
            model
                .attachments
                .insert("Metadata/custom_gcode_per_print_z.xml".to_string(), bytes);
        }
    }

    Ok((model, total_tris))
}

fn xml_escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

fn write_slic3r_volume_metadata(out: &mut String, settings: &fabio_core::ModifierSettings) {
    if let Some(pct) = settings.sparse_infill_density_pct {
        out.push_str(&format!(
            "      <metadata type=\"volume\" key=\"fill_density\" value=\"{}%\"/>\n",
            pct.min(100)
        ));
    }
    if let Some(loops) = settings.wall_loops {
        out.push_str(&format!(
            "      <metadata type=\"volume\" key=\"perimeters\" value=\"{loops}\"/>\n"
        ));
    }
    if let Some(pat) = &settings.infill_pattern {
        out.push_str(&format!(
            "      <metadata type=\"volume\" key=\"fill_pattern\" value=\"{}\"/>\n",
            xml_escape(pat)
        ));
    }
    if let Some(sup) = settings.enable_support {
        out.push_str(&format!(
            "      <metadata type=\"volume\" key=\"support_material\" value=\"{}\"/>\n",
            if sup { 1 } else { 0 }
        ));
    }
    if let Some(spd) = settings.outer_wall_speed_mms {
        out.push_str(&format!(
            "      <metadata type=\"volume\" key=\"external_perimeter_speed\" value=\"{spd}\"/>\n"
        ));
    }
    if let Some(spd) = settings.inner_wall_speed_mms {
        out.push_str(&format!(
            "      <metadata type=\"volume\" key=\"perimeter_speed\" value=\"{spd}\"/>\n"
        ));
    }
    if let Some(spd) = settings.bridge_speed_mms {
        out.push_str(&format!(
            "      <metadata type=\"volume\" key=\"bridge_speed\" value=\"{spd}\"/>\n"
        ));
    }
    if let Some(spd) = settings.overhang_1_4_speed_mms {
        out.push_str(&format!(
            "      <metadata type=\"volume\" key=\"overhang_speed_0\" value=\"{spd}\"/>\n"
        ));
    }
    if let Some(spd) = settings.overhang_2_4_speed_mms {
        out.push_str(&format!(
            "      <metadata type=\"volume\" key=\"overhang_speed_1\" value=\"{spd}\"/>\n"
        ));
    }
    if let Some(spd) = settings.overhang_3_4_speed_mms {
        out.push_str(&format!(
            "      <metadata type=\"volume\" key=\"overhang_speed_2\" value=\"{spd}\"/>\n"
        ));
    }
    if let Some(spd) = settings.overhang_4_4_speed_mms {
        out.push_str(&format!(
            "      <metadata type=\"volume\" key=\"overhang_speed_3\" value=\"{spd}\"/>\n"
        ));
    }
}

struct Slic3rVolume {
    name: String,
    first_id: usize,
    last_id: usize,
    is_modifier: bool,
    settings: fabio_core::ModifierSettings,
    extruder_slot: Option<u8>,
}

fn build_slic3r_model_config_xml(root_object_id: u32, volumes: &[Slic3rVolume]) -> String {
    let mut out = String::from("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<config>\n");
    out.push_str(&format!(
        "  <object id=\"{root_object_id}\" instances_count=\"1\">\n"
    ));
    out.push_str("    <metadata type=\"object\" key=\"name\" value=\"fabio_plate\"/>\n");
    for v in volumes {
        out.push_str(&format!(
            "    <volume firstid=\"{}\" lastid=\"{}\">\n",
            v.first_id, v.last_id
        ));
        out.push_str(&format!(
            "      <metadata type=\"volume\" key=\"name\" value=\"{}\"/>\n",
            xml_escape(&v.name)
        ));
        if v.is_modifier {
            out.push_str("      <metadata type=\"volume\" key=\"modifier\" value=\"1\"/>\n");
            out.push_str(
                "      <metadata type=\"volume\" key=\"volume_type\" value=\"ParameterModifier\"/>\n",
            );
        } else {
            out.push_str(
                "      <metadata type=\"volume\" key=\"volume_type\" value=\"ModelPart\"/>\n",
            );
        }
        if let Some(slot) = v.extruder_slot {
            out.push_str(&format!(
                "      <metadata type=\"volume\" key=\"extruder\" value=\"{slot}\"/>\n"
            ));
        }
        write_slic3r_volume_metadata(&mut out, &v.settings);
        out.push_str("    </volume>\n");
    }
    out.push_str("  </object>\n</config>\n");
    out
}

/// Builds a Bambu Studio / OrcaSlicer `Metadata/project_settings.config` JSON
/// payload containing filament-level cooling overrides, Spiral Vase Mode settings,
/// and/or multi-color AMS/MMU filament palette entries.
fn build_project_settings_json(
    cooling: Option<&fabio_core::CoolingProfile>,
    vase_mode: Option<&fabio_core::VaseModeConfig>,
    palette: &[fabio_core::Filament],
) -> String {
    let mut map = serde_json::Map::new();
    let mut push_arr = |k: &str, v: String| {
        map.insert(k.to_string(), serde_json::Value::Array(vec![v.into()]));
    };
    if let Some(cooling) = cooling {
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
    }
    if let Some(vm) = vase_mode {
        map.insert(
            "spiral_mode".to_string(),
            serde_json::Value::String("1".to_string()),
        );
        map.insert(
            "spiral_mode_smooth".to_string(),
            serde_json::Value::String(if vm.smooth_spiral { "1" } else { "0" }.to_string()),
        );
        map.insert(
            "wall_loops".to_string(),
            serde_json::Value::String("1".to_string()),
        );
        map.insert(
            "top_shell_layers".to_string(),
            serde_json::Value::String("0".to_string()),
        );
        map.insert(
            "bottom_shell_layers".to_string(),
            serde_json::Value::String(vm.bottom_solid_layers.to_string()),
        );
        map.insert(
            "sparse_infill_density".to_string(),
            serde_json::Value::String("0%".to_string()),
        );
        map.insert(
            "outer_wall_line_width".to_string(),
            serde_json::Value::String(format!("{:.3}", vm.outer_wall_line_width.as_mm_f64())),
        );
        map.insert(
            "layer_height".to_string(),
            serde_json::Value::String(format!("{:.3}", vm.layer_height.as_mm_f64())),
        );
    }
    if !palette.is_empty() {
        let max_slot = palette.iter().map(|f| f.slot).max().unwrap_or(1).max(1) as usize;
        let mut colours = vec![serde_json::Value::String("#CCCCCC".to_string()); max_slot];
        let mut types = vec![serde_json::Value::String("PLA".to_string()); max_slot];
        for f in palette {
            let idx = f.slot.saturating_sub(1) as usize;
            if idx < max_slot {
                colours[idx] = serde_json::Value::String(f.hex());
                types[idx] = serde_json::Value::String(f.material.clone());
            }
        }
        map.insert(
            "filament_colour".to_string(),
            serde_json::Value::Array(colours),
        );
        map.insert("filament_type".to_string(), serde_json::Value::Array(types));
    }
    serde_json::to_string_pretty(&serde_json::Value::Object(map))
        .expect("JSON serialization of project_settings map cannot fail")
}

/// Builds a PrusaSlicer / SuperSlicer `Metadata/Slic3r_PE.config` INI payload
/// enabling Spiral Vase Mode with matching wall width and bottom solid layers.
fn build_slic3r_vase_config_ini(vm: &fabio_core::VaseModeConfig) -> String {
    format!(
        "; generated by fabio\n\
         ; spiral_vase = 1\n\
         ; perimeters = 1\n\
         ; top_solid_layers = 0\n\
         ; bottom_solid_layers = {}\n\
         ; fill_density = 0%\n\
         ; external_perimeter_extrusion_width = {:.3}\n\
         ; layer_height = {:.3}\n",
        vm.bottom_solid_layers,
        vm.outer_wall_line_width.as_mm_f64(),
        vm.layer_height.as_mm_f64(),
    )
}

/// Builds a PrusaSlicer / OrcaSlicer / Bambu Studio `custom_gcode_per_print_z.xml`
/// payload emitting native `ColorChange` (`type="0"`, `M600`) and `PausePrint` (`type="1"`, `M601`)
/// markers sorted by `print_z`.
///
/// PrusaSlicer applies each event *before* extruding the layer whose top is at `print_z`, so a
/// [`ColorChange`] transitioning above `snapped_z` is emitted at `snapped_z + layer_height`.
fn build_custom_gcode_per_print_z_xml(
    pauses: &[fabio_core::PauseLayer],
    color_changes: &[fabio_core::ColorChange],
    printer: &fabio_core::Printer,
) -> String {
    let layer_h_um = printer.layer_h.um().max(50);
    // Tuple: (z_um, type_id, extruder, color_hex, extra_msg)
    // PrusaSlicer CustomGCode::Type: ColorChange = 0, PausePrint = 1, ToolChange = 2.
    let mut entries: Vec<(i64, u8, u8, String, String)> = Vec::new();
    for p in pauses {
        entries.push((
            (p.print_z_mm * 1000.0).round() as i64,
            1,
            1,
            String::new(),
            p.message.clone(),
        ));
    }
    for cc in color_changes {
        let snapped = cc.snapped_z(printer);
        let first_new_layer_top_um = snapped.um() + layer_h_um;
        entries.push((
            first_new_layer_top_um,
            0,
            cc.filament.slot.max(1),
            cc.filament.hex(),
            cc.prompt(),
        ));
    }
    entries.sort_by_key(|e| (e.0, e.1));

    let mut out = String::from(
        "<?xml version=\"1.0\" encoding=\"utf-8\"?>\n<custom_gcodes_per_print_z>\n  <mode value=\"SingleExtruder\"/>\n",
    );
    for (z_um, typ, ext, color, extra) in entries {
        let z_mm = (z_um as f64) / 1000.0;
        out.push_str(&format!(
            "  <code print_z=\"{z_mm:.3}\" type=\"{typ}\" extruder=\"{ext}\" color=\"{}\" extra=\"{}\"/>\n",
            xml_escape(&color),
            xml_escape(&extra)
        ));
    }
    out.push_str("</custom_gcodes_per_print_z>\n");
    out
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

    let canonical = write_canonical_3mf_bytes(&model)?;
    std::fs::write(&path, &canonical)?;
    let bytes = canonical.len() as u64;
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

/// Sorts direct `<object id="N">...</object>` children inside `<resources>...</resources>`
/// by ascending numeric `id` so leaf `<mesh>` objects always precede composite
/// `<components>` objects (required by 3MF Core Spec §4.2.1 and streaming slicer
/// parsers such as PrusaSlicer / OrcaSlicer / Bambu Studio), and guarantees
/// deterministic `.3mf` output regardless of `HashMap` iteration order.
fn canonicalize_3mf_resources_xml(xml: &str) -> String {
    let Some(res_open_start) = xml.find("<resources>") else {
        return xml.to_string();
    };
    let res_body_start = res_open_start + "<resources>".len();
    let Some(res_close_rel) = xml[res_body_start..].find("</resources>") else {
        return xml.to_string();
    };
    let res_body_end = res_body_start + res_close_rel;
    let body = &xml[res_body_start..res_body_end];

    let mut objects: Vec<(u32, &str)> = Vec::new();
    let mut cursor = 0usize;
    let mut prefix_end = None;
    while let Some(rel_start) = body[cursor..].find("<object ") {
        let obj_start = cursor + rel_start;
        if prefix_end.is_none() {
            prefix_end = Some(obj_start);
        }
        let Some(rel_end) = body[obj_start..].find("</object>") else {
            return xml.to_string();
        };
        let obj_end = obj_start + rel_end + "</object>".len();
        let slice = &body[obj_start..obj_end];
        let id = extract_xml_u32_attr(slice, "id").unwrap_or(u32::MAX);
        objects.push((id, slice));
        cursor = obj_end;
    }

    if objects.len() <= 1 {
        return xml.to_string();
    }
    objects.sort_by_key(|(id, _)| *id);

    let mut out = String::with_capacity(xml.len());
    out.push_str(&xml[..res_body_start]);
    if let Some(pe) = prefix_end {
        out.push_str(&body[..pe]);
    }
    for (idx, (_, obj_xml)) in objects.iter().enumerate() {
        if idx > 0 {
            out.push_str("\n    ");
        }
        out.push_str(obj_xml);
    }
    out.push_str(&body[cursor..]);
    out.push_str(&xml[res_body_end..]);
    out
}

fn extract_xml_u32_attr(tag: &str, attr: &str) -> Option<u32> {
    let needle = format!("{attr}=\"");
    let start = tag.find(&needle)? + needle.len();
    let end = tag[start..].find('"')? + start;
    tag[start..end].parse::<u32>().ok()
}

fn write_canonical_3mf_bytes(model: &Model) -> Result<Vec<u8>, ExportError> {
    use std::io::{Cursor, Read, Write};

    let mut raw = Cursor::new(Vec::new());
    model.write(&mut raw)?;
    let raw_bytes = raw.into_inner();

    let mut reader = zip::ZipArchive::new(Cursor::new(raw_bytes))
        .map_err(|e| ExportError::ArchiveAuditFailed(format!("zip repack open failed: {e}")))?;

    let mut entries: Vec<(String, Vec<u8>)> = Vec::with_capacity(reader.len());
    for i in 0..reader.len() {
        let mut entry = reader
            .by_index(i)
            .map_err(|e| ExportError::ArchiveAuditFailed(format!("zip entry read failed: {e}")))?;
        let name = entry.name().to_string();
        let mut buf = Vec::new();
        entry.read_to_end(&mut buf)?;
        if name == "3D/3dmodel.model"
            && let Ok(xml) = std::str::from_utf8(&buf)
        {
            buf = canonicalize_3mf_resources_xml(xml).into_bytes();
        }
        entries.push((name, buf));
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));

    let mut out = Cursor::new(Vec::new());
    {
        let mut writer = zip::ZipWriter::new(&mut out);
        let opts = zip::write::SimpleFileOptions::default()
            .compression_method(zip::CompressionMethod::Deflated);
        for (name, data) in entries {
            writer
                .start_file(name, opts)
                .map_err(|e| ExportError::ArchiveAuditFailed(format!("zip write failed: {e}")))?;
            writer.write_all(&data)?;
        }
        writer
            .finish()
            .map_err(|e| ExportError::ArchiveAuditFailed(format!("zip finish failed: {e}")))?;
    }
    Ok(out.into_inner())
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
    write_canonical_3mf_bytes(&model)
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
    pub pause_layers_mm: Vec<f64>,
    pub color_change_layers_mm: Vec<f64>,
    pub extruder_slots: Vec<u8>,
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

    // Enforce 3MF Core Spec §4.2.1: every <component objectid="X"/> must reference
    // an <object id="X"> declared earlier in <resources> (required by streaming
    // parsers in PrusaSlicer, OrcaSlicer, and Bambu Studio).
    if let Ok(xml) = std::str::from_utf8(&model_bytes)
        && let Some(res_start) = xml.find("<resources>")
        && let Some(res_end_rel) = xml[res_start..].find("</resources>")
    {
        let body = &xml[res_start..res_start + res_end_rel];
        let mut seen_objects: HashSet<u32> = HashSet::new();
        let mut pos = 0usize;
        while let Some(rel_obj) = body[pos..].find("<object ") {
            let obj_start = pos + rel_obj;
            let Some(rel_obj_end) = body[obj_start..].find("</object>") else {
                break;
            };
            let obj_slice = &body[obj_start..obj_start + rel_obj_end + "</object>".len()];
            let mut cpos = 0usize;
            while let Some(rel_comp) = obj_slice[cpos..].find("<component ") {
                let comp_start = cpos + rel_comp;
                let comp_end = obj_slice[comp_start..]
                    .find('>')
                    .map(|k| comp_start + k + 1)
                    .unwrap_or(obj_slice.len());
                if let Some(target_id) =
                    extract_xml_u32_attr(&obj_slice[comp_start..comp_end], "objectid")
                    && !seen_objects.contains(&target_id)
                {
                    return Err(ExportError::ArchiveAuditFailed(format!(
                        "3MF Core §4.2.1 violation: <component objectid=\"{target_id}\"/> appears before <object id=\"{target_id}\"> in <resources>"
                    )));
                }
                cpos = comp_end;
            }
            if let Some(id) = extract_xml_u32_attr(obj_slice, "id") {
                seen_objects.insert(id);
            }
            pos = obj_start + rel_obj_end + "</object>".len();
        }
    }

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
    let mut extruder_slot_set: std::collections::BTreeSet<u8> = std::collections::BTreeSet::new();
    if let Ok(xml_bytes) = archiver.read_entry("Metadata/Slic3r_PE_model.config") {
        let xml = std::str::from_utf8(&xml_bytes).map_err(|e| {
            ExportError::ArchiveAuditFailed(format!(
                "Metadata/Slic3r_PE_model.config is not valid UTF-8: {e}"
            ))
        })?;
        let mut pos = 0usize;
        while let Some(rel_vol) = xml[pos..].find("<volume ") {
            let vol_start = pos + rel_vol;
            let Some(rel_end) = xml[vol_start..].find("</volume>") else {
                return Err(ExportError::ArchiveAuditFailed(
                    "unclosed <volume> tag in Metadata/Slic3r_PE_model.config".to_string(),
                ));
            };
            let vol_slice = &xml[vol_start..vol_start + rel_end + "</volume>".len()];
            let first = extract_xml_u32_attr(vol_slice, "firstid").ok_or_else(|| {
                ExportError::ArchiveAuditFailed(
                    "Slic3r_PE_model.config <volume> missing firstid".to_string(),
                )
            })? as usize;
            let last = extract_xml_u32_attr(vol_slice, "lastid").ok_or_else(|| {
                ExportError::ArchiveAuditFailed(
                    "Slic3r_PE_model.config <volume> missing lastid".to_string(),
                )
            })? as usize;
            if first > last || last >= total_triangles {
                return Err(ExportError::ArchiveAuditFailed(format!(
                    "Slic3r_PE_model.config <volume firstid=\"{first}\" lastid=\"{last}\"> out of bounds (total_triangles={total_triangles})"
                )));
            }
            if vol_slice.contains("value=\"ParameterModifier\"") {
                modifier_parts += 1;
            } else if vol_slice.contains("value=\"ModelPart\"") {
                normal_parts += 1;
            }
            for line in vol_slice.lines() {
                if line.contains("<metadata type=\"volume\"")
                    && !line.contains("key=\"name\"")
                    && !line.contains("key=\"volume_type\"")
                    && !line.contains("key=\"modifier\"")
                {
                    model_settings_keys += 1;
                    if line.contains("key=\"extruder\"") {
                        let Some(slot) = extract_xml_u32_attr(line, "value") else {
                            return Err(ExportError::ArchiveAuditFailed(
                                "Slic3r_PE_model.config extruder metadata missing or malformed value"
                                    .to_string(),
                            ));
                        };
                        if !(1..=16).contains(&slot) {
                            return Err(ExportError::ArchiveAuditFailed(format!(
                                "Slic3r_PE_model.config extruder value {slot} out of valid range 1..=16"
                            )));
                        }
                        extruder_slot_set.insert(slot as u8);
                    }
                }
            }
            pos = vol_start + rel_end + "</volume>".len();
        }
    } else if let Ok(xml_bytes) = archiver.read_entry("Metadata/model_settings.config") {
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
            let valid = match v {
                serde_json::Value::String(s) => !s.is_empty(),
                serde_json::Value::Array(arr) => {
                    !arr.is_empty() && arr.iter().all(|e| e.is_string())
                }
                _ => false,
            };
            if !valid {
                return Err(ExportError::ArchiveAuditFailed(format!(
                    "project_settings.config key '{k}' must be a non-empty string or non-empty array of strings"
                )));
            }
            project_settings_keys += 1;
        }
    }

    let mut pause_layers_mm = Vec::new();
    let mut color_change_layers_mm = Vec::new();
    let custom_gcode_entry = archiver
        .read_entry("Metadata/Prusa_Slicer_custom_gcode_per_print_z.xml")
        .or_else(|_| archiver.read_entry("Metadata/custom_gcode_per_print_z.xml"));
    if let Ok(xml_bytes) = custom_gcode_entry {
        let xml = std::str::from_utf8(&xml_bytes).map_err(|e| {
            ExportError::ArchiveAuditFailed(format!(
                "custom_gcode_per_print_z.xml is not valid UTF-8: {e}"
            ))
        })?;
        let mut pos = 0usize;
        while let Some(rel) = xml[pos..].find("<code ") {
            let start = pos + rel;
            let Some(rel_end) = xml[start..].find('>') else {
                return Err(ExportError::ArchiveAuditFailed(
                    "unclosed <code> tag in custom_gcode_per_print_z.xml".to_string(),
                ));
            };
            let tag = &xml[start..start + rel_end + 1];
            let needle = "print_z=\"";
            let Some(pz_idx) = tag.find(needle) else {
                return Err(ExportError::ArchiveAuditFailed(
                    "custom_gcode_per_print_z.xml <code> missing print_z".to_string(),
                ));
            };
            let rest = &tag[pz_idx + needle.len()..];
            let Some(quote_end) = rest.find('"') else {
                return Err(ExportError::ArchiveAuditFailed(
                    "unterminated print_z attribute in custom_gcode_per_print_z.xml".to_string(),
                ));
            };
            let z_mm: f64 = rest[..quote_end].parse().map_err(|e| {
                ExportError::ArchiveAuditFailed(format!(
                    "invalid print_z value '{}' in custom_gcode_per_print_z.xml: {e}",
                    &rest[..quote_end]
                ))
            })?;
            if !z_mm.is_finite() || z_mm <= 0.0 {
                return Err(ExportError::ArchiveAuditFailed(format!(
                    "non-positive or non-finite print_z={z_mm} in custom_gcode_per_print_z.xml"
                )));
            }
            // PrusaSlicer CustomGCode::Type: ColorChange = 0, PausePrint = 1.
            let code_type = extract_xml_u32_attr(tag, "type").ok_or_else(|| {
                ExportError::ArchiveAuditFailed(
                    "custom_gcode_per_print_z.xml <code> missing or malformed type".to_string(),
                )
            })?;
            match code_type {
                0 => color_change_layers_mm.push(z_mm),
                1 => pause_layers_mm.push(z_mm),
                other => {
                    return Err(ExportError::ArchiveAuditFailed(format!(
                        "unsupported custom_gcode_per_print_z.xml <code> type={other}"
                    )));
                }
            }
            pos = start + rel_end + 1;
        }
        if pause_layers_mm.is_empty() && color_change_layers_mm.is_empty() {
            return Err(ExportError::ArchiveAuditFailed(
                "custom_gcode_per_print_z.xml contains zero <code> entries".to_string(),
            ));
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
        pause_layers_mm,
        color_change_layers_mm,
        extruder_slots: extruder_slot_set.into_iter().collect(),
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

/// Exports a multi-color [`Plate`] as one aligned binary `.stl` file per [`Filament`](fabio_core::Filament)
/// slot (e.g. `<prefix>_slot1_forest_green.stl`, `<prefix>_slot2_metallic_gold.stl`), sharing the
/// exact same coordinate origin so dragging all files into PrusaSlicer / OrcaSlicer / Bambu Studio
/// snaps them together as a single multi-part object.
///
/// Supports both multi-body AMS/MMU plates and single-extruder layered `M600` [`ColorChange`](fabio_core::ColorChange)
/// plates (partitioning geometry along each effective layer-snapped Z boundary).
pub fn export_stl_by_filament(
    plate: &Plate,
    out_dir: impl AsRef<Path>,
    prefix: &str,
) -> Result<Vec<(fabio_core::Filament, ExportReport)>, ExportError> {
    if plate.items.is_empty() {
        return Err(ExportError::EmptyPlate);
    }
    let out_dir = out_dir.as_ref();
    std::fs::create_dir_all(out_dir)?;

    let printer = fabio_core::Printer::current();
    let effective_swaps = plate.effective_color_changes(&printer);

    let mut groups: std::collections::BTreeMap<
        u8,
        (fabio_core::Filament, Vec<fabio_core::PlacedSolid>),
    > = std::collections::BTreeMap::new();

    if effective_swaps.is_empty() {
        for item in &plate.items {
            let fil = item
                .filament
                .clone()
                .unwrap_or_else(|| fabio_core::Filament::new(1, "default", [204, 204, 204]));
            groups
                .entry(fil.slot)
                .or_insert_with(|| (fil, Vec::new()))
                .1
                .push(item.clone());
        }
    } else {
        // Partition every item along the sorted effective Z-band boundaries.
        let bb = plate.bounds();
        let pad = 2.0;
        let sx = (bb.max[0] - bb.min[0]).max(1.0) + 2.0 * pad;
        let sy = (bb.max[1] - bb.min[1]).max(1.0) + 2.0 * pad;
        let ox = bb.min[0] - pad;
        let oy = bb.min[1] - pad;
        let z_min = bb.min[2] - pad;
        let z_max = bb.max[2] + pad;

        let mut sorted = effective_swaps;
        sorted.sort_by_key(|cc| cc.snapped_z(&printer).um());

        for item in &plate.items {
            let base_fil = item
                .filament
                .clone()
                .unwrap_or_else(|| fabio_core::Filament::new(1, "default", [204, 204, 204]));

            let mut bands: Vec<(f64, f64, fabio_core::Filament)> = Vec::new();
            let mut cur_z = z_min;
            let mut cur_fil = base_fil;
            for cc in &sorted {
                let sz = cc.snapped_z(&printer).as_mm_f64();
                if sz > cur_z + 1e-6 {
                    bands.push((cur_z, sz, cur_fil));
                    cur_z = sz;
                }
                cur_fil = cc.filament.clone();
            }
            if z_max > cur_z + 1e-6 {
                bands.push((cur_z, z_max, cur_fil));
            }

            for (z0, z1, fil) in bands {
                let slab = Manifold::cube(manifold_rust::linalg::Vec3::new(sx, sy, z1 - z0), false)
                    .translate(manifold_rust::linalg::Vec3::new(ox, oy, z0));
                let clipped = item.manifold.intersection(&slab);
                if clipped.is_empty() || clipped.volume() <= 1e-6 {
                    continue;
                }
                let mut band_item = item.clone();
                band_item.manifold = std::sync::Arc::new(clipped);
                band_item.filament = Some(fil.clone());
                groups
                    .entry(fil.slot)
                    .or_insert_with(|| (fil, Vec::new()))
                    .1
                    .push(band_item);
            }
        }
    }

    let mut reports = Vec::with_capacity(groups.len());
    for (slot, (fil, items)) in groups {
        let sub_plate = Plate {
            items,
            modifiers: Vec::new(),
            cooling: None,
            vase_mode: None,
            inserts: Vec::new(),
            color_changes: Vec::new(),
        };
        let path = out_dir.join(format!("{prefix}_slot{slot}_{}.stl", fil.file_slug()));
        let rep = export_stl(&sub_plate, &path)?;
        reports.push((fil, rep));
    }
    Ok(reports)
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
    let tmp_gcode = std::env::temp_dir().join(format!(
        "fabio_slicer_check_{}_{}.gcode",
        std::process::id(),
        three_mf_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("plate")
    ));
    for bin in ["orca-slicer", "prusa-slicer"] {
        let mut cmd = Command::new(bin);
        if bin == "orca-slicer" {
            cmd.arg("--slice")
                .arg("1")
                .arg("--arrange")
                .arg("0")
                .arg("--export-statistics");
        } else {
            cmd.arg("--export-gcode")
                .arg("--dont-arrange")
                .arg("-o")
                .arg(&tmp_gcode);
        }
        if let Some(prof) = profile {
            cmd.arg("--load").arg(prof);
        }
        cmd.arg(three_mf_path);
        match cmd.output() {
            Ok(out) => {
                let _ = std::fs::remove_file(&tmp_gcode);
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
                let _ = std::fs::remove_file(&tmp_gcode);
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

/// Result of slicing a `.3mf` in headless `prusa-slicer --spiral-vase` and
/// inspecting the generated G-code for continuous ascending-Z spiral extrusions.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VaseSlicerCheckResult {
    pub slicer: String,
    pub ok: bool,
    /// Number of `G1` extrusion moves that simultaneously advance `X/Y`, `Z` (`dZ > 0`), and `E` (`dE > 0`).
    pub spiral_z_moves: usize,
    pub max_z_mm: f64,
    pub warnings: Vec<String>,
    pub stderr_tail: String,
}

/// Slices `three_mf_path` with `prusa-slicer --spiral-vase` using `cfg` and verifies
/// that the resulting G-code actually contains continuous helical `G1 X.. Y.. Z.. E..`
/// spiral-vase moves. Returns `None` if `prusa-slicer` is not installed.
pub fn run_vase_slicer_check(
    three_mf_path: &Path,
    cfg: &fabio_core::VaseModeConfig,
) -> Option<VaseSlicerCheckResult> {
    let tmp_gcode = std::env::temp_dir().join(format!(
        "fabio_vase_check_{}_{}.gcode",
        std::process::id(),
        three_mf_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("vase")
    ));
    let mut cmd = Command::new("prusa-slicer");
    cmd.arg("--export-gcode")
        .arg("--dont-arrange")
        .arg("--spiral-vase")
        .arg("--perimeters")
        .arg("1")
        .arg("--top-solid-layers")
        .arg("0")
        .arg("--bottom-solid-layers")
        .arg(cfg.bottom_solid_layers.to_string())
        .arg("--fill-density")
        .arg("0%")
        .arg("--layer-height")
        .arg(format!("{:.3}", cfg.layer_height.as_mm_f64()))
        .arg("--external-perimeter-extrusion-width")
        .arg(format!("{:.3}", cfg.outer_wall_line_width.as_mm_f64()))
        .arg("-o")
        .arg(&tmp_gcode)
        .arg(three_mf_path);

    match cmd.output() {
        Ok(out) => {
            let stdout_s = String::from_utf8_lossy(&out.stdout);
            let stderr_s = String::from_utf8_lossy(&out.stderr);
            let (_, _, warnings) = parse_slicer_output(&stdout_s, &stderr_s);
            let mut spiral_z_moves = 0usize;
            let mut max_z_mm = 0.0f64;
            if let Ok(gcode) = std::fs::read_to_string(&tmp_gcode) {
                let mut cur_z = 0.0f64;
                for line in gcode.lines() {
                    let trimmed = line.split(';').next().unwrap_or("").trim();
                    if !trimmed.starts_with("G1 ") {
                        continue;
                    }
                    let mut has_xy = false;
                    let mut has_e = false;
                    let mut new_z: Option<f64> = None;
                    for tok in trimmed.split_whitespace().skip(1) {
                        if tok.starts_with('X') || tok.starts_with('Y') {
                            has_xy = true;
                        } else if let Some(zs) = tok.strip_prefix('Z') {
                            if let Ok(zv) = zs.parse::<f64>() {
                                new_z = Some(zv);
                            }
                        } else if let Some(es) = tok.strip_prefix('E')
                            && es.parse::<f64>().is_ok_and(|ev| ev > 0.0)
                        {
                            has_e = true;
                        }
                    }
                    if let Some(zv) = new_z {
                        if has_xy && has_e && zv > cur_z + 1e-5 {
                            spiral_z_moves += 1;
                        }
                        if zv > max_z_mm {
                            max_z_mm = zv;
                        }
                        cur_z = zv;
                    }
                }
            }
            let _ = std::fs::remove_file(&tmp_gcode);
            let stderr_tail = stderr_s
                .lines()
                .rev()
                .take(15)
                .collect::<Vec<_>>()
                .into_iter()
                .rev()
                .collect::<Vec<_>>()
                .join("\n");
            Some(VaseSlicerCheckResult {
                slicer: "prusa-slicer".to_string(),
                ok: out.status.success() && spiral_z_moves > 20,
                spiral_z_moves,
                max_z_mm,
                warnings,
                stderr_tail,
            })
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => {
            let _ = std::fs::remove_file(&tmp_gcode);
            Some(VaseSlicerCheckResult {
                slicer: "prusa-slicer".to_string(),
                ok: false,
                spiral_z_moves: 0,
                max_z_mm: 0.0,
                warnings: vec![e.to_string()],
                stderr_tail: e.to_string(),
            })
        }
    }
}

/// Cross-slicer validation report comparing a bare part, our native support mesh
/// alone (self-printability), and the contact-closed (`top_z_gap = 0`) supported
/// assembly in an independent headless slicer (`prusa-slicer`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SlicerSupportAudit {
    pub slicer: String,
    /// Print-stability warnings emitted by the slicer on the bare part (without supports).
    pub bare_stability_warnings: Vec<String>,
    /// Print-stability warnings emitted on Fabio's native support mesh printed alone
    /// (verifies our support trunks/branches are themselves self-supporting & bed-adhering).
    pub support_mesh_stability_warnings: Vec<String>,
    /// Print-stability warnings remaining on the contact-closed (`top_z_gap = 0`) supported plate.
    pub supported_stability_warnings: Vec<String>,
    /// `;TYPE:Support material` extrusion moves the slicer auto-generates for the bare part.
    pub bare_auto_support_moves: usize,
    /// `;TYPE:Support material` extrusion moves the slicer auto-generates for our support mesh alone.
    pub support_mesh_auto_support_moves: usize,
    /// `;TYPE:Support material` extrusion moves the slicer still generates on the contact-closed plate.
    pub supported_auto_support_moves: usize,
    /// `true` when the independent slicer reports zero stability warnings on our support mesh itself.
    pub support_mesh_self_printable: bool,
    /// `true` when the independent slicer reports zero overhang/floating alerts on the supported part.
    pub part_overhangs_cleared: bool,
}

fn extract_stability_warnings(text: &str) -> Vec<String> {
    const TAGS: &[&str] = &[
        "Floating object part",
        "Floating bridge anchors",
        "Collapsing overhang",
        "Loose extrusions",
        "Low bed adhesion",
        "Thin fragile part",
        "Long bridging extrusions",
    ];
    let mut found = Vec::new();
    for line in text.lines() {
        for tag in TAGS {
            if line.contains(tag) && !found.iter().any(|s: &String| s == tag) {
                found.push((*tag).to_string());
            }
        }
    }
    found
}

fn count_auto_support_extrusion_moves(gcode_path: &Path) -> usize {
    let Ok(text) = std::fs::read_to_string(gcode_path) else {
        return 0;
    };
    let mut in_support = false;
    let mut moves = 0usize;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix(";TYPE:") {
            in_support = rest.contains("Support material");
        } else if in_support && line.starts_with("G1 ") && line.contains(" E") {
            moves += 1;
        }
    }
    moves
}

/// Validates Fabio's native supports against an independent headless slicer (`prusa-slicer`)
/// at `layer_h_mm`:
/// 1. Slices `bare_plate` to establish baseline stability warnings & auto-support moves.
/// 2. Slices `supports_only_plate` to verify our generated support mesh is itself
///    self-supporting, bed-adhering, and printable without needing supports of its own.
/// 3. Slices `contact_closed_plate` (same supports generated with `top_z_gap = 0` so the
///    independent slicer's layer-adjacency detector sees physical contact instead of the
///    intentional 1-layer breakaway air gap) to verify overhangs & floating islands are anchored.
///
/// Returns `Ok(None)` if `prusa-slicer` is not installed on `PATH`.
pub fn audit_supports_with_slicer(
    bare_plate: &Plate,
    supports_only_plate: &Plate,
    contact_closed_plate: &Plate,
    layer_h_mm: f64,
) -> Result<Option<SlicerSupportAudit>, ExportError> {
    let pid = std::process::id();
    let lh = format!("{:.2}", layer_h_mm.clamp(0.08, 0.40));
    let bare_3mf = std::env::temp_dir().join(format!("fabio_sup_audit_bare_{pid}.3mf"));
    let sup_only_3mf = std::env::temp_dir().join(format!("fabio_sup_audit_only_{pid}.3mf"));
    let closed_3mf = std::env::temp_dir().join(format!("fabio_sup_audit_closed_{pid}.3mf"));
    let bare_ns_g = std::env::temp_dir().join(format!("fabio_sup_audit_bare_ns_{pid}.gcode"));
    let only_ns_g = std::env::temp_dir().join(format!("fabio_sup_audit_only_ns_{pid}.gcode"));
    let closed_ns_g = std::env::temp_dir().join(format!("fabio_sup_audit_closed_ns_{pid}.gcode"));
    let bare_au_g = std::env::temp_dir().join(format!("fabio_sup_audit_bare_au_{pid}.gcode"));
    let only_au_g = std::env::temp_dir().join(format!("fabio_sup_audit_only_au_{pid}.gcode"));
    let closed_au_g = std::env::temp_dir().join(format!("fabio_sup_audit_closed_au_{pid}.gcode"));

    export_3mf(bare_plate, &bare_3mf, ValidationLevel::Paranoid)?;
    export_3mf(
        supports_only_plate,
        &sup_only_3mf,
        ValidationLevel::Paranoid,
    )?;
    export_3mf(contact_closed_plate, &closed_3mf, ValidationLevel::Paranoid)?;

    let run_prusa =
        |input: &Path, output: &Path, auto_sup: bool| -> Result<Option<String>, ExportError> {
            let mut cmd = Command::new("prusa-slicer");
            cmd.arg("--export-gcode")
                .arg("--dont-arrange")
                .arg("--layer-height")
                .arg(&lh)
                .arg("--first-layer-height")
                .arg(&lh)
                .arg("--loglevel")
                .arg("2")
                .arg("-o")
                .arg(output);
            if auto_sup {
                cmd.arg("--support-material").arg("--support-material-auto");
            }
            cmd.arg(input);
            match cmd.output() {
                Ok(out) => {
                    let combined = format!(
                        "{}\n{}",
                        String::from_utf8_lossy(&out.stdout),
                        String::from_utf8_lossy(&out.stderr)
                    );
                    if !out.status.success() {
                        return Err(ExportError::ArchiveAuditFailed(format!(
                            "prusa-slicer failed on {}: {}",
                            input.display(),
                            combined.trim()
                        )));
                    }
                    Ok(Some(combined))
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
                Err(e) => Err(ExportError::Io(e)),
            }
        };

    let cleanup = || {
        for p in [
            &bare_3mf,
            &sup_only_3mf,
            &closed_3mf,
            &bare_ns_g,
            &only_ns_g,
            &closed_ns_g,
            &bare_au_g,
            &only_au_g,
            &closed_au_g,
        ] {
            let _ = std::fs::remove_file(p);
        }
    };

    let res = (|| -> Result<Option<SlicerSupportAudit>, ExportError> {
        let Some(bare_out) = run_prusa(&bare_3mf, &bare_ns_g, false)? else {
            return Ok(None);
        };
        let only_out = run_prusa(&sup_only_3mf, &only_ns_g, false)?.unwrap_or_default();
        let closed_out = run_prusa(&closed_3mf, &closed_ns_g, false)?.unwrap_or_default();
        let _ = run_prusa(&bare_3mf, &bare_au_g, true)?;
        let _ = run_prusa(&sup_only_3mf, &only_au_g, true)?;
        let _ = run_prusa(&closed_3mf, &closed_au_g, true)?;

        let bare_stability_warnings = extract_stability_warnings(&bare_out);
        let support_mesh_stability_warnings = extract_stability_warnings(&only_out);
        let supported_stability_warnings = extract_stability_warnings(&closed_out);
        let bare_auto_support_moves = count_auto_support_extrusion_moves(&bare_au_g);
        let support_mesh_auto_support_moves = count_auto_support_extrusion_moves(&only_au_g);
        let supported_auto_support_moves = count_auto_support_extrusion_moves(&closed_au_g);
        let support_mesh_self_printable = support_mesh_stability_warnings.is_empty();
        let part_overhangs_cleared = !supported_stability_warnings.iter().any(|w| {
            w == "Floating object part"
                || w == "Floating bridge anchors"
                || w == "Long bridging extrusions"
                || w == "Collapsing overhang"
        });

        Ok(Some(SlicerSupportAudit {
            slicer: "prusa-slicer".to_string(),
            bare_stability_warnings,
            support_mesh_stability_warnings,
            supported_stability_warnings,
            bare_auto_support_moves,
            support_mesh_auto_support_moves,
            supported_auto_support_moves,
            support_mesh_self_printable,
            part_overhangs_cleared,
        }))
    })();

    cleanup();
    res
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
    fn exports_3mf_with_modifier_volumes_and_slic3r_model_config() {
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
            .get("Metadata/Slic3r_PE_model.config")
            .expect("Metadata/Slic3r_PE_model.config attachment should be present");
        let xml = std::str::from_utf8(xml_bytes).expect("valid UTF-8");
        assert!(xml.contains("value=\"ModelPart\""));
        assert!(xml.contains("value=\"ParameterModifier\""));
        assert!(xml.contains("key=\"fill_density\" value=\"100%\""));
        assert!(xml.contains("key=\"perimeters\" value=\"5\""));

        let tmp = std::env::temp_dir().join("fabio_test_modifier_plate.3mf");
        let rep = export_3mf(&out.plate, &tmp, ValidationLevel::Paranoid)
            .expect("Paranoid 3MF export with modifier volume should succeed");
        assert!(rep.bytes > 0);
        assert_eq!(rep.validation_errors, 0);
        let audit = validate_3mf_archive(&tmp).expect("archive round-trip audit should pass");
        assert_eq!(audit.normal_parts, 1);
        assert_eq!(audit.modifier_parts, 1);
        assert_eq!(audit.model_settings_keys, 2);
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

        // 1. Verify Metadata/Slic3r_PE_model.config has both per-part ModelPart overrides
        //    and interface-zone ParameterModifier speed/overhang slowdown overrides.
        let xml_bytes = model
            .attachments
            .get("Metadata/Slic3r_PE_model.config")
            .expect("Metadata/Slic3r_PE_model.config should be present");
        let xml = std::str::from_utf8(xml_bytes).expect("valid UTF-8");
        assert!(xml.contains("key=\"support_material\" value=\"0\""));
        assert!(xml.contains("key=\"perimeters\" value=\"2\""));
        assert!(xml.contains("key=\"external_perimeter_speed\" value=\"45\""));
        assert!(xml.contains("value=\"ParameterModifier\""));
        assert!(xml.contains("key=\"bridge_speed\" value=\"20\""));
        assert!(xml.contains("key=\"overhang_speed_3\" value=\"10\""));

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

        // 3. Full Paranoid 3MF archive validation + round-trip audit.
        let tmp = std::env::temp_dir().join("fabio_test_supports_cooling.3mf");
        let rep = export_3mf(&out.plate, &tmp, ValidationLevel::Paranoid)
            .expect("Paranoid 3MF export with supports + cooling should succeed");
        assert!(rep.bytes > 0);
        assert_eq!(rep.validation_errors, 0);
        let audit = validate_3mf_archive(&tmp).expect("archive round-trip audit should pass");
        assert_eq!(audit.normal_parts, 2);
        assert_eq!(audit.modifier_parts, 1);
        assert_eq!(audit.project_settings_keys, 10);
        let _ = std::fs::remove_file(&tmp);
    }
}
