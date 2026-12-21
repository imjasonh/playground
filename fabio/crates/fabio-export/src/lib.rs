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
        mesh.add_vertex(
            gl.vert_properties[base] as f32,
            gl.vert_properties[base + 1] as f32,
            gl.vert_properties[base + 2] as f32,
        );
    }
    let num_tris = gl.tri_verts.len() / 3;
    mesh.triangles.reserve(num_tris);
    for t in 0..num_tris {
        let base = t * 3;
        mesh.add_triangle(
            gl.tri_verts[base] as u32,
            gl.tri_verts[base + 1] as u32,
            gl.tri_verts[base + 2] as u32,
        );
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

    Ok((model, total_tris))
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

/// Attempts to invoke a local headless slicer CLI (`orca-slicer` or `prusa-slicer`)
/// against `three_mf_path`. Returns `None` if no supported slicer binary is on `PATH`.
pub fn run_slicer_check(three_mf_path: &Path, profile: Option<&Path>) -> Option<SlicerCheckResult> {
    for bin in ["orca-slicer", "prusa-slicer"] {
        let mut cmd = Command::new(bin);
        cmd.arg("--slice").arg("0");
        if let Some(prof) = profile {
            cmd.arg("--load").arg(prof);
        }
        cmd.arg(three_mf_path);
        match cmd.output() {
            Ok(out) => {
                let tail = |bytes: &[u8]| -> String {
                    let s = String::from_utf8_lossy(bytes);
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
                    stdout_tail: tail(&out.stdout),
                    stderr_tail: tail(&out.stderr),
                });
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => {
                return Some(SlicerCheckResult {
                    slicer: bin.to_string(),
                    ok: false,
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
}
