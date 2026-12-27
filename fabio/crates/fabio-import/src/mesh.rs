//! 3D mesh ingestion: Binary & ASCII **STL**, Wavefront **OBJ**, and **3MF** (via `lib3mf-core`).
//!
//! Performs spatial-grid vertex welding so triangle-soup STLs become watertight [`Solid`] handles
//! ready for Fabio CSG booleans, verification (`fabio-verify`), and re-export.

use crate::ImportError;
use fabio_core::{Aabb3, Align, Bed, Shape, Solid, UnitExt};
use lib3mf_core::archive::{ArchiveReader, ZipArchiver, find_model_path};
use lib3mf_core::model::Geometry;
use lib3mf_core::parser::parse_model;
use std::collections::HashMap;
use std::io::Cursor;
use std::path::Path;

/// Options controlling how external 3D meshes are imported into Fabio.
#[derive(Clone, Debug)]
pub struct MeshImportOptions {
    /// Uniform scale factor applied to input coordinates (e.g. `25.4` for inch STLs; default `1.0`).
    pub scale: f64,
    /// Center the imported mesh in XY around `(0, 0)` (default `false`).
    pub center_xy: bool,
    /// Seat the lowest vertex of the imported mesh at `Z = 0` (default `false`).
    pub seat_on_bed: bool,
    /// Vertex welding tolerance in mm for deduplicating STL/OBJ triangle soup (default `1e-4 mm`).
    pub weld_tolerance_mm: f64,
    /// Optional provenance name for the imported [`Solid`].
    pub name: Option<String>,
}

impl Default for MeshImportOptions {
    fn default() -> Self {
        Self {
            scale: 1.0,
            center_xy: false,
            seat_on_bed: false,
            weld_tolerance_mm: 1e-4,
            name: None,
        }
    }
}

/// Result of importing an external 3D mesh into a watertight Fabio [`Solid`].
#[derive(Clone, Debug)]
pub struct ImportedMesh {
    pub solid: Solid,
    pub original_triangles: usize,
    pub welded_vertices: usize,
    pub bounds: Aabb3,
}

/// Imports a binary or ASCII STL from raw bytes.
#[track_caller]
pub fn import_stl_bytes(
    bytes: &[u8],
    opts: &MeshImportOptions,
) -> Result<ImportedMesh, ImportError> {
    let raw_tris = if is_binary_stl(bytes) {
        parse_binary_stl(bytes)?
    } else {
        parse_ascii_stl(bytes)?
    };
    assemble_soup_solid(&raw_tris, opts, "imported_stl")
}

/// Imports a binary or ASCII STL file from disk.
#[track_caller]
pub fn import_stl_file(
    path: impl AsRef<Path>,
    opts: &MeshImportOptions,
) -> Result<ImportedMesh, ImportError> {
    let path = path.as_ref();
    let bytes = std::fs::read(path).map_err(|source| ImportError::Io {
        path: path.display().to_string(),
        source,
    })?;
    import_stl_bytes(&bytes, opts)
}

/// Imports a Wavefront OBJ string (`v` vertices + `f` triangles or N-gons).
#[track_caller]
pub fn import_obj_str(obj: &str, opts: &MeshImportOptions) -> Result<ImportedMesh, ImportError> {
    let mut raw_verts: Vec<[f64; 3]> = Vec::new();
    let mut raw_tris: Vec<[[f64; 3]; 3]> = Vec::new();

    for line in obj.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut parts = line.split_whitespace();
        match parts.next() {
            Some("v") => {
                let x = parse_f64_tok(parts.next(), "OBJ vertex x")?;
                let y = parse_f64_tok(parts.next(), "OBJ vertex y")?;
                let z = parse_f64_tok(parts.next(), "OBJ vertex z")?;
                raw_verts.push([x, y, z]);
            }
            Some("f") => {
                let mut face_idx = Vec::new();
                for tok in parts {
                    let v_str = tok.split('/').next().unwrap_or("");
                    let raw: i64 = v_str
                        .parse()
                        .map_err(|_| ImportError::Mesh(format!("invalid OBJ index '{tok}'")))?;
                    let idx = if raw > 0 {
                        (raw - 1) as usize
                    } else if raw < 0 {
                        raw_verts
                            .len()
                            .checked_sub(raw.unsigned_abs() as usize)
                            .ok_or_else(|| {
                                ImportError::Mesh(format!("negative OBJ index out of range: {raw}"))
                            })?
                    } else {
                        return Err(ImportError::Mesh("OBJ index 0 is invalid".to_string()));
                    };
                    if idx >= raw_verts.len() {
                        return Err(ImportError::Mesh(format!(
                            "OBJ vertex index {idx} out of range (len={})",
                            raw_verts.len()
                        )));
                    }
                    face_idx.push(idx);
                }
                for i in 1..face_idx.len().saturating_sub(1) {
                    raw_tris.push([
                        raw_verts[face_idx[0]],
                        raw_verts[face_idx[i]],
                        raw_verts[face_idx[i + 1]],
                    ]);
                }
            }
            _ => {}
        }
    }

    assemble_soup_solid(&raw_tris, opts, "imported_obj")
}

/// Imports a Wavefront OBJ file from disk.
#[track_caller]
pub fn import_obj_file(
    path: impl AsRef<Path>,
    opts: &MeshImportOptions,
) -> Result<ImportedMesh, ImportError> {
    let path = path.as_ref();
    let text = std::fs::read_to_string(path).map_err(|source| ImportError::Io {
        path: path.display().to_string(),
        source,
    })?;
    import_obj_str(&text, opts)
}

/// Imports a 3MF archive from raw bytes using `lib3mf-core`, unioning all build items into one [`Solid`].
#[track_caller]
pub fn import_3mf_bytes(
    bytes: &[u8],
    opts: &MeshImportOptions,
) -> Result<ImportedMesh, ImportError> {
    let mut archiver = ZipArchiver::new(Cursor::new(bytes))
        .map_err(|e| ImportError::Mesh(format!("3MF zip open failed: {e}")))?;
    let model_path = find_model_path(&mut archiver)
        .map_err(|e| ImportError::Mesh(format!("3MF model path lookup failed: {e}")))?;
    let model_bytes = archiver
        .read_entry(&model_path)
        .map_err(|e| ImportError::Mesh(format!("3MF model read failed: {e}")))?;
    let model = parse_model(Cursor::new(&model_bytes))
        .map_err(|e| ImportError::Mesh(format!("3MF XML parse failed: {e}")))?;

    let mut raw_tris: Vec<[[f64; 3]; 3]> = Vec::new();
    let mut emitted_any = false;

    for item in &model.build.items {
        if let Some(obj) = model.resources.get_object(item.object_id)
            && let Geometry::Mesh(m) = &obj.geometry
        {
            emitted_any = true;
            let cols = item.transform.to_cols_array_2d();
            for tri in &m.triangles {
                let va = m.vertices[tri.v1 as usize];
                let vb = m.vertices[tri.v2 as usize];
                let vc = m.vertices[tri.v3 as usize];
                let pa = apply_mat4(cols, [va.x as f64, va.y as f64, va.z as f64]);
                let pb = apply_mat4(cols, [vb.x as f64, vb.y as f64, vb.z as f64]);
                let pc = apply_mat4(cols, [vc.x as f64, vc.y as f64, vc.z as f64]);
                raw_tris.push([pa, pb, pc]);
            }
        }
    }

    // Fallback: if build section is empty, collect all mesh resources directly.
    if !emitted_any {
        for obj in model.resources.iter_objects() {
            if let Geometry::Mesh(m) = &obj.geometry {
                for tri in &m.triangles {
                    let va = m.vertices[tri.v1 as usize];
                    let vb = m.vertices[tri.v2 as usize];
                    let vc = m.vertices[tri.v3 as usize];
                    raw_tris.push([
                        [va.x as f64, va.y as f64, va.z as f64],
                        [vb.x as f64, vb.y as f64, vb.z as f64],
                        [vc.x as f64, vc.y as f64, vc.z as f64],
                    ]);
                }
            }
        }
    }

    assemble_soup_solid(&raw_tris, opts, "imported_3mf")
}

/// Imports a 3MF file from disk.
#[track_caller]
pub fn import_3mf_file(
    path: impl AsRef<Path>,
    opts: &MeshImportOptions,
) -> Result<ImportedMesh, ImportError> {
    let path = path.as_ref();
    let bytes = std::fs::read(path).map_err(|source| ImportError::Io {
        path: path.display().to_string(),
        source,
    })?;
    import_3mf_bytes(&bytes, opts)
}

/// Auto-dispatches `.stl`, `.obj`, or `.3mf` mesh ingestion by file extension.
#[track_caller]
pub fn import_mesh_file(
    path: impl AsRef<Path>,
    opts: &MeshImportOptions,
) -> Result<ImportedMesh, ImportError> {
    let path = path.as_ref();
    let ext = path
        .extension()
        .and_then(|s| s.to_str())
        .unwrap_or("")
        .to_ascii_lowercase();
    match ext.as_str() {
        "stl" => import_stl_file(path, opts),
        "obj" => import_obj_file(path, opts),
        "3mf" => import_3mf_file(path, opts),
        other => Err(ImportError::UnsupportedFormat(other.to_string())),
    }
}

fn apply_mat4(cols: [[f32; 4]; 4], p: [f64; 3]) -> [f64; 3] {
    [
        cols[0][0] as f64 * p[0]
            + cols[1][0] as f64 * p[1]
            + cols[2][0] as f64 * p[2]
            + cols[3][0] as f64,
        cols[0][1] as f64 * p[0]
            + cols[1][1] as f64 * p[1]
            + cols[2][1] as f64 * p[2]
            + cols[3][1] as f64,
        cols[0][2] as f64 * p[0]
            + cols[1][2] as f64 * p[1]
            + cols[2][2] as f64 * p[2]
            + cols[3][2] as f64,
    ]
}

fn is_binary_stl(bytes: &[u8]) -> bool {
    if bytes.len() < 84 {
        return false;
    }
    let tri_count = u32::from_le_bytes([bytes[80], bytes[81], bytes[82], bytes[83]]) as usize;
    let expected_len = 84usize.saturating_add(tri_count.saturating_mul(50));
    if bytes.len() == expected_len {
        return true;
    }
    // Otherwise check if it starts with ASCII "solid" and contains "facet".
    let prefix = std::str::from_utf8(&bytes[..bytes.len().min(256)]).unwrap_or("");
    !(prefix.trim_start().starts_with("solid") && prefix.contains("facet"))
}

fn parse_binary_stl(bytes: &[u8]) -> Result<Vec<[[f64; 3]; 3]>, ImportError> {
    if bytes.len() < 84 {
        return Err(ImportError::Mesh(
            "binary STL shorter than 84 bytes".to_string(),
        ));
    }
    let count = u32::from_le_bytes([bytes[80], bytes[81], bytes[82], bytes[83]]) as usize;
    let needed = 84usize.saturating_add(count.saturating_mul(50));
    if bytes.len() < needed {
        return Err(ImportError::Mesh(format!(
            "binary STL truncated: expected {needed} bytes for {count} triangles, got {}",
            bytes.len()
        )));
    }
    let mut tris = Vec::with_capacity(count);
    for i in 0..count {
        let base = 84 + i * 50 + 12; // skip 12-byte facet normal
        let v0 = read_vec3_f32(&bytes[base..base + 12]);
        let v1 = read_vec3_f32(&bytes[base + 12..base + 24]);
        let v2 = read_vec3_f32(&bytes[base + 24..base + 36]);
        tris.push([v0, v1, v2]);
    }
    Ok(tris)
}

fn read_vec3_f32(b: &[u8]) -> [f64; 3] {
    let x = f32::from_le_bytes([b[0], b[1], b[2], b[3]]) as f64;
    let y = f32::from_le_bytes([b[4], b[5], b[6], b[7]]) as f64;
    let z = f32::from_le_bytes([b[8], b[9], b[10], b[11]]) as f64;
    [x, y, z]
}

fn parse_ascii_stl(bytes: &[u8]) -> Result<Vec<[[f64; 3]; 3]>, ImportError> {
    let text = std::str::from_utf8(bytes)
        .map_err(|_| ImportError::Mesh("ASCII STL is not valid UTF-8".to_string()))?;
    let mut tris = Vec::new();
    let mut verts: Vec<[f64; 3]> = Vec::with_capacity(3);
    for line in text.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("vertex") {
            let mut it = rest.split_whitespace();
            let x = parse_f64_tok(it.next(), "STL vertex x")?;
            let y = parse_f64_tok(it.next(), "STL vertex y")?;
            let z = parse_f64_tok(it.next(), "STL vertex z")?;
            verts.push([x, y, z]);
            if verts.len() == 3 {
                tris.push([verts[0], verts[1], verts[2]]);
                verts.clear();
            }
        }
    }
    if tris.is_empty() {
        return Err(ImportError::Mesh(
            "ASCII STL contains no triangles".to_string(),
        ));
    }
    Ok(tris)
}

fn parse_f64_tok(tok: Option<&str>, label: &str) -> Result<f64, ImportError> {
    let s = tok.ok_or_else(|| ImportError::Mesh(format!("missing {label}")))?;
    s.parse::<f64>()
        .map_err(|_| ImportError::Mesh(format!("invalid float for {label}: '{s}'")))
}

#[track_caller]
fn assemble_soup_solid(
    raw_tris: &[[[f64; 3]; 3]],
    opts: &MeshImportOptions,
    default_name: &str,
) -> Result<ImportedMesh, ImportError> {
    if raw_tris.is_empty() {
        return Err(ImportError::Mesh("mesh contains 0 triangles".to_string()));
    }
    let scale = opts.scale;
    let inv_tol = 1.0 / opts.weld_tolerance_mm.max(1e-7);

    let mut vertices: Vec<[f64; 3]> = Vec::new();
    let mut grid: HashMap<(i64, i64, i64), u32> = HashMap::new();
    let mut triangles: Vec<[u32; 3]> = Vec::with_capacity(raw_tris.len());

    let mut intern = |p: [f64; 3]| -> u32 {
        let sp = [p[0] * scale, p[1] * scale, p[2] * scale];
        let key = (
            (sp[0] * inv_tol).round() as i64,
            (sp[1] * inv_tol).round() as i64,
            (sp[2] * inv_tol).round() as i64,
        );
        if let Some(&idx) = grid.get(&key) {
            idx
        } else {
            let idx = vertices.len() as u32;
            vertices.push(sp);
            grid.insert(key, idx);
            idx
        }
    };

    for &[v0, v1, v2] in raw_tris {
        let a = intern(v0);
        let b = intern(v1);
        let c = intern(v2);
        if a != b && b != c && c != a {
            triangles.push([a, b, c]);
        }
    }

    let mut solid = Solid::from_mesh(&vertices, &triangles).map_err(ImportError::Mesh)?;
    if opts.center_xy {
        let b = solid.bounds();
        let c = b.center();
        solid = solid.translate((-c[0]).mm(), (-c[1]).mm(), 0.mm());
    }
    if opts.seat_on_bed {
        solid = solid.align(Align::Bottom, Bed::z0());
    }
    let name = opts.name.as_deref().unwrap_or(default_name);
    solid = solid.named(name);
    let bounds = solid.bounds();

    Ok(ImportedMesh {
        solid,
        original_triangles: raw_tris.len(),
        welded_vertices: vertices.len(),
        bounds,
    })
}
