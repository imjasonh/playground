//! Structured spatial introspection (`fab inspect --json`).

use fabio_core::{Aabb3, BuildOutput, manifold_center_of_mass};
use manifold_rust::manifold::Manifold;
use parry3d_f64::math::{Pose, Vector};
use parry3d_f64::query;
use parry3d_f64::shape::TriMesh;
use serde::{Deserialize, Serialize};

/// Per-part spatial summary on the build plate.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PartSummary {
    pub name: String,
    pub shell_count: usize,
    pub bounds: Aabb3,
    pub size_mm: [f64; 3],
    pub volume_mm3: f64,
    pub surface_area_mm2: f64,
    pub center_of_mass_mm: [f64; 3],
}

/// Pairwise separation or penetration between two named solids.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PairwiseDistance {
    pub part_a: String,
    pub part_b: String,
    pub distance_mm: f64,
    pub overlap_mm3: f64,
}

/// Exact numeric inspection summary for a built plate.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct InspectReport {
    pub part_count: usize,
    pub shell_count: usize,
    pub bounds: Aabb3,
    pub size_mm: [f64; 3],
    pub volume_mm3: f64,
    pub surface_area_mm2: f64,
    pub center_of_mass_mm: [f64; 3],
    pub triangle_count: usize,
    pub parts: Vec<PartSummary>,
    pub z_slice: Option<SliceSummary>,
    pub pairwise_distance: Option<PairwiseDistance>,
}

/// Summary of a 2D cross-section taken at `z_mm`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SliceSummary {
    pub z_mm: f64,
    pub contour_count: usize,
    pub area_mm2: f64,
}

fn to_trimesh(m: &Manifold) -> Option<TriMesh> {
    let gl = m.get_mesh_gl64(0);
    let np = gl.num_prop as usize;
    if np < 3 || gl.tri_verts.len() < 3 {
        return None;
    }
    let num_verts = gl.vert_properties.len() / np;
    let verts: Vec<Vector> = (0..num_verts)
        .map(|i| {
            let b = i * np;
            Vector::new(
                gl.vert_properties[b],
                gl.vert_properties[b + 1],
                gl.vert_properties[b + 2],
            )
        })
        .collect();
    let indices: Vec<[u32; 3]> = gl
        .tri_verts
        .as_chunks::<3>()
        .0
        .iter()
        .map(|c| [c[0] as u32, c[1] as u32, c[2] as u32])
        .collect();
    TriMesh::new(verts, indices).ok()
}

/// Computes exact minimum separation (negative if overlapping) between two
/// named parts in `Assembly` (falling back to `Plate`).
pub fn measure_pairwise_distance(
    out: &BuildOutput,
    part_a: &str,
    part_b: &str,
) -> Option<PairwiseDistance> {
    let find = |name: &str| -> Option<&Manifold> {
        out.assembly
            .solids
            .iter()
            .find(|s| s.name == name)
            .map(|s| s.manifold.as_ref())
            .or_else(|| {
                out.assembly
                    .keepouts
                    .iter()
                    .find(|k| k.name == name)
                    .map(|k| k.manifold.as_ref())
            })
            .or_else(|| {
                out.plate
                    .items
                    .iter()
                    .find(|i| i.name == name)
                    .map(|i| i.manifold.as_ref())
            })
    };
    let ma = find(part_a)?;
    let mb = find(part_b)?;
    let overlap_mm3 = ma.intersection(mb).volume();
    let distance_mm = if overlap_mm3 > 1e-6 {
        -overlap_mm3.cbrt()
    } else if let (Some(ta), Some(tb)) = (to_trimesh(ma), to_trimesh(mb)) {
        query::distance(&Pose::IDENTITY, &ta, &Pose::IDENTITY, &tb)
            .map(|sd| sd.distance)
            .unwrap_or(0.0)
    } else {
        0.0
    };
    Some(PairwiseDistance {
        part_a: part_a.to_string(),
        part_b: part_b.to_string(),
        distance_mm,
        overlap_mm3,
    })
}

/// Computes exact bounds, volume, surface area, volumetric center of mass,
/// shell count, per-part summaries, and optional Z-slice / pairwise distance.
pub fn inspect_build(out: &BuildOutput, z_slice: Option<f64>) -> InspectReport {
    inspect_build_filtered(out, None, z_slice, None)
}

/// Extended inspection supporting `--part <name>`, `--z-slice`, and `--distance a,b`.
pub fn inspect_build_filtered(
    out: &BuildOutput,
    part_filter: Option<&str>,
    z_slice: Option<f64>,
    distance_pair: Option<(&str, &str)>,
) -> InspectReport {
    let selected: Vec<_> = if let Some(filter) = part_filter {
        out.plate
            .items
            .iter()
            .filter(|i| i.name == filter)
            .collect()
    } else {
        out.plate.items.iter().collect()
    };

    let m = if part_filter.is_some() {
        let parts: Vec<Manifold> = selected.iter().map(|i| (*i.manifold).clone()).collect();
        if parts.is_empty() {
            Manifold::empty()
        } else {
            Manifold::compose(&parts)
        }
    } else {
        out.plate.combined_manifold()
    };

    let bounds = Aabb3::from_manifold(&m);
    let size_mm = bounds.size();
    let gl = m.get_mesh_gl64(0);
    let shells = m.decompose().len();
    let parts = selected
        .iter()
        .map(|item| {
            let pb = Aabb3::from_manifold(&item.manifold);
            PartSummary {
                name: item.name.clone(),
                shell_count: item.manifold.decompose().len(),
                bounds: pb,
                size_mm: pb.size(),
                volume_mm3: item.manifold.volume(),
                surface_area_mm2: item.manifold.surface_area(),
                center_of_mass_mm: manifold_center_of_mass(&item.manifold),
            }
        })
        .collect();
    let slice_summary = z_slice.map(|z| {
        let cs = m.slice(z);
        SliceSummary {
            z_mm: z,
            contour_count: cs.num_contour(),
            area_mm2: cs.area(),
        }
    });
    let pairwise_distance = distance_pair.and_then(|(a, b)| measure_pairwise_distance(out, a, b));

    InspectReport {
        part_count: selected.len(),
        shell_count: shells,
        bounds,
        size_mm,
        volume_mm3: m.volume(),
        surface_area_mm2: m.surface_area(),
        center_of_mass_mm: manifold_center_of_mass(&m),
        triangle_count: gl.tri_verts.len() / 3,
        parts,
        z_slice: slice_summary,
        pairwise_distance,
    }
}
