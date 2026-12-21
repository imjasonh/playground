//! Structured spatial introspection (`fab inspect --json`).

use fabio_core::{Aabb3, BuildOutput};
use serde::{Deserialize, Serialize};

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
    pub z_slice: Option<SliceSummary>,
}

/// Summary of a 2D cross-section taken at `z_mm`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SliceSummary {
    pub z_mm: f64,
    pub contour_count: usize,
    pub area_mm2: f64,
}

/// Computes exact bounds, volume, surface area, shell count, and optional Z-slice summary.
pub fn inspect_build(out: &BuildOutput, z_slice: Option<f64>) -> InspectReport {
    let m = out.plate.combined_manifold();
    let bounds = Aabb3::from_manifold(&m);
    let size_mm = bounds.size();
    let gl = m.get_mesh_gl64(0);
    let shells = m.decompose().len();
    let slice_summary = z_slice.map(|z| {
        let cs = m.slice(z);
        SliceSummary {
            z_mm: z,
            contour_count: cs.num_contour(),
            area_mm2: cs.area(),
        }
    });

    InspectReport {
        part_count: out.plate.items.len(),
        shell_count: shells,
        bounds,
        size_mm,
        volume_mm3: m.volume(),
        surface_area_mm2: m.surface_area(),
        center_of_mass_mm: bounds.center(),
        triangle_count: gl.tri_verts.len() / 3,
        z_slice: slice_summary,
    }
}
