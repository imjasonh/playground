//! Structured spatial introspection (`fab inspect --json`).

use fabio_core::{Aabb3, BuildOutput, Filament, Printer, manifold_center_of_mass};
use manifold_rust::manifold::Manifold;
use parry3d_f64::math::{Pose, Vector};
use parry3d_f64::query;
use parry3d_f64::shape::TriMesh;
use serde::{Deserialize, Serialize};

/// Configuration for analytical FDM print time, filament mass, and multi-filament
/// purge/toolchange estimation.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct PrintEstimateConfig {
    /// Sparse infill density (`0.0..=1.0`, default `0.15` = 15%).
    pub infill_density: f64,
    /// Number of perimeter wall loops (default `3`).
    pub wall_loops: usize,
    /// Filament material density in g/cm³ (PLA ≈ `1.24`, PETG ≈ `1.27`, ABS ≈ `1.04`).
    pub filament_density_g_cm3: f64,
    /// Effective average volumetric flow rate in mm³/s including travel & acceleration
    /// (default `10.0` mm³/s).
    pub volumetric_flow_mm3_s: f64,
    /// Time in seconds per AMS/MMU automated filament swap (cut + retract + load + flush).
    /// Default `75.0` s for single-nozzle AMS; use `10.0` s for dual-nozzle/toolchanger.
    pub swap_time_s: f64,
    /// Nominal purge/flush volume per AMS swap in mm³ (default `350.0` mm³ ≈ `0.43 g` PLA).
    /// Automatically scaled up to `1.5×` for dark → light transitions and `0.7×` for light → dark.
    pub base_flush_mm3: f64,
    /// Prime/wipe tower extruded volume per layer (mm³) up to the highest multi-color layer.
    pub prime_tower_mm3_per_layer: f64,
    /// Time in seconds per manual single-extruder `M600` filament swap (default `90.0` s).
    pub manual_m600_swap_time_s: f64,
    /// Purge volume per manual `M600` swap in mm³ (default `200.0` mm³).
    pub manual_m600_flush_mm3: f64,
}

impl PrintEstimateConfig {
    /// Typical Bambu Lab AMS / Prusa MMU single-nozzle multi-color defaults (`75 s` & `350 mm³` flush/swap).
    pub fn bambu_ams() -> Self {
        Self {
            infill_density: 0.15,
            wall_loops: 3,
            filament_density_g_cm3: 1.24,
            volumetric_flow_mm3_s: 10.0,
            swap_time_s: 75.0,
            base_flush_mm3: 350.0,
            prime_tower_mm3_per_layer: 25.0,
            manual_m600_swap_time_s: 90.0,
            manual_m600_flush_mm3: 200.0,
        }
    }

    /// Multi-nozzle / toolchanger defaults (`10 s` & `40 mm³` prime/swap, minimal purge waste).
    pub fn toolchanger() -> Self {
        Self {
            swap_time_s: 10.0,
            base_flush_mm3: 40.0,
            prime_tower_mm3_per_layer: 12.0,
            ..Self::bambu_ams()
        }
    }
}

impl Default for PrintEstimateConfig {
    fn default() -> Self {
        Self::bambu_ams()
    }
}

/// Per-filament-slot volume, mass, and purge breakdown.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FilamentUsage {
    pub slot: u8,
    pub name: String,
    pub hex: String,
    pub material: String,
    pub model_volume_mm3: f64,
    pub extruded_volume_mm3: f64,
    pub part_grams: f64,
    pub purge_grams: f64,
    pub total_grams: f64,
}

/// Analytical FDM print-time, filament-mass, and multi-filament toolchange/purge estimate.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PrintEstimate {
    pub layer_count: usize,
    pub multicolor_layers: usize,
    pub ams_toolchanges: usize,
    pub manual_color_changes: usize,
    pub insert_pauses: usize,
    pub part_grams: f64,
    pub purge_grams: f64,
    pub prime_tower_grams: f64,
    pub total_grams: f64,
    pub extrusion_time_s: f64,
    pub toolchange_time_s: f64,
    pub total_time_s: f64,
    pub per_filament: Vec<FilamentUsage>,
}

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
    pub print_estimate: PrintEstimate,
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
    let print_estimate = estimate_print(out, &Printer::current(), &PrintEstimateConfig::default());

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
        print_estimate,
    }
}

fn srgb_luminance(rgb: [u8; 3]) -> f64 {
    (0.2126 * rgb[0] as f64 + 0.7152 * rgb[1] as f64 + 0.0722 * rgb[2] as f64) / 255.0
}

/// Estimates filament mass (part + color-transition-aware purge + prime tower) and
/// total print time (extrusion + AMS toolchanges + manual `M600` swaps) for `out.plate`.
///
/// Counts exact AMS toolchanges layer-by-layer using greedy carryover ordering (starting
/// each layer on the filament that finished the previous layer to minimize swaps), and
/// scales flush volume by luminance transition (`dark -> light` up to `1.5×`, `light -> dark`
/// down to `0.7×`). Single-color plates (including multi-color models instantiated with one
/// color) report `0` toolchanges, `0` purge grams, and `0` toolchange time.
pub fn estimate_print(
    out: &BuildOutput,
    printer: &Printer,
    cfg: &PrintEstimateConfig,
) -> PrintEstimate {
    let lh = printer.layer_h.as_mm_f64().max(0.05);
    let nozzle = printer.nozzle.as_mm_f64().max(0.2);
    let wall_t = (cfg.wall_loops.max(1) as f64) * nozzle;
    let infill = cfg.infill_density.clamp(0.0, 1.0);
    let g_per_mm3 = cfg.filament_density_g_cm3.max(0.5) / 1000.0;
    let flow = cfg.volumetric_flow_mm3_s.max(0.5);

    let plate = &out.plate;
    let bounds = plate.bounds();
    let max_z = if plate.items.is_empty() {
        0.0
    } else {
        (bounds.max[2] - bounds.min[2]).max(0.0)
    };
    let layer_count = if max_z > 1e-4 {
        (max_z / lh).ceil() as usize
    } else {
        0
    };

    struct SlotAccum {
        filament: Filament,
        model_vol: f64,
        extruded_vol: f64,
        z_ranges: Vec<(f64, f64)>,
    }

    // Group placed items by filament slot (or default slot 1 when untagged).
    let mut slot_info: std::collections::BTreeMap<u8, SlotAccum> =
        std::collections::BTreeMap::new();
    for item in &plate.items {
        let fil = item
            .filament
            .clone()
            .unwrap_or_else(|| Filament::new(1, "default", [204, 204, 204]));
        let vol = item.manifold.volume().max(0.0);
        let area = item.manifold.surface_area().max(0.0);
        let shell_vol = (area * wall_t).min(vol);
        let extruded = shell_vol + (vol - shell_vol) * infill;
        let bb = Aabb3::from_manifold(&item.manifold);
        let entry = slot_info.entry(fil.slot).or_insert_with(|| SlotAccum {
            filament: fil,
            model_vol: 0.0,
            extruded_vol: 0.0,
            z_ranges: Vec::new(),
        });
        entry.model_vol += vol;
        entry.extruded_vol += extruded;
        entry.z_ranges.push((bb.min[2], bb.max[2]));
    }

    let mut per_slot_purge_mm3: std::collections::BTreeMap<u8, f64> =
        std::collections::BTreeMap::new();
    let mut ams_toolchanges = 0usize;
    let mut multicolor_layers = 0usize;
    let mut highest_mc_layer = 0usize;

    // Layer-by-layer AMS toolchange & color-transition flush calculation.
    // Only runs when the plate genuinely has > 1 distinct item color.
    if plate.has_multiple_item_colors() && layer_count > 0 {
        let mut active_slot: Option<u8> = None;
        for layer in 0..layer_count {
            let z_mid = bounds.min[2] + (layer as f64 + 0.5) * lh;
            let mut present: Vec<u8> = slot_info
                .iter()
                .filter_map(|(&slot, acc)| {
                    if acc
                        .z_ranges
                        .iter()
                        .any(|&(z0, z1)| z_mid >= z0 && z_mid <= z1)
                    {
                        Some(slot)
                    } else {
                        None
                    }
                })
                .collect();
            if present.is_empty() {
                continue;
            }
            if present.len() > 1 {
                multicolor_layers += 1;
                highest_mc_layer = layer + 1;
            }

            // Greedy carryover: if the active slot is present on this layer, print it first
            // to avoid an unnecessary toolchange at the layer boundary.
            if let Some(cur) = active_slot
                && let Some(pos) = present.iter().position(|&s| s == cur)
            {
                present.swap(0, pos);
            }

            for slot in present {
                if let Some(prev) = active_slot
                    && prev != slot
                {
                    ams_toolchanges += 1;
                    let l_prev = slot_info
                        .get(&prev)
                        .map(|acc| srgb_luminance(acc.filament.rgb))
                        .unwrap_or(0.5);
                    let l_next = slot_info
                        .get(&slot)
                        .map(|acc| srgb_luminance(acc.filament.rgb))
                        .unwrap_or(0.5);
                    // Dark -> light transitions require heavier flushing than light -> dark.
                    let mult = (1.0 + 0.5 * (l_next - l_prev)).clamp(0.7, 1.5);
                    *per_slot_purge_mm3.entry(slot).or_default() += cfg.base_flush_mm3 * mult;
                }
                active_slot = Some(slot);
            }
        }
    }

    let prime_tower_mm3 = if ams_toolchanges > 0 {
        (highest_mc_layer as f64) * cfg.prime_tower_mm3_per_layer
    } else {
        0.0
    };

    // Single-extruder effective M600 color changes (no-op same-color swaps already elided).
    let effective_swaps = plate.effective_color_changes(printer);
    let manual_color_changes = effective_swaps.len();
    for cc in &effective_swaps {
        *per_slot_purge_mm3.entry(cc.filament.slot).or_default() += cfg.manual_m600_flush_mm3;
        slot_info
            .entry(cc.filament.slot)
            .or_insert_with(|| SlotAccum {
                filament: cc.filament.clone(),
                model_vol: 0.0,
                extruded_vol: 0.0,
                z_ranges: Vec::new(),
            });
    }

    let insert_pauses = plate.coalesced_pauses(printer).len();

    let mut per_filament = Vec::with_capacity(slot_info.len());
    let mut part_extruded_mm3 = 0.0;
    let mut flush_mm3 = 0.0;
    for (slot, acc) in slot_info {
        let p_mm3 = per_slot_purge_mm3.get(&slot).copied().unwrap_or(0.0);
        part_extruded_mm3 += acc.extruded_vol;
        flush_mm3 += p_mm3;
        let part_g = acc.extruded_vol * g_per_mm3;
        let purge_g = p_mm3 * g_per_mm3;
        let hex = acc.filament.hex();
        per_filament.push(FilamentUsage {
            slot,
            name: acc.filament.name,
            hex,
            material: acc.filament.material,
            model_volume_mm3: acc.model_vol,
            extruded_volume_mm3: acc.extruded_vol,
            part_grams: part_g,
            purge_grams: purge_g,
            total_grams: part_g + purge_g,
        });
    }

    let part_grams = part_extruded_mm3 * g_per_mm3;
    let prime_tower_grams = prime_tower_mm3 * g_per_mm3;
    let purge_grams = flush_mm3 * g_per_mm3 + prime_tower_grams;
    let total_grams = part_grams + purge_grams;

    let extrusion_time_s = (part_extruded_mm3 + prime_tower_mm3) / flow;
    let toolchange_time_s = (ams_toolchanges as f64) * cfg.swap_time_s
        + (manual_color_changes as f64) * cfg.manual_m600_swap_time_s;
    let total_time_s = extrusion_time_s + toolchange_time_s;

    PrintEstimate {
        layer_count,
        multicolor_layers,
        ams_toolchanges,
        manual_color_changes,
        insert_pauses,
        part_grams,
        purge_grams,
        prime_tower_grams,
        total_grams,
        extrusion_time_s,
        toolchange_time_s,
        total_time_s,
        per_filament,
    }
}
