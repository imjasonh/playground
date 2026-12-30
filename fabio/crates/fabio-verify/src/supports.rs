//! Native, parametric, physics-informed minimal FDM support generation.
//!
//! Combines three research-backed techniques into a pure-Rust, deterministic generator:
//! 1. **Bridge-aware Poisson-disc overhang & island sampling**
//! 2. **Intermediate-layer rigid-body stability sweep** (Dumas et al. 2014 + lateral nozzle drag)
//! 3. **`parry3d-f64` BVH collision-free routing + greedy tree merging** (Vanek et al. 2014)

use fabio_core::{
    Angle, CoolingProfile, Diameter, Length, ModifierSettings, Placement, Plate, Printer, Radius,
    RigidTransform, Shape, Solid, UnitExt, cylinder_segments, cylinder_tapered, with_active_ctx,
};
use parry3d_f64::math::Vector;
use parry3d_f64::query::{Ray, RayCast};
use parry3d_f64::shape::TriMesh;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Structural style of generated native FDM supports.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SupportStyle {
    OrganicTree,
    BridgeScaffold,
    MinimalPillars,
}

/// Why a particular support touchpoint was placed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SupportReason {
    HangingIsland,
    OverhangRegion,
    PhysicsStability,
}

/// A single generated support touchpoint on the underside of the part.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SupportPoint {
    pub position_mm: [f64; 3],
    pub normal: [f64; 3],
    pub reason: SupportReason,
}

/// Parametric, printer- and material-tunable configuration for native FDM support generation.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SupportConfig {
    pub style: SupportStyle,
    pub overhang_threshold: Angle,
    pub top_z_gap: Length,
    pub xy_clearance: Length,
    pub tip_diameter: Diameter,
    pub min_branch_diameter: Diameter,
    pub max_trunk_diameter: Diameter,
    pub max_branch_angle: Angle,
    pub touchpoint_spacing: Length,
    pub build_plate_only: bool,
    pub physics_stability: bool,
    pub nozzle_lateral_force_n: f64,
    pub effective_density_g_cm3: f64,
    pub bed_adhesion_margin: Length,
    pub brim_pad_radius: Radius,
    pub brim_pad_height: Length,
    pub taper_angle: Angle,
    /// Per-part slicer overrides applied to the native support mesh itself
    /// (`enable_support=0`, single wall, 0% infill, capped speed).
    #[serde(default = "ModifierSettings::native_support_body")]
    pub support_body_settings: ModifierSettings,
    /// Modifier-volume overrides wrapped around each support tip / overhang contact
    /// zone to slow down walls, bridges, and overhangs during interface layers.
    #[serde(default = "ModifierSettings::support_interface_slowdown")]
    pub interface_modifier_settings: ModifierSettings,
    /// XY radius of the interface slowdown modifier disc around each touchpoint.
    pub interface_zone_radius: Radius,
    /// Vertical thickness of the interface slowdown band spanning the tip and first
    /// bridging layers above it.
    pub interface_zone_height: Length,
    /// Radius of the flat, 32°-flared breakaway interface cap at the top of each
    /// flat-overhang support tip (`0.mm().rad()` disables caps for pinpoint-only mode).
    pub interface_cap_radius: Radius,
    /// Vertical thickness of the flat breakaway interface cap & connecting rails
    /// (typically 2 layers = `0.40 mm`).
    pub interface_cap_height: Length,
    /// Maximum XY span between two co-planar flat-overhang caps to link with a
    /// self-bridging breakaway interface rail (`0.mm()` disables rails).
    pub interface_cap_bridge_span: Length,
    /// Optional project-level filament cooling / fan / min-layer-time preset
    /// exported to `Metadata/project_settings.config` when enabled on the plate.
    #[serde(default)]
    pub cooling_profile: Option<CoolingProfile>,
}

impl Default for SupportConfig {
    fn default() -> Self {
        Self::pla_04mm()
    }
}

impl SupportConfig {
    pub fn for_printer(printer: &Printer) -> Self {
        let nozzle_mm = printer.nozzle.as_mm_f64();
        let layer_mm = printer.layer_h.as_mm_f64();
        let bridge_mm = printer.max_bridge.as_mm_f64();
        Self {
            style: SupportStyle::OrganicTree,
            overhang_threshold: printer.max_overhang + 3.deg(),
            top_z_gap: Length::from_mm_f64((layer_mm * 1.0).clamp(0.15, 0.30)),
            xy_clearance: Length::from_mm_f64((nozzle_mm * 2.0).max(0.6)),
            tip_diameter: Length::from_mm_f64((nozzle_mm * 2.0).clamp(0.6, 1.4)).dia(),
            min_branch_diameter: Length::from_mm_f64((nozzle_mm * 4.0).clamp(1.2, 2.8)).dia(),
            max_trunk_diameter: Length::from_mm_f64((nozzle_mm * 12.0).clamp(3.6, 8.0)).dia(),
            max_branch_angle: 35.deg(),
            touchpoint_spacing: Length::from_mm_f64((bridge_mm * 0.65).clamp(5.0, 14.0)),
            build_plate_only: true,
            physics_stability: true,
            nozzle_lateral_force_n: 0.35,
            effective_density_g_cm3: 0.35,
            bed_adhesion_margin: 2.0.mm(),
            brim_pad_radius: 3.5.mm().rad(),
            brim_pad_height: Length::from_mm_f64((layer_mm * 2.0).clamp(0.3, 0.6)),
            taper_angle: 2.5.deg(),
            support_body_settings: ModifierSettings::native_support_body(),
            interface_modifier_settings: ModifierSettings::support_interface_slowdown(),
            interface_zone_radius: Length::from_mm_f64((nozzle_mm * 6.0).clamp(2.0, 4.0)).rad(),
            interface_zone_height: Length::from_mm_f64((layer_mm * 10.0).clamp(1.6, 3.0)),
            interface_cap_radius: Length::from_mm_f64((nozzle_mm * 3.5).clamp(1.2, 2.0)).rad(),
            interface_cap_height: Length::from_mm_f64((layer_mm * 2.0).clamp(0.32, 0.60)),
            interface_cap_bridge_span: 0.mm(),
            cooling_profile: Some(CoolingProfile::pla_overhang_heavy()),
        }
    }

    pub fn pla_04mm() -> Self {
        Self {
            style: SupportStyle::OrganicTree,
            overhang_threshold: 48.deg(),
            top_z_gap: 0.20.mm(),
            xy_clearance: 0.80.mm(),
            tip_diameter: 0.80.mm().dia(),
            min_branch_diameter: 1.80.mm().dia(),
            max_trunk_diameter: 5.50.mm().dia(),
            max_branch_angle: 35.deg(),
            touchpoint_spacing: 8.5.mm(),
            build_plate_only: true,
            physics_stability: true,
            nozzle_lateral_force_n: 0.35,
            effective_density_g_cm3: 0.35,
            bed_adhesion_margin: 2.0.mm(),
            brim_pad_radius: 4.0.mm().rad(),
            brim_pad_height: 0.40.mm(),
            taper_angle: 2.5.deg(),
            support_body_settings: ModifierSettings::native_support_body(),
            interface_modifier_settings: ModifierSettings::support_interface_slowdown(),
            interface_zone_radius: 2.5.mm().rad(),
            interface_zone_height: 2.0.mm(),
            interface_cap_radius: 1.4.mm().rad(),
            interface_cap_height: 0.40.mm(),
            interface_cap_bridge_span: 0.mm(),
            cooling_profile: Some(CoolingProfile::pla_overhang_heavy()),
        }
    }

    pub fn petg_04mm() -> Self {
        Self {
            overhang_threshold: 45.deg(),
            top_z_gap: 0.25.mm(),
            xy_clearance: 1.00.mm(),
            tip_diameter: 1.00.mm().dia(),
            min_branch_diameter: 2.20.mm().dia(),
            max_trunk_diameter: 6.50.mm().dia(),
            max_branch_angle: 34.deg(),
            touchpoint_spacing: 7.5.mm(),
            nozzle_lateral_force_n: 0.55,
            brim_pad_radius: 4.5.mm().rad(),
            interface_cap_radius: 1.6.mm().rad(),
            cooling_profile: Some(CoolingProfile::petg()),
            ..Self::pla_04mm()
        }
    }

    pub fn abs_enclosed() -> Self {
        Self {
            overhang_threshold: 42.deg(),
            top_z_gap: 0.18.mm(),
            xy_clearance: 0.90.mm(),
            tip_diameter: 1.00.mm().dia(),
            min_branch_diameter: 2.20.mm().dia(),
            max_trunk_diameter: 6.50.mm().dia(),
            max_branch_angle: 32.deg(),
            touchpoint_spacing: 7.0.mm(),
            nozzle_lateral_force_n: 0.45,
            effective_density_g_cm3: 0.30,
            brim_pad_radius: 5.0.mm().rad(),
            interface_cap_radius: 1.6.mm().rad(),
            cooling_profile: Some(CoolingProfile::abs_enclosed()),
            ..Self::pla_04mm()
        }
    }

    pub fn ultra_minimal() -> Self {
        Self {
            overhang_threshold: 52.deg(),
            top_z_gap: 0.22.mm(),
            tip_diameter: 0.65.mm().dia(),
            min_branch_diameter: 1.50.mm().dia(),
            max_trunk_diameter: 4.50.mm().dia(),
            max_branch_angle: 38.deg(),
            touchpoint_spacing: 11.0.mm(),
            nozzle_lateral_force_n: 0.25,
            interface_cap_radius: 0.mm().rad(),
            interface_cap_height: 0.mm(),
            interface_cap_bridge_span: 0.mm(),
            ..Self::pla_04mm()
        }
    }
}

/// Quantitative metrics for a generated support structure.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct SupportStats {
    pub touchpoint_count: usize,
    pub island_count: usize,
    pub overhang_count: usize,
    pub stability_count: usize,
    pub segment_count: usize,
    pub trunk_count: usize,
    pub interface_cap_count: usize,
    pub interface_rail_count: usize,
    pub part_volume_mm3: f64,
    pub support_volume_mm3: f64,
    pub support_to_part_ratio: f64,
    pub max_branch_angle_deg: f64,
}

/// Output of [`generate_supports`]: optional watertight support solid, interface
/// slowdown modifier volume, per-part/modifier slicer settings, optional cooling
/// profile, touchpoints, and metrics.
#[derive(Clone, Debug)]
pub struct SupportResult {
    pub supports: Option<Solid>,
    /// Union of thin modifier discs wrapping each support-tip / overhang interface band
    /// so slicers automatically slow down walls, bridges, and overhangs right at contact.
    pub interface_modifier: Option<Solid>,
    /// Per-part slicer settings for `supports` (`enable_support=0`, 1 wall, 0% infill, speed cap).
    pub support_settings: ModifierSettings,
    /// Modifier settings for `interface_modifier` (bridge/overhang/wall slowdown).
    pub interface_settings: ModifierSettings,
    /// Optional filament cooling / fan / min-layer-time preset (`Metadata/project_settings.config`).
    pub cooling_profile: Option<CoolingProfile>,
    pub touchpoints: Vec<SupportPoint>,
    pub stats: SupportStats,
}

impl SupportResult {
    /// Places the generated native support solid (with per-part settings), attaches the
    /// interface-zone slowdown modifier volume, and optionally applies the material's
    /// [`CoolingProfile`] (`Metadata/project_settings.config`) to `plate`.
    ///
    /// Pass `include_cooling = false` to emit only per-part/modifier overrides in
    /// `Metadata/model_settings.config` (leaving the user's slicer filament preset intact),
    /// or `true` to also emit fan / minimum-layer-time overrides in `Metadata/project_settings.config`.
    pub fn apply_to_plate(
        &self,
        mut plate: Plate,
        transform: RigidTransform,
        include_cooling: bool,
    ) -> Plate {
        if let Some(sup) = self.supports {
            plate = plate.place_with_settings(
                sup,
                Placement::Exact(transform),
                self.support_settings.clone(),
            );
        }
        if let Some(mod_vol) = self.interface_modifier
            && !self.interface_settings.is_empty()
        {
            plate = plate.add_modifier(mod_vol, transform, self.interface_settings.clone());
        }
        if include_cooling && let Some(cooling) = &self.cooling_profile {
            plate = plate.with_cooling(cooling.clone());
        }
        plate
    }
}

/// Generates minimal, parametric, physics-informed native FDM supports for `part`.
pub fn generate_supports(part: Solid, printer: &Printer, cfg: &SupportConfig) -> SupportResult {
    let manifold = with_active_ctx(|ctx| ctx.node(part.node_id()).manifold.clone());
    let mesh_gl = manifold.get_mesh_gl(-1);
    let num_prop = mesh_gl.num_prop.max(3) as usize;
    let num_vert = mesh_gl.vert_properties.len() / num_prop;
    let num_tri = mesh_gl.tri_verts.len() / 3;

    let mut verts: Vec<[f64; 3]> = Vec::with_capacity(num_vert);
    let mut z_min = f64::INFINITY;
    let mut z_max = f64::NEG_INFINITY;
    for vi in 0..num_vert {
        let base = vi * num_prop;
        let p = [
            mesh_gl.vert_properties[base] as f64,
            mesh_gl.vert_properties[base + 1] as f64,
            mesh_gl.vert_properties[base + 2] as f64,
        ];
        z_min = z_min.min(p[2]);
        z_max = z_max.max(p[2]);
        verts.push(p);
    }

    let z_shift = if z_min.is_finite() { -z_min } else { 0.0 };
    for v in &mut verts {
        v[2] += z_shift;
    }
    let height_mm = (z_max - z_min).max(0.0);
    let part_vol = manifold.volume().max(1e-6);

    let mut tris: Vec<[u32; 3]> = Vec::with_capacity(num_tri);
    for ti in 0..num_tri {
        let a = mesh_gl.tri_verts[ti * 3];
        let b = mesh_gl.tri_verts[ti * 3 + 1];
        let c = mesh_gl.tri_verts[ti * 3 + 2];
        if a != b && b != c && c != a {
            tris.push([a, b, c]);
        }
    }

    if verts.is_empty() || tris.is_empty() || height_mm < 1e-3 {
        return SupportResult {
            supports: None,
            interface_modifier: None,
            support_settings: cfg.support_body_settings.clone(),
            interface_settings: cfg.interface_modifier_settings.clone(),
            cooling_profile: cfg.cooling_profile.clone(),
            touchpoints: Vec::new(),
            stats: SupportStats {
                part_volume_mm3: part_vol,
                ..Default::default()
            },
        };
    }

    let parry_pts: Vec<Vector> = verts
        .iter()
        .map(|&[x, y, z]| Vector::new(x, y, z))
        .collect();
    let bvh = TriMesh::new(parry_pts, tris.clone()).expect("non-empty TriMesh");

    let layer_mm = printer.layer_h.as_mm_f64().max(0.05);
    let min_support_z = (layer_mm * 2.5).max(0.5);
    let spacing = cfg.touchpoint_spacing.as_mm_f64().max(2.0);
    let overhang_sin = cfg.overhang_threshold.as_rad_f64().sin();

    // Stage A: Hanging islands (strict local Z-minima with downward normal)
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); verts.len()];
    let mut vert_normal_z: Vec<f64> = vec![0.0; verts.len()];
    for &[a, b, c] in &tris {
        let (ai, bi, ci) = (a as usize, b as usize, c as usize);
        adj[ai].push(bi);
        adj[ai].push(ci);
        adj[bi].push(ai);
        adj[bi].push(ci);
        adj[ci].push(ai);
        adj[ci].push(bi);
        let n = cross3(sub3(verts[bi], verts[ai]), sub3(verts[ci], verts[ai]));
        vert_normal_z[ai] += n[2];
        vert_normal_z[bi] += n[2];
        vert_normal_z[ci] += n[2];
    }

    let mut touchpoints: Vec<SupportPoint> = Vec::new();
    let mut island_candidates: Vec<(f64, [f64; 3])> = Vec::new();
    let tip_inset = cfg.tip_diameter.to_radius().as_mm_f64().clamp(0.3, 0.8);
    for (vi, &p) in verts.iter().enumerate() {
        if p[2] <= min_support_z || adj[vi].is_empty() || vert_normal_z[vi] >= -1e-4 {
            continue;
        }
        let is_local_min = adj[vi].iter().all(|&nb| verts[nb][2] >= p[2] - 1e-4);
        if is_local_min {
            // If this vertex lies on an overhang corner/edge, nudge it inward by `tip_inset`
            // along the average XY direction of same-Z neighbors so the full support tip
            // sits underneath the overhang perimeter rather than hanging off the corner.
            let mut in_xy = [0.0_f64; 2];
            for &nb in &adj[vi] {
                if (verts[nb][2] - p[2]).abs() <= 0.15 {
                    let dx = verts[nb][0] - p[0];
                    let dy = verts[nb][1] - p[1];
                    let len = (dx * dx + dy * dy).sqrt();
                    if len > 1e-4 {
                        in_xy[0] += dx / len;
                        in_xy[1] += dy / len;
                    }
                }
            }
            let in_len = (in_xy[0] * in_xy[0] + in_xy[1] * in_xy[1]).sqrt();
            let mut pos = p;
            if in_len > 0.25 {
                let cand = [
                    p[0] + (in_xy[0] / in_len) * tip_inset,
                    p[1] + (in_xy[1] / in_len) * tip_inset,
                    p[2],
                ];
                let up_ray = Ray::new(
                    Vector::new(cand[0], cand[1], cand[2] - 0.15),
                    Vector::new(0.0, 0.0, 1.0),
                );
                if let Some(toi) = bvh.cast_local_ray(&up_ray, 0.35, false)
                    && toi <= 0.35
                {
                    pos = cand;
                }
            }
            island_candidates.push((pos[2], pos));
        }
    }
    island_candidates.sort_by(|a, b| a.0.total_cmp(&b.0));
    for (_, p) in island_candidates {
        if !too_close_xy(&touchpoints, p, spacing * 0.45) {
            touchpoints.push(SupportPoint {
                position_mm: p,
                normal: [0.0, 0.0, -1.0],
                reason: SupportReason::HangingIsland,
            });
        }
    }
    let island_count = touchpoints.len();

    // Stage B: Overhang triangles with bridge-aware Poisson-disc thinning
    let mut overhang_candidates: Vec<(f64, [f64; 3], [f64; 3])> = Vec::new();
    let max_bridge = printer.max_bridge.as_mm_f64();
    for &[a, b, c] in &tris {
        let va = verts[a as usize];
        let vb = verts[b as usize];
        let vc = verts[c as usize];
        let cross = cross3(sub3(vb, va), sub3(vc, va));
        let area2 = norm3(cross);
        if area2 < 0.08 {
            continue;
        }
        let n = scale3(cross, 1.0 / area2);
        if n[2] >= -overhang_sin {
            continue;
        }
        let centroid = [
            (va[0] + vb[0] + vc[0]) / 3.0,
            (va[1] + vb[1] + vc[1]) / 3.0,
            (va[2] + vb[2] + vc[2]) / 3.0,
        ];
        if centroid[2] <= min_support_z {
            continue;
        }
        if n[2] < -0.96 && is_self_supported_bridge(&bvh, centroid, max_bridge) {
            continue;
        }
        let priority = centroid[2] * 0.25 + (1.0 + n[2]) * 20.0;
        overhang_candidates.push((priority, centroid, n));
    }
    overhang_candidates.sort_by(|a, b| {
        a.0.total_cmp(&b.0)
            .then_with(|| a.1[0].total_cmp(&b.1[0]))
            .then_with(|| a.1[1].total_cmp(&b.1[1]))
    });

    for (_, p, n) in overhang_candidates {
        if !too_close_3d(&touchpoints, p, spacing) {
            touchpoints.push(SupportPoint {
                position_mm: p,
                normal: n,
                reason: SupportReason::OverhangRegion,
            });
        }
    }
    let overhang_count = touchpoints.len() - island_count;

    // Stage C: Physics-based intermediate-layer tipping + nozzle drag sweep
    let mut stability_count = 0usize;
    if cfg.physics_stability {
        let mut bed_pts: Vec<[f64; 2]> = verts
            .iter()
            .filter(|v| v[2] <= layer_mm * 1.5)
            .map(|v| [v[0], v[1]])
            .collect();
        for tp in &touchpoints {
            bed_pts.push([tp.position_mm[0], tp.position_mm[1]]);
        }
        let mut support_hull = convex_hull_2d(&bed_pts);
        let margin = cfg.bed_adhesion_margin.as_mm_f64();

        for step in 1..=12 {
            let z_cut = height_mm * (0.15 + 0.85 * (step as f64 / 12.0));
            let (mass_kg, com) =
                partial_mass_and_com(&verts, &tris, z_cut, cfg.effective_density_g_cm3);
            if mass_kg < 1e-6 || support_hull.len() < 3 {
                continue;
            }
            let hull_center = poly_centroid_2d(&support_hull);
            let mut tip_dir = [com[0] - hull_center[0], com[1] - hull_center[1]];
            let td_len = (tip_dir[0] * tip_dir[0] + tip_dir[1] * tip_dir[1]).sqrt();
            if td_len > 1e-4 {
                tip_dir[0] /= td_len;
                tip_dir[1] /= td_len;
            } else {
                tip_dir = [1.0, 0.0];
            }

            let weight_n = (mass_kg * 9.81).max(0.05);
            let drag_shift_mm = (cfg.nozzle_lateral_force_n * z_cut) / weight_n;
            let eff_shift = drag_shift_mm.min(z_cut * 0.35);
            let eff_com = [
                com[0] + tip_dir[0] * eff_shift,
                com[1] + tip_dir[1] * eff_shift,
            ];

            let signed_clearance = signed_distance_inside_convex_hull(eff_com, &support_hull);
            if signed_clearance < margin {
                let mut best_pt: Option<[f64; 3]> = None;
                let mut best_proj = f64::NEG_INFINITY;
                for &v in &verts {
                    if v[2] > min_support_z && v[2] <= z_cut {
                        let proj = (v[0] - hull_center[0]) * tip_dir[0]
                            + (v[1] - hull_center[1]) * tip_dir[1];
                        if proj > best_proj {
                            best_proj = proj;
                            best_pt = Some(v);
                        }
                    }
                }
                if let Some(p) = best_pt
                    && !too_close_xy(&touchpoints, p, spacing * 0.5)
                {
                    touchpoints.push(SupportPoint {
                        position_mm: p,
                        normal: [0.0, 0.0, -1.0],
                        reason: SupportReason::PhysicsStability,
                    });
                    stability_count += 1;
                    bed_pts.push([p[0], p[1]]);
                    support_hull = convex_hull_2d(&bed_pts);
                }
            }
        }
    }

    if touchpoints.is_empty() {
        return SupportResult {
            supports: None,
            interface_modifier: None,
            support_settings: cfg.support_body_settings.clone(),
            interface_settings: cfg.interface_modifier_settings.clone(),
            cooling_profile: cfg.cooling_profile.clone(),
            touchpoints,
            stats: SupportStats {
                part_volume_mm3: part_vol,
                ..Default::default()
            },
        };
    }

    // Stage D: Collision-free branch routing + tree merging / scaffold building
    let model_center_xy = {
        let mut sx = 0.0;
        let mut sy = 0.0;
        for &v in &verts {
            sx += v[0];
            sy += v[1];
        }
        [sx / verts.len() as f64, sy / verts.len() as f64]
    };

    let (segments, trunk_bases, max_angle_deg) =
        route_support_network(&touchpoints, &bvh, model_center_xy, printer, cfg);

    // Stage E: Construct watertight manifold geometry for tips, branches & pads
    let mut solids: Vec<Solid> = Vec::with_capacity(segments.len() + trunk_bases.len());
    let z_un = -z_shift;

    for seg in &segments {
        let top = [seg.top[0], seg.top[1], seg.top[2] + z_un];
        let bot = [seg.bot[0], seg.bot[1], seg.bot[2] + z_un];
        solids.push(tapered_strut(top, seg.r_top, bot, seg.r_bot, 12));
    }

    let pad_r = cfg.brim_pad_radius.as_mm_f64();
    let pad_h = cfg.brim_pad_height.as_mm_f64();
    let cap_pad_floor = cfg.interface_cap_radius.as_mm_f64() * 3.5;
    for &[bx, by, base_r] in &trunk_bases {
        let trunk_h = segments
            .iter()
            .filter(|s| s.bot[2] <= 0.1 && dist2_xy(s.bot, [bx, by, 0.0]) <= base_r + 1.0)
            .map(|s| s.top[2])
            .fold(0.0_f64, f64::max);
        let r_bot = pad_r
            .max(base_r + 1.4)
            .max(cap_pad_floor)
            .max((trunk_h * 0.18).min(10.0));
        let pad = cylinder_tapered(r_bot.mm().rad(), base_r.mm().rad(), pad_h.mm(), 16).translate(
            bx.mm(),
            by.mm(),
            (0.5 * pad_h + z_un).mm(),
        );
        solids.push(pad);
    }

    // Stage E2: Flat, self-supporting (<=32°) breakaway interface caps + co-planar
    // self-bridging interface rails underneath flat horizontal overhangs.
    let z_gap = cfg.top_z_gap.as_mm_f64();
    let tip_r = cfg.tip_diameter.to_radius().as_mm_f64();
    let branch_r = cfg.min_branch_diameter.to_radius().as_mm_f64();
    let xy_clr = cfg.xy_clearance.as_mm_f64();
    let cap_r_cfg = cfg.interface_cap_radius.as_mm_f64();
    let cap_h_cfg = cfg.interface_cap_height.as_mm_f64();
    let rail_span_max = cfg.interface_cap_bridge_span.as_mm_f64();
    let flare_tan = 32_f64.to_radians().tan();

    let mut caps: Vec<([f64; 3], f64, f64)> = Vec::new(); // (pos at z_tip, eff_cap_r, eff_cap_h)
    if cap_r_cfg > tip_r + 0.05 && cap_h_cfg >= 0.2 {
        for tp in &touchpoints {
            if tp.normal[2] > -0.82 {
                continue;
            }
            let z_tip = (tp.position_mm[2] - z_gap).max(0.2);
            let cap_h = cap_h_cfg.min(z_tip * 0.45);
            if cap_h < 0.18 || z_tip <= cap_h + 0.2 {
                continue;
            }
            let z_mid = z_tip - 0.5 * cap_h;

            // Keep horizontal clearance from any nearby vertical wall of the part.
            let mut safe_r = cap_r_cfg;
            for k in 0..8 {
                let ang = std::f64::consts::TAU * (k as f64) / 8.0;
                let ray = Ray::new(
                    Vector::new(tp.position_mm[0], tp.position_mm[1], z_mid),
                    Vector::new(ang.cos(), ang.sin(), 0.0),
                );
                if let Some(toi) = bvh.cast_local_ray(&ray, cap_r_cfg + xy_clr, false) {
                    safe_r = safe_r.min((toi - xy_clr * 0.5).max(tip_r));
                }
            }

            // Anchor the flare cone bottom at or below the strut neck (where the trunk
            // radius is `branch_r`) so there is zero horizontal step/ledge, while keeping
            // the flare angle <= 32°.
            let z_cap_bot = z_tip - cap_h;
            let tip_len = (1.8_f64).min(z_tip * 0.5);
            let neck_z = (z_tip - tip_len).max(0.0);
            let max_r_by_h = branch_r + z_cap_bot * flare_tan;
            let eff_r = safe_r.min(max_r_by_h);
            if eff_r <= tip_r + 0.05 {
                continue;
            }

            let min_flare_h = ((eff_r - branch_r).max(0.0)) / flare_tan;
            let z_flare_bot = (z_cap_bot - min_flare_h).min(neck_z).max(0.0);

            // Flat top contact pad [z_cap_bot, z_tip]
            let top_pad = cylinder_segments(eff_r.mm().rad(), cap_h.mm(), 16).translate(
                tp.position_mm[0].mm(),
                tp.position_mm[1].mm(),
                (z_cap_bot + 0.5 * cap_h + z_un).mm(),
            );
            solids.push(top_pad);

            // Self-supporting <=32° flare cone [z_flare_bot, z_cap_bot]
            if z_cap_bot - z_flare_bot >= 0.15 {
                let cone = cylinder_tapered(
                    branch_r.min(eff_r).mm().rad(),
                    eff_r.mm().rad(),
                    (z_cap_bot - z_flare_bot).mm(),
                    16,
                )
                .translate(
                    tp.position_mm[0].mm(),
                    tp.position_mm[1].mm(),
                    (0.5 * (z_flare_bot + z_cap_bot) + z_un).mm(),
                );
                solids.push(cone);
            }

            caps.push(([tp.position_mm[0], tp.position_mm[1], z_tip], eff_r, cap_h));
        }
    }

    let interface_cap_count = caps.len();
    let mut interface_rail_count = 0usize;
    if rail_span_max > 1.0 && caps.len() >= 2 {
        for i in 0..caps.len() {
            for j in (i + 1)..caps.len() {
                let (pa, ra, ha) = caps[i];
                let (pb, rb, hb) = caps[j];
                if (pa[2] - pb[2]).abs() > 0.25 {
                    continue;
                }
                let dxy = dist2_xy(pa, pb);
                let min_r = ra.min(rb);
                if dxy <= min_r * 1.1 || dxy > rail_span_max {
                    continue;
                }
                let z_top = pa[2].min(pb[2]);
                let rail_h = ha.min(hb);
                let z_mid = z_top - 0.5 * rail_h;
                let mid = [0.5 * (pa[0] + pb[0]), 0.5 * (pa[1] + pb[1]), z_mid];

                // Only connect caps with a breakaway rail if the path is clear of the model
                // and an overhang surface actually sits directly above the midpoint.
                if segment_hits_model(&bvh, [pa[0], pa[1], z_mid], [pb[0], pb[1], z_mid]) {
                    continue;
                }
                let up_ray = Ray::new(
                    Vector::new(mid[0], mid[1], z_top - 0.1),
                    Vector::new(0.0, 0.0, 1.0),
                );
                let has_overhang_above = bvh.cast_local_ray(&up_ray, z_gap + 0.65, false).is_some();
                if !has_overhang_above {
                    continue;
                }

                let dx = (pb[0] - pa[0]) / dxy;
                let dy = (pb[1] - pa[1]) / dxy;
                let nx = -dy;
                let ny = dx;
                let hw = (min_r * 0.55).max(0.5);
                let z0 = z_top - rail_h + z_un;
                let z1 = z_top + z_un;
                let pts = [
                    [pa[0] + nx * hw, pa[1] + ny * hw, z0],
                    [pa[0] - nx * hw, pa[1] - ny * hw, z0],
                    [pb[0] + nx * hw, pb[1] + ny * hw, z0],
                    [pb[0] - nx * hw, pb[1] - ny * hw, z0],
                    [pa[0] + nx * hw, pa[1] + ny * hw, z1],
                    [pa[0] - nx * hw, pa[1] - ny * hw, z1],
                    [pb[0] + nx * hw, pb[1] + ny * hw, z1],
                    [pb[0] - nx * hw, pb[1] - ny * hw, z1],
                ];
                solids.push(Solid::hull_points(&pts));
                interface_rail_count += 1;
            }
        }
    }

    let support_solid = Solid::union_all(&solids).named("fabio_native_supports");
    let sup_vol = support_solid.volume().as_mm3();

    // Stage F: Construct automatic interface-zone slowdown modifier volume around
    // each support tip and the first bridging layers immediately above it.
    let zone_r = cfg.interface_zone_radius.as_mm_f64();
    let zone_h = cfg.interface_zone_height.as_mm_f64();
    let interface_modifier =
        if !cfg.interface_modifier_settings.is_empty() && zone_r > 0.1 && zone_h > 0.1 {
            let mut discs: Vec<Solid> = Vec::with_capacity(touchpoints.len());
            for tp in &touchpoints {
                let z_center = (tp.position_mm[2] + 0.2 * zone_h).max(0.5 * zone_h) + z_un;
                let disc = cylinder_segments(zone_r.mm().rad(), zone_h.mm(), 12).translate(
                    tp.position_mm[0].mm(),
                    tp.position_mm[1].mm(),
                    z_center.mm(),
                );
                discs.push(disc);
            }
            Some(Solid::union_all(&discs).named("fabio_support_interface_slowdown"))
        } else {
            None
        };

    let stats = SupportStats {
        touchpoint_count: touchpoints.len(),
        island_count,
        overhang_count,
        stability_count,
        segment_count: segments.len(),
        trunk_count: trunk_bases.len(),
        interface_cap_count,
        interface_rail_count,
        part_volume_mm3: part_vol,
        support_volume_mm3: sup_vol,
        support_to_part_ratio: sup_vol / part_vol,
        max_branch_angle_deg: max_angle_deg,
    };

    SupportResult {
        supports: Some(support_solid),
        interface_modifier,
        support_settings: cfg.support_body_settings.clone(),
        interface_settings: cfg.interface_modifier_settings.clone(),
        cooling_profile: cfg.cooling_profile.clone(),
        touchpoints,
        stats,
    }
}

#[derive(Clone, Debug)]
struct StrutSegment {
    top: [f64; 3],
    bot: [f64; 3],
    r_top: f64,
    r_bot: f64,
}

#[derive(Clone, Debug)]
struct TreeNode {
    pos: [f64; 3],
    radius: f64,
    load: usize,
}

fn route_support_network(
    touchpoints: &[SupportPoint],
    bvh: &TriMesh,
    model_center_xy: [f64; 2],
    printer: &Printer,
    cfg: &SupportConfig,
) -> (Vec<StrutSegment>, Vec<[f64; 3]>, f64) {
    let z_gap = cfg.top_z_gap.as_mm_f64();
    let tip_r = cfg.tip_diameter.to_radius().as_mm_f64();
    let branch_r = cfg.min_branch_diameter.to_radius().as_mm_f64();
    let max_trunk_r = cfg.max_trunk_diameter.to_radius().as_mm_f64();
    let max_tan = cfg.max_branch_angle.as_rad_f64().tan();
    let taper_tan = cfg.taper_angle.as_rad_f64().tan();
    let xy_clr = cfg.xy_clearance.as_mm_f64();

    let mut segments: Vec<StrutSegment> = Vec::new();
    let mut active: Vec<TreeNode> = Vec::with_capacity(touchpoints.len());
    let mut trunk_bases: Vec<[f64; 3]> = Vec::new();
    let mut max_angle_deg = 0.0_f64;

    for tp in touchpoints {
        let z_tip = (tp.position_mm[2] - z_gap).max(0.2);
        let tip_len = (1.8_f64).min(z_tip * 0.5);
        let neck_z = (z_tip - tip_len).max(0.0);
        let top = [tp.position_mm[0], tp.position_mm[1], z_tip];
        let mut neck = [tp.position_mm[0], tp.position_mm[1], neck_z];

        if cfg.build_plate_only && neck_z > 0.5 && downward_ray_hits_model(bvh, neck, xy_clr) {
            let mut esc = [neck[0] - model_center_xy[0], neck[1] - model_center_xy[1]];
            let elen = (esc[0] * esc[0] + esc[1] * esc[1]).sqrt();
            if elen > 1e-4 {
                esc[0] /= elen;
                esc[1] /= elen;
            } else {
                esc = [1.0, 0.0];
            }

            let mut cur = top;
            let mut cur_r = tip_r;
            let dz_step = 4.0;
            let dr_step = dz_step * max_tan * 0.85;
            for step in 0..14 {
                let next_z = (cur[2] - dz_step).max(0.0);
                let actual_dz = cur[2] - next_z;
                let step_xy = dr_step * (actual_dz / dz_step);
                let next = [cur[0] + esc[0] * step_xy, cur[1] + esc[1] * step_xy, next_z];
                let next_r = (branch_r + (step as f64) * 0.12).min(max_trunk_r);
                max_angle_deg = max_angle_deg.max(segment_angle_deg(cur, next));
                segments.push(StrutSegment {
                    top: cur,
                    bot: next,
                    r_top: cur_r,
                    r_bot: next_r,
                });
                cur = next;
                cur_r = next_r;
                if next_z <= 0.1 || !downward_ray_hits_model(bvh, cur, xy_clr) {
                    break;
                }
            }
            neck = cur;
            if neck[2] > 0.1 {
                active.push(TreeNode {
                    pos: neck,
                    radius: cur_r,
                    load: 1,
                });
            } else {
                trunk_bases.push([neck[0], neck[1], cur_r]);
            }
        } else {
            segments.push(StrutSegment {
                top,
                bot: neck,
                r_top: tip_r,
                r_bot: branch_r,
            });
            if neck[2] > 0.1 {
                active.push(TreeNode {
                    pos: neck,
                    radius: branch_r,
                    load: 1,
                });
            } else {
                trunk_bases.push([neck[0], neck[1], branch_r]);
            }
        }
    }
    match cfg.style {
        SupportStyle::MinimalPillars => {
            for node in active {
                let base_r = buckling_radius(node.radius, node.pos[2], taper_tan, max_trunk_r);
                segments.push(StrutSegment {
                    top: node.pos,
                    bot: [node.pos[0], node.pos[1], 0.0],
                    r_top: node.radius,
                    r_bot: base_r,
                });
                trunk_bases.push([node.pos[0], node.pos[1], base_r]);
            }
        }
        SupportStyle::BridgeScaffold => {
            let max_bridge = printer.max_bridge.as_mm_f64();
            let mut used = vec![false; active.len()];
            for i in 0..active.len() {
                if used[i] {
                    continue;
                }
                let mut best_j = None;
                let mut best_d = max_bridge;
                for j in (i + 1)..active.len() {
                    if used[j] {
                        continue;
                    }
                    let dz = (active[i].pos[2] - active[j].pos[2]).abs();
                    let dxy = dist2_xy(active[i].pos, active[j].pos);
                    if dz < 2.0 && dxy > 2.5 && dxy < best_d {
                        best_d = dxy;
                        best_j = Some(j);
                    }
                }
                if let Some(j) = best_j {
                    used[i] = true;
                    used[j] = true;
                    let a = &active[i];
                    let b = &active[j];
                    let zb = a.pos[2].min(b.pos[2]);
                    let pa = [a.pos[0], a.pos[1], zb];
                    let pb = [b.pos[0], b.pos[1], zb];
                    segments.push(StrutSegment {
                        top: pa,
                        bot: pb,
                        r_top: branch_r,
                        r_bot: branch_r,
                    });
                    for p in [pa, pb] {
                        let base_r = buckling_radius(branch_r, zb, taper_tan, max_trunk_r);
                        segments.push(StrutSegment {
                            top: p,
                            bot: [p[0], p[1], 0.0],
                            r_top: branch_r,
                            r_bot: base_r,
                        });
                        trunk_bases.push([p[0], p[1], base_r]);
                    }
                } else {
                    used[i] = true;
                    let n = &active[i];
                    let base_r = buckling_radius(n.radius, n.pos[2], taper_tan, max_trunk_r);
                    segments.push(StrutSegment {
                        top: n.pos,
                        bot: [n.pos[0], n.pos[1], 0.0],
                        r_top: n.radius,
                        r_bot: base_r,
                    });
                    trunk_bases.push([n.pos[0], n.pos[1], base_r]);
                }
            }
        }
        SupportStyle::OrganicTree => {
            loop {
                let mut best_pair: Option<(usize, usize, [f64; 3], f64)> = None;
                for i in 0..active.len() {
                    for j in (i + 1)..active.len() {
                        let a = &active[i];
                        let b = &active[j];
                        let dxy = dist2_xy(a.pos, b.pos);
                        if dxy < 0.5 || dxy > 28.0 {
                            continue;
                        }
                        let mid_x = 0.5 * (a.pos[0] + b.pos[0]);
                        let mid_y = 0.5 * (a.pos[1] + b.pos[1]);
                        let dz_needed = (0.5 * dxy) / max_tan.max(0.15);
                        let z_merge = a.pos[2].min(b.pos[2]) - dz_needed;
                        if z_merge < 2.5 {
                            continue;
                        }
                        let merge_pt = [mid_x, mid_y, z_merge];
                        if segment_hits_model(bvh, a.pos, merge_pt)
                            || segment_hits_model(bvh, b.pos, merge_pt)
                            || (cfg.build_plate_only
                                && downward_ray_hits_model(bvh, merge_pt, xy_clr))
                        {
                            continue;
                        }
                        if best_pair.as_ref().is_none_or(|bp| z_merge > bp.3) {
                            best_pair = Some((i, j, merge_pt, z_merge));
                        }
                    }
                }

                let Some((i, j, merge_pt, _)) = best_pair else {
                    break;
                };
                let b = active.remove(j);
                let a = active.remove(i);
                let merged_load = a.load + b.load;
                let merged_r = (branch_r * (merged_load as f64).powf(0.32)).min(max_trunk_r);

                for child in [&a, &b] {
                    max_angle_deg = max_angle_deg.max(segment_angle_deg(child.pos, merge_pt));
                    segments.push(StrutSegment {
                        top: child.pos,
                        bot: merge_pt,
                        r_top: child.radius,
                        r_bot: merged_r * 0.92,
                    });
                }
                active.push(TreeNode {
                    pos: merge_pt,
                    radius: merged_r,
                    load: merged_load,
                });
            }

            for node in active {
                let base_r = buckling_radius(node.radius, node.pos[2], taper_tan, max_trunk_r);
                segments.push(StrutSegment {
                    top: node.pos,
                    bot: [node.pos[0], node.pos[1], 0.0],
                    r_top: node.radius,
                    r_bot: base_r,
                });
                trunk_bases.push([node.pos[0], node.pos[1], base_r]);
            }
        }
    }

    (segments, trunk_bases, max_angle_deg)
}

fn buckling_radius(top_r: f64, height_mm: f64, taper_tan: f64, max_r: f64) -> f64 {
    let tapered = top_r + height_mm * taper_tan;
    let euler_floor = height_mm / 28.0;
    tapered.max(euler_floor).min(max_r)
}

fn downward_ray_hits_model(bvh: &TriMesh, pos: [f64; 3], xy_clearance: f64) -> bool {
    if pos[2] <= 0.2 {
        return false;
    }
    let offsets = [
        [0.0, 0.0],
        [xy_clearance, 0.0],
        [-xy_clearance, 0.0],
        [0.0, xy_clearance],
        [0.0, -xy_clearance],
    ];
    for [ox, oy] in offsets {
        let ray = Ray::new(
            Vector::new(pos[0] + ox, pos[1] + oy, pos[2] - 0.15),
            Vector::new(0.0, 0.0, -1.0),
        );
        if let Some(toi) = bvh.cast_local_ray(&ray, pos[2] - 0.15, false)
            && toi > 0.05
            && toi < pos[2] - 0.25
        {
            return true;
        }
    }
    false
}

fn segment_hits_model(bvh: &TriMesh, a: [f64; 3], b: [f64; 3]) -> bool {
    let d = sub3(b, a);
    let len = norm3(d);
    if len < 0.2 {
        return false;
    }
    let dir = scale3(d, 1.0 / len);
    let ray = Ray::new(
        Vector::new(
            a[0] + dir[0] * 0.15,
            a[1] + dir[1] * 0.15,
            a[2] + dir[2] * 0.15,
        ),
        Vector::new(dir[0], dir[1], dir[2]),
    );
    bvh.cast_local_ray(&ray, (len - 0.3).max(0.01), false)
        .is_some()
}

fn is_self_supported_bridge(bvh: &TriMesh, p: [f64; 3], max_bridge: f64) -> bool {
    for [dx, dy] in [[1.0, 0.0], [0.0, 1.0]] {
        let r_pos = Ray::new(
            Vector::new(p[0], p[1], p[2] - 0.25),
            Vector::new(dx, dy, 0.0),
        );
        let r_neg = Ray::new(
            Vector::new(p[0], p[1], p[2] - 0.25),
            Vector::new(-dx, -dy, 0.0),
        );
        if let (Some(t1), Some(t2)) = (
            bvh.cast_local_ray(&r_pos, max_bridge, false),
            bvh.cast_local_ray(&r_neg, max_bridge, false),
        ) && t1 + t2 <= max_bridge
        {
            return true;
        }
    }
    false
}

fn tapered_strut(top: [f64; 3], r_top: f64, bot: [f64; 3], r_bot: f64, segs: usize) -> Solid {
    let rt = r_top.max(0.15);
    let rb = r_bot.max(0.15);
    let axis = sub3(top, bot);
    let mut pts = Vec::with_capacity(segs * 2);

    // For all ascending/angled support struts, keep top and bottom cap rings horizontal
    // in XY so no tilted vertex ever pokes below Z=0 (which would lift the whole plate
    // off the bed in slicers) or above z_tip (which would violate top_z_gap).
    if axis[2].abs() >= 0.05 {
        for i in 0..segs {
            let a = std::f64::consts::TAU * (i as f64) / (segs as f64);
            let (ca, sa) = (a.cos(), a.sin());
            pts.push([top[0] + rt * ca, top[1] + rt * sa, top[2]]);
            pts.push([bot[0] + rb * ca, bot[1] + rb * sa, bot[2]]);
        }
    } else {
        let len = norm3(axis);
        let dir = if len < 1e-6 {
            [1.0, 0.0, 0.0]
        } else {
            scale3(axis, 1.0 / len)
        };
        let u = normalize3(cross3([0.0, 0.0, 1.0], dir));
        let v = cross3(dir, u);
        for i in 0..segs {
            let a = std::f64::consts::TAU * (i as f64) / (segs as f64);
            let (ca, sa) = (a.cos(), a.sin());
            let radial = add3(scale3(u, ca), scale3(v, sa));
            pts.push(add3(top, scale3(radial, rt)));
            pts.push(add3(bot, scale3(radial, rb)));
        }
    }
    Solid::hull_points(&pts)
}

/// Computes exact partial mass (kg) and volumetric center-of-mass (mm) of the closed mesh
/// clipped to `z <= z_cut` via exact Z-plane triangle splitting + Z-clamping (Divergence Theorem).
fn partial_mass_and_com(
    verts: &[[f64; 3]],
    tris: &[[u32; 3]],
    z_cut: f64,
    density_g_cm3: f64,
) -> (f64, [f64; 3]) {
    let mut vol_mm3 = 0.0;
    let mut com_num = [0.0; 3];

    let mut accum_tri = |a: [f64; 3], b: [f64; 3], c: [f64; 3]| {
        let v6 = dot3(a, cross3(b, c));
        let tet_vol = v6 / 6.0;
        vol_mm3 += tet_vol;
        com_num[0] += tet_vol * 0.25 * (a[0] + b[0] + c[0]);
        com_num[1] += tet_vol * 0.25 * (a[1] + b[1] + c[1]);
        com_num[2] += tet_vol * 0.25 * (a[2] + b[2] + c[2]);
    };

    let clamp_z = |p: [f64; 3]| [p[0], p[1], p[2].min(z_cut)];
    let lerp_z = |a: [f64; 3], b: [f64; 3]| {
        let dz = b[2] - a[2];
        let t = if dz.abs() < 1e-12 {
            0.5
        } else {
            ((z_cut - a[2]) / dz).clamp(0.0, 1.0)
        };
        [a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1]), z_cut]
    };

    for &[ai, bi, ci] in tris {
        let pts = [verts[ai as usize], verts[bi as usize], verts[ci as usize]];
        let above = [pts[0][2] > z_cut, pts[1][2] > z_cut, pts[2][2] > z_cut];
        let n_above = above.iter().filter(|&&b| b).count();
        match n_above {
            0 => accum_tri(pts[0], pts[1], pts[2]),
            3 => accum_tri(clamp_z(pts[0]), clamp_z(pts[1]), clamp_z(pts[2])),
            1 => {
                // Rotate so index 0 is the lone vertex above z_cut (preserving CCW winding).
                let k = above.iter().position(|&b| b).unwrap();
                let (v0, v1, v2) = (pts[k], pts[(k + 1) % 3], pts[(k + 2) % 3]);
                let i01 = lerp_z(v0, v1);
                let i02 = lerp_z(v0, v2);
                // Lower quad (i01, v1, v2, i02) + upper clamped cap (clamp(v0), i01, i02)
                accum_tri(i01, v1, v2);
                accum_tri(i01, v2, i02);
                accum_tri(clamp_z(v0), i01, i02);
            }
            2 => {
                // Rotate so index 0 is the lone vertex below z_cut (preserving CCW winding).
                let k = above.iter().position(|&b| !b).unwrap();
                let (v0, v1, v2) = (pts[k], pts[(k + 1) % 3], pts[(k + 2) % 3]);
                let i01 = lerp_z(v0, v1);
                let i02 = lerp_z(v0, v2);
                // Lower triangle (v0, i01, i02) + upper clamped quad (i01, clamp(v1), clamp(v2), i02)
                accum_tri(v0, i01, i02);
                accum_tri(i01, clamp_z(v1), clamp_z(v2));
                accum_tri(i01, clamp_z(v2), i02);
            }
            _ => unreachable!(),
        }
    }

    let vol = vol_mm3.abs();
    if vol < 1e-6 {
        return (0.0, [0.0, 0.0, 0.0]);
    }
    let sign = if vol_mm3 >= 0.0 { 1.0 } else { -1.0 };
    let com = [
        (com_num[0] * sign) / vol,
        (com_num[1] * sign) / vol,
        (com_num[2] * sign) / vol,
    ];
    let mass_kg = (vol * density_g_cm3) * 1e-6;
    (mass_kg, com)
}

fn too_close_xy(pts: &[SupportPoint], p: [f64; 3], min_d: f64) -> bool {
    let d2 = min_d * min_d;
    pts.iter().any(|tp| {
        let dx = tp.position_mm[0] - p[0];
        let dy = tp.position_mm[1] - p[1];
        dx * dx + dy * dy < d2
    })
}
fn too_close_3d(pts: &[SupportPoint], p: [f64; 3], min_d: f64) -> bool {
    let d2 = min_d * min_d;
    pts.iter().any(|tp| {
        let dx = tp.position_mm[0] - p[0];
        let dy = tp.position_mm[1] - p[1];
        let dz = tp.position_mm[2] - p[2];
        dx * dx + dy * dy + dz * dz < d2
    })
}
fn dist2_xy(a: [f64; 3], b: [f64; 3]) -> f64 {
    let dx = a[0] - b[0];
    let dy = a[1] - b[1];
    (dx * dx + dy * dy).sqrt()
}
fn segment_angle_deg(a: [f64; 3], b: [f64; 3]) -> f64 {
    let dxy = dist2_xy(a, b);
    let dz = (a[2] - b[2]).abs().max(1e-6);
    dxy.atan2(dz).to_degrees()
}
fn add3(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2]]
}
fn sub3(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [a[0] - b[0], a[1] - b[1], a[2] - b[2]]
}
fn scale3(a: [f64; 3], s: f64) -> [f64; 3] {
    [a[0] * s, a[1] * s, a[2] * s]
}
fn dot3(a: [f64; 3], b: [f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}
fn cross3(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    ]
}
fn norm3(a: [f64; 3]) -> f64 {
    dot3(a, a).sqrt()
}
fn normalize3(a: [f64; 3]) -> [f64; 3] {
    let n = norm3(a);
    if n < 1e-12 {
        [0.0, 0.0, 1.0]
    } else {
        scale3(a, 1.0 / n)
    }
}
fn convex_hull_2d(pts: &[[f64; 2]]) -> Vec<[f64; 2]> {
    let mut uniq: BTreeMap<(i64, i64), [f64; 2]> = BTreeMap::new();
    for &p in pts {
        uniq.entry(((p[0] * 100.0).round() as i64, (p[1] * 100.0).round() as i64))
            .or_insert(p);
    }
    let mut sorted: Vec<[f64; 2]> = uniq.into_values().collect();
    if sorted.len() <= 2 {
        return sorted;
    }
    sorted.sort_by(|a, b| a[0].total_cmp(&b[0]).then_with(|| a[1].total_cmp(&b[1])));
    let cross = |o: [f64; 2], a: [f64; 2], b: [f64; 2]| {
        (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    };
    let mut lower = Vec::new();
    for &p in &sorted {
        while lower.len() >= 2 && cross(lower[lower.len() - 2], lower[lower.len() - 1], p) <= 0.0 {
            lower.pop();
        }
        lower.push(p);
    }
    let mut upper = Vec::new();
    for &p in sorted.iter().rev() {
        while upper.len() >= 2 && cross(upper[upper.len() - 2], upper[upper.len() - 1], p) <= 0.0 {
            upper.pop();
        }
        upper.push(p);
    }
    lower.pop();
    upper.pop();
    lower.extend(upper);
    lower
}
fn poly_centroid_2d(poly: &[[f64; 2]]) -> [f64; 2] {
    if poly.is_empty() {
        return [0.0, 0.0];
    }
    let mut sx = 0.0;
    let mut sy = 0.0;
    for &[x, y] in poly {
        sx += x;
        sy += y;
    }
    [sx / poly.len() as f64, sy / poly.len() as f64]
}
fn signed_distance_inside_convex_hull(p: [f64; 2], hull: &[[f64; 2]]) -> f64 {
    if hull.len() < 3 {
        return f64::NEG_INFINITY;
    }
    let mut min_d = f64::INFINITY;
    for i in 0..hull.len() {
        let a = hull[i];
        let b = hull[(i + 1) % hull.len()];
        let ex = b[0] - a[0];
        let ey = b[1] - a[1];
        let len = (ex * ex + ey * ey).sqrt().max(1e-9);
        let d = ((p[0] - a[0]) * (-ey) + (p[1] - a[1]) * ex) / len;
        min_d = min_d.min(d);
    }
    min_d
}

#[cfg(test)]
mod tests {
    use super::*;
    use fabio_core::{Align, Bed, BuildOutput, cuboid, fdm};

    #[test]
    fn support_result_emits_interface_modifier_and_optional_cooling() {
        let printer = fdm::default_04mm();
        let out_with = BuildOutput::eval(vec![], || {
            let post = cuboid(8.mm(), 8.mm(), 20.mm()).align(Align::Bottom, Bed::z0());
            let roof = cuboid(30.mm(), 10.mm(), 4.mm())
                .align(Align::Bottom, 20.mm())
                .translate(11.mm(), 0.mm(), 0.mm());
            let part = post.union(roof).named("cantilever");
            let res = generate_supports(part, &printer, &SupportConfig::pla_04mm());
            assert!(res.supports.is_some());
            assert!(
                res.stats.interface_cap_count > 0,
                "PLA preset should generate flat breakaway interface caps on flat overhang"
            );
            assert!(
                res.interface_modifier.is_some(),
                "expected interface slowdown modifier volume around support tips"
            );
            let ultra = generate_supports(part, &printer, &SupportConfig::ultra_minimal());
            assert_eq!(
                ultra.stats.interface_cap_count, 0,
                "ultra_minimal preset should disable flat interface caps"
            );
            let bridged = generate_supports(
                part,
                &printer,
                &SupportConfig {
                    interface_cap_bridge_span: 14.mm(),
                    ..SupportConfig::pla_04mm()
                },
            );
            assert!(
                bridged.stats.interface_rail_count > 0,
                "opt-in interface_cap_bridge_span should link co-planar flat caps with rails"
            );
            let plate = Plate::new().place(part, Placement::Exact(RigidTransform::IDENTITY));
            let plate = res.apply_to_plate(plate, RigidTransform::IDENTITY, true);
            BuildOutput::from_plate(plate)
        });
        assert_eq!(out_with.plate.items.len(), 2);
        assert_eq!(out_with.plate.items[1].settings.enable_support, Some(false));
        assert_eq!(out_with.plate.modifiers.len(), 1);
        assert_eq!(
            out_with.plate.modifiers[0].settings.bridge_speed_mms,
            Some(20)
        );
        assert!(out_with.plate.cooling.is_some());

        let out_without = BuildOutput::eval(vec![], || {
            let post = cuboid(8.mm(), 8.mm(), 20.mm()).align(Align::Bottom, Bed::z0());
            let roof = cuboid(30.mm(), 10.mm(), 4.mm())
                .align(Align::Bottom, 20.mm())
                .translate(11.mm(), 0.mm(), 0.mm());
            let part = post.union(roof).named("cantilever");
            let res = generate_supports(part, &printer, &SupportConfig::petg_04mm());
            let plate = Plate::new().place(part, Placement::Exact(RigidTransform::IDENTITY));
            let plate = res.apply_to_plate(plate, RigidTransform::IDENTITY, false);
            BuildOutput::from_plate(plate)
        });
        assert_eq!(out_without.plate.modifiers.len(), 1);
        assert!(
            out_without.plate.cooling.is_none(),
            "include_cooling=false must not attach project_settings cooling"
        );
    }
}
