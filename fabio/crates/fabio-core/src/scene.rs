//! Dual coordinate spaces: [`Assembly`] (in-use mating coordinates) and [`Plate`]
//! (build-bed printing coordinates) over shared immutable geometry handles.

use crate::check_spec::CheckRequest;
use crate::filament::{ColorChange, Filament};
use crate::geometry::{
    Aabb3, Context, EvalWarning, KeepOut, NodeId, Solid, with_active_ctx, with_context,
};
use crate::inserts::{EmbeddedInsert, PauseLayer};
use crate::printer::Printer;
use crate::provenance::{ProvenanceTable, Suppression};
use crate::rand::ChoiceTape;
use crate::units::{Angle, Length};
use manifold_rust::linalg::Vec3;
use manifold_rust::manifold::Manifold;
use serde::{Deserialize, Serialize};
use std::sync::Arc;

/// Rigid placement transform (Euler degrees + translation in mm).
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct RigidTransform {
    pub translate: [f64; 3],
    pub rotate_deg: [f64; 3],
}

impl Default for RigidTransform {
    fn default() -> Self {
        Self::IDENTITY
    }
}

impl RigidTransform {
    pub const IDENTITY: Self = Self {
        translate: [0.0; 3],
        rotate_deg: [0.0; 3],
    };

    pub fn translation(x: Length, y: Length, z: Length) -> Self {
        Self {
            translate: [x.as_mm_f64(), y.as_mm_f64(), z.as_mm_f64()],
            rotate_deg: [0.0; 3],
        }
    }

    pub fn rotation(rx: Angle, ry: Angle, rz: Angle) -> Self {
        Self {
            translate: [0.0; 3],
            rotate_deg: [rx.as_deg_f64(), ry.as_deg_f64(), rz.as_deg_f64()],
        }
    }

    /// Creates a rigid transform applying Euler `rotate` followed by `translate`.
    pub fn from_parts(translate: [Length; 3], rotate: [Angle; 3]) -> Self {
        Self {
            translate: [
                translate[0].as_mm_f64(),
                translate[1].as_mm_f64(),
                translate[2].as_mm_f64(),
            ],
            rotate_deg: [
                rotate[0].as_deg_f64(),
                rotate[1].as_deg_f64(),
                rotate[2].as_deg_f64(),
            ],
        }
    }

    pub fn apply(&self, m: &Manifold) -> Manifold {
        let mut out = m.clone();
        if self.rotate_deg[0] != 0.0 || self.rotate_deg[1] != 0.0 || self.rotate_deg[2] != 0.0 {
            out = out.rotate(self.rotate_deg[0], self.rotate_deg[1], self.rotate_deg[2]);
        }
        if self.translate[0] != 0.0 || self.translate[1] != 0.0 || self.translate[2] != 0.0 {
            out = out.translate(Vec3::new(
                self.translate[0],
                self.translate[1],
                self.translate[2],
            ));
        }
        out
    }

    /// Rotates a direction vector by `rotate_deg` (intrinsic XYZ = `Rz * Ry * Rx`,
    /// matching Manifold's `rotate(rx, ry, rz)`).
    pub fn transform_vector(&self, v: [f64; 3]) -> [f64; 3] {
        let (sx, cx) = self.rotate_deg[0].to_radians().sin_cos();
        let (sy, cy) = self.rotate_deg[1].to_radians().sin_cos();
        let (sz, cz) = self.rotate_deg[2].to_radians().sin_cos();
        // Rx
        let x1 = v[0];
        let y1 = v[1] * cx - v[2] * sx;
        let z1 = v[1] * sx + v[2] * cx;
        // Ry
        let x2 = x1 * cy + z1 * sy;
        let y2 = y1;
        let z2 = -x1 * sy + z1 * cy;
        // Rz
        [x2 * cz - y2 * sz, x2 * sz + y2 * cz, z2]
    }

    /// Transforms a 3D point in millimeters (`rotate` then `translate`).
    pub fn transform_point(&self, p: [f64; 3]) -> [f64; 3] {
        let r = self.transform_vector(p);
        [
            r[0] + self.translate[0],
            r[1] + self.translate[1],
            r[2] + self.translate[2],
        ]
    }
}

/// Multi-objective automatic FDM print orientation policy.
///
/// Evaluates the 6 axis-aligned orientations plus the mesh's largest planar face
/// clusters and selects the rotation minimizing unsupported overhangs (`> max_overhang`),
/// maximizing bed adhesion, keeping Z-height compact, and optionally aligning
/// `load_axis` closer to the strong XY plane rather than weak Z interlayer bonds.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct AutoOrient {
    pub max_overhang: Angle,
    pub load_axis: Option<[f64; 3]>,
}

impl Default for AutoOrient {
    fn default() -> Self {
        Self {
            max_overhang: crate::printer::Printer::current().max_overhang,
            load_axis: None,
        }
    }
}

impl AutoOrient {
    /// Creates an auto-orientation policy favoring orientations where `load_axis`
    /// (in the part's local frame) lies in the strong XY plane rather than along Z.
    pub fn for_load(load_axis: [f64; 3]) -> Self {
        Self {
            max_overhang: crate::printer::Printer::current().max_overhang,
            load_axis: Some(load_axis),
        }
    }

    /// Sets the overhang angle threshold from vertical used during orientation scoring.
    pub fn with_max_overhang(mut self, max_overhang: Angle) -> Self {
        self.max_overhang = max_overhang;
        self
    }

    /// Evaluates candidate orientations on `raw` and returns the optimal [`RigidTransform`]
    /// resting flush on `Z = 0`.
    pub fn choose_transform(&self, raw: &Manifold) -> RigidTransform {
        let mut candidates: Vec<[f64; 3]> = vec![
            [0.0, 0.0, 0.0],
            [180.0, 0.0, 0.0],
            [90.0, 0.0, 0.0],
            [-90.0, 0.0, 0.0],
            [0.0, 90.0, 0.0],
            [0.0, -90.0, 0.0],
        ];

        // Gather largest non-axis planar face clusters so angled/chamfered parts can rest
        // flat on their natural mounting faces.
        let gl = raw.get_mesh_gl64(0);
        let np = gl.num_prop as usize;
        if np >= 3 && gl.tri_verts.len() >= 3 {
            let mut face_bins: std::collections::HashMap<[i32; 3], (f64, [f64; 3])> =
                std::collections::HashMap::new();
            let v_at = |idx: usize| -> [f64; 3] {
                let b = idx * np;
                [
                    gl.vert_properties[b],
                    gl.vert_properties[b + 1],
                    gl.vert_properties[b + 2],
                ]
            };
            for tri in gl.tri_verts.as_chunks::<3>().0 {
                let a = v_at(tri[0] as usize);
                let b = v_at(tri[1] as usize);
                let c = v_at(tri[2] as usize);
                let e1 = [b[0] - a[0], b[1] - a[1], b[2] - a[2]];
                let e2 = [c[0] - a[0], c[1] - a[1], c[2] - a[2]];
                let cx = e1[1] * e2[2] - e1[2] * e2[1];
                let cy = e1[2] * e2[0] - e1[0] * e2[2];
                let cz = e1[0] * e2[1] - e1[1] * e2[0];
                let len = (cx * cx + cy * cy + cz * cz).sqrt();
                if len <= 1e-9 {
                    continue;
                }
                let area = 0.5 * len;
                let n = [cx / len, cy / len, cz / len];
                let key = [
                    (n[0] * 20.0).round() as i32,
                    (n[1] * 20.0).round() as i32,
                    (n[2] * 20.0).round() as i32,
                ];
                let entry = face_bins.entry(key).or_insert((0.0, n));
                entry.0 += area;
            }
            let mut ranked: Vec<(f64, [f64; 3])> = face_bins.into_values().collect();
            ranked.sort_by(|a, b| b.0.total_cmp(&a.0));
            for &(_, n) in ranked.iter().take(6) {
                // Skip normals already aligned with a principal axis.
                if n[0].abs() > 0.98 || n[1].abs() > 0.98 || n[2].abs() > 0.98 {
                    continue;
                }
                // Rotate n to (0, 0, -1): first rotate around X to bring n into XZ, then around Y.
                let rx = (-n[1]).atan2(-n[2]).to_degrees();
                let nz1 = n[1] * rx.to_radians().sin() + n[2] * rx.to_radians().cos();
                let ry = n[0].atan2(-nz1).to_degrees();
                candidates.push([rx, ry, 0.0]);
            }
        }

        let overhang_sin_thresh = (90.0 - self.max_overhang.as_deg_f64().clamp(15.0, 80.0))
            .to_radians()
            .sin();
        let unit_load = self.load_axis.and_then(|v| {
            let l = (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]).sqrt();
            if l > 1e-9 {
                Some([v[0] / l, v[1] / l, v[2] / l])
            } else {
                None
            }
        });

        let mut best_score = f64::INFINITY;
        let mut best_xf = RigidTransform::IDENTITY;

        for rot in candidates {
            let rotated = if rot == [0.0, 0.0, 0.0] {
                raw.clone()
            } else {
                raw.rotate(rot[0], rot[1], rot[2])
            };
            let bb = Aabb3::from_manifold(&rotated);
            let z_min = bb.min[2];
            let height_z = (bb.max[2] - bb.min[2]).max(0.0);

            let mgl = rotated.get_mesh_gl64(0);
            let mnp = mgl.num_prop as usize;
            let mut overhang_area = 0.0;
            let mut bed_area = 0.0;

            if mnp >= 3 {
                let v_at = |idx: usize| -> [f64; 3] {
                    let b = idx * mnp;
                    [
                        mgl.vert_properties[b],
                        mgl.vert_properties[b + 1],
                        mgl.vert_properties[b + 2],
                    ]
                };
                for tri in mgl.tri_verts.as_chunks::<3>().0 {
                    let a = v_at(tri[0] as usize);
                    let b = v_at(tri[1] as usize);
                    let c = v_at(tri[2] as usize);
                    let e1 = [b[0] - a[0], b[1] - a[1], b[2] - a[2]];
                    let e2 = [c[0] - a[0], c[1] - a[1], c[2] - a[2]];
                    let cx = e1[1] * e2[2] - e1[2] * e2[1];
                    let cy = e1[2] * e2[0] - e1[0] * e2[2];
                    let cz = e1[0] * e2[1] - e1[1] * e2[0];
                    let len = (cx * cx + cy * cy + cz * cz).sqrt();
                    if len <= 1e-9 {
                        continue;
                    }
                    let nz = cz / len;
                    let area = 0.5 * len;
                    let tri_max_z = a[2].max(b[2]).max(c[2]);
                    if nz < -0.95 && tri_max_z <= z_min + 0.35 {
                        bed_area += area;
                    } else if nz < -overhang_sin_thresh && tri_max_z > z_min + 0.35 {
                        overhang_area += area;
                    }
                }
            }

            let load_penalty = if let Some(lv) = unit_load {
                let rx = rot[0].to_radians();
                let ry = rot[1].to_radians();
                let rz = rot[2].to_radians();
                // Apply XYZ Euler rotation matching manifold-rust's `rotate(rx, ry, rz)`.
                let y1 = lv[1] * rx.cos() - lv[2] * rx.sin();
                let z1 = lv[1] * rx.sin() + lv[2] * rx.cos();
                let x1 = lv[0];
                let x2 = x1 * ry.cos() + z1 * ry.sin();
                let z2 = -x1 * ry.sin() + z1 * ry.cos();
                let _y2 = y1 * rz.cos() + x2 * rz.sin();
                z2.abs() * 250.0
            } else {
                0.0
            };

            let score =
                overhang_area * 12.0 - bed_area.sqrt() * 2.5 + height_z * 0.15 + load_penalty;
            if score < best_score {
                best_score = score;
                best_xf = RigidTransform {
                    translate: [0.0, 0.0, -z_min],
                    rotate_deg: rot,
                };
            }
        }

        best_xf
    }
}

/// Build-bed placement strategy for [`Plate::place`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Placement {
    /// Keep X/Y as authored and shift Z so the lowest point rests on Z = 0.
    OnBed,
    /// Place at exact translation, without auto-dropping to Z = 0.
    Exact(RigidTransform),
    /// Flip upside down (`rotate_x(180°)`) and rest on Z = 0.
    FlipZ,
    /// Place to the right (`+X`) of the previous part with `gap` clearance, resting on Z = 0.
    RightOf { gap: Length },
    /// Automatically choose the best FDM print orientation (minimizing overhangs,
    /// maximizing bed contact, and optionally aligning load vectors in XY).
    AutoOrient(AutoOrient),
}

/// Shorthand for [`Placement::OnBed`].
#[allow(non_upper_case_globals)]
pub const OnBed: Placement = Placement::OnBed;

/// Per-part or per-region slicer override settings exported in
/// `Metadata/model_settings.config` (Bambu Studio / OrcaSlicer / PrusaSlicer).
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct ModifierSettings {
    /// Sparse infill density percentage (`0..=100`), e.g. `Some(100)` for solid bosses.
    #[serde(default)]
    pub sparse_infill_density_pct: Option<u8>,
    /// Wall loop count override, e.g. `Some(5)` around screw holes or `Some(1)` for native supports.
    #[serde(default)]
    pub wall_loops: Option<u8>,
    /// Optional infill pattern name (e.g. `"gyroid"`, `"grid"`, `"rectilinear"`).
    #[serde(default)]
    pub infill_pattern: Option<String>,
    /// Optional support toggle (`Some(false)` acts as a slicer support blocker or disables
    /// auto-supports on a native support mesh).
    #[serde(default)]
    pub enable_support: Option<bool>,
    /// Outer wall speed override in mm/s (`outer_wall_speed`).
    #[serde(default)]
    pub outer_wall_speed_mms: Option<u16>,
    /// Inner wall speed override in mm/s (`inner_wall_speed`).
    #[serde(default)]
    pub inner_wall_speed_mms: Option<u16>,
    /// Bridge print speed override in mm/s (`bridge_speed`).
    #[serde(default)]
    pub bridge_speed_mms: Option<u16>,
    /// Overhang speed for 10%–25% overhang (`overhang_1_4_speed`, mm/s).
    #[serde(default)]
    pub overhang_1_4_speed_mms: Option<u16>,
    /// Overhang speed for 25%–50% overhang (`overhang_2_4_speed`, mm/s).
    #[serde(default)]
    pub overhang_2_4_speed_mms: Option<u16>,
    /// Overhang speed for 50%–75% overhang (`overhang_3_4_speed`, mm/s).
    #[serde(default)]
    pub overhang_3_4_speed_mms: Option<u16>,
    /// Overhang speed for 75%–100% overhang (`overhang_4_4_speed`, mm/s).
    #[serde(default)]
    pub overhang_4_4_speed_mms: Option<u16>,
    /// Slow down when printing curled perimeters (`slow_down_for_curled_perimeters`).
    #[serde(default)]
    pub slow_down_for_curled_perimeters: Option<bool>,
}

impl ModifierSettings {
    /// Returns `true` if no slicer overrides are set.
    pub fn is_empty(&self) -> bool {
        self.sparse_infill_density_pct.is_none()
            && self.wall_loops.is_none()
            && self.infill_pattern.is_none()
            && self.enable_support.is_none()
            && self.outer_wall_speed_mms.is_none()
            && self.inner_wall_speed_mms.is_none()
            && self.bridge_speed_mms.is_none()
            && self.overhang_1_4_speed_mms.is_none()
            && self.overhang_2_4_speed_mms.is_none()
            && self.overhang_3_4_speed_mms.is_none()
            && self.overhang_4_4_speed_mms.is_none()
            && self.slow_down_for_curled_perimeters.is_none()
    }

    /// Convenience preset for local 100%-infill, 5-wall structural reinforcement.
    pub fn solid_reinforcement() -> Self {
        Self {
            sparse_infill_density_pct: Some(100),
            wall_loops: Some(5),
            ..Self::default()
        }
    }

    /// Convenience preset for a slicer support-blocker volume.
    pub fn support_blocker() -> Self {
        Self {
            enable_support: Some(false),
            ..Self::default()
        }
    }

    /// Per-part settings for a native Fabio support mesh: disables slicer auto-supports
    /// on the support body itself, uses 2 walls + 10% infill so angled tree branches stay
    /// self-supporting without collapsing, and caps wall speed so slender tips don't wobble.
    pub fn native_support_body() -> Self {
        Self {
            sparse_infill_density_pct: Some(10),
            wall_loops: Some(2),
            enable_support: Some(false),
            outer_wall_speed_mms: Some(45),
            inner_wall_speed_mms: Some(60),
            ..Self::default()
        }
    }

    /// Modifier-volume preset wrapped around support-tip / overhang contact zones
    /// to slow down walls, bridges, and overhangs right where the part bridges onto
    /// native support tips.
    pub fn support_interface_slowdown() -> Self {
        Self {
            outer_wall_speed_mms: Some(25),
            inner_wall_speed_mms: Some(35),
            bridge_speed_mms: Some(20),
            overhang_1_4_speed_mms: Some(40),
            overhang_2_4_speed_mms: Some(25),
            overhang_3_4_speed_mms: Some(15),
            overhang_4_4_speed_mms: Some(10),
            slow_down_for_curled_perimeters: Some(true),
            ..Self::default()
        }
    }
}

/// Optional filament cooling, fan, and minimum-layer-time ("drying") overrides
/// exported as `Metadata/project_settings.config` (Bambu Studio / OrcaSlicer JSON).
///
/// Slicers treat `project_settings.config` as a project-level preset override when
/// opening a `.3mf` as a project. Leave [`Plate::cooling`] as `None` to keep the
/// user's loaded slicer filament profile untouched.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct CoolingProfile {
    /// Enable automatic layer slowdown when a layer finishes faster than `slow_down_layer_time_s`.
    #[serde(default)]
    pub slow_down_for_layer_cooling: Option<bool>,
    /// Minimum layer cooling / solidification time in seconds (`slow_down_layer_time`).
    #[serde(default)]
    pub slow_down_layer_time_s: Option<u16>,
    /// Minimum print speed floor in mm/s when slowing down for cooling (`slow_down_min_speed`).
    #[serde(default)]
    pub slow_down_min_speed_mms: Option<u16>,
    /// Minimum part cooling fan speed in percent (`0..=100`, `fan_min_speed`).
    #[serde(default)]
    pub fan_min_speed_pct: Option<u8>,
    /// Maximum part cooling fan speed in percent (`0..=100`, `fan_max_speed`).
    #[serde(default)]
    pub fan_max_speed_pct: Option<u8>,
    /// Part cooling fan speed boost on overhangs/bridges in percent (`0..=100`, `overhang_fan_speed`).
    #[serde(default)]
    pub overhang_fan_speed_pct: Option<u8>,
    /// Overhang percentage threshold to trigger overhang fan boost (`0..=100`, `overhang_fan_threshold`).
    #[serde(default)]
    pub overhang_fan_threshold_pct: Option<u8>,
    /// Auxiliary part cooling fan speed in percent (`0..=100`, `additional_cooling_fan_speed`).
    #[serde(default)]
    pub additional_cooling_fan_speed_pct: Option<u8>,
    /// Keep part cooling fan off for the first N layers (`close_fan_the_first_x_layers`).
    #[serde(default)]
    pub close_fan_the_first_x_layers: Option<u8>,
    /// Layer index at which the cooling fan reaches full speed (`full_fan_speed_layer`).
    #[serde(default)]
    pub full_fan_speed_layer: Option<u8>,
}

impl CoolingProfile {
    /// Returns `true` if no cooling overrides are configured.
    pub fn is_empty(&self) -> bool {
        self.slow_down_for_layer_cooling.is_none()
            && self.slow_down_layer_time_s.is_none()
            && self.slow_down_min_speed_mms.is_none()
            && self.fan_min_speed_pct.is_none()
            && self.fan_max_speed_pct.is_none()
            && self.overhang_fan_speed_pct.is_none()
            && self.overhang_fan_threshold_pct.is_none()
            && self.additional_cooling_fan_speed_pct.is_none()
            && self.close_fan_the_first_x_layers.is_none()
            && self.full_fan_speed_layer.is_none()
    }

    /// Standard PLA cooling profile (100% fan, 8s minimum layer time).
    pub fn pla() -> Self {
        Self {
            slow_down_for_layer_cooling: Some(true),
            slow_down_layer_time_s: Some(8),
            slow_down_min_speed_mms: Some(20),
            fan_min_speed_pct: Some(100),
            fan_max_speed_pct: Some(100),
            overhang_fan_speed_pct: Some(100),
            overhang_fan_threshold_pct: Some(25),
            additional_cooling_fan_speed_pct: None,
            close_fan_the_first_x_layers: Some(1),
            full_fan_speed_layer: Some(3),
        }
    }

    /// Aggressive PLA cooling for native supports & steep overhangs (12s min layer time,
    /// 15 mm/s slowdown floor, 100% overhang fan at 10% threshold, 70% aux fan).
    pub fn pla_overhang_heavy() -> Self {
        Self {
            slow_down_for_layer_cooling: Some(true),
            slow_down_layer_time_s: Some(12),
            slow_down_min_speed_mms: Some(15),
            fan_min_speed_pct: Some(100),
            fan_max_speed_pct: Some(100),
            overhang_fan_speed_pct: Some(100),
            overhang_fan_threshold_pct: Some(10),
            additional_cooling_fan_speed_pct: Some(70),
            close_fan_the_first_x_layers: Some(1),
            full_fan_speed_layer: Some(2),
        }
    }

    /// PETG cooling profile (moderate baseline fan to preserve layer adhesion, boosted
    /// to 80% on overhangs, 10s minimum layer time).
    pub fn petg() -> Self {
        Self {
            slow_down_for_layer_cooling: Some(true),
            slow_down_layer_time_s: Some(10),
            slow_down_min_speed_mms: Some(15),
            fan_min_speed_pct: Some(30),
            fan_max_speed_pct: Some(60),
            overhang_fan_speed_pct: Some(80),
            overhang_fan_threshold_pct: Some(25),
            additional_cooling_fan_speed_pct: Some(0),
            close_fan_the_first_x_layers: Some(3),
            full_fan_speed_layer: Some(5),
        }
    }

    /// Enclosed ABS/ASA cooling profile (low baseline fan to prevent warping, 50% overhang
    /// burst, aux fan off, 12s minimum layer time).
    pub fn abs_enclosed() -> Self {
        Self {
            slow_down_for_layer_cooling: Some(true),
            slow_down_layer_time_s: Some(12),
            slow_down_min_speed_mms: Some(15),
            fan_min_speed_pct: Some(10),
            fan_max_speed_pct: Some(30),
            overhang_fan_speed_pct: Some(50),
            overhang_fan_threshold_pct: Some(50),
            additional_cooling_fan_speed_pct: Some(0),
            close_fan_the_first_x_layers: Some(3),
            full_fan_speed_layer: Some(5),
        }
    }
}

/// Configuration for Spiral Vase Mode ("Spiralize Outer Contour").
///
/// When attached to a [`Plate`] via [`Plate::with_vase_mode`], Fabio:
/// 1. Validates single-part, modifier-free vase-mode plate constraints automatically.
/// 2. Exports spiral-vase keys to both `Metadata/project_settings.config` (OrcaSlicer /
///    Bambu Studio) and `Metadata/Slic3r_PE.config` (PrusaSlicer / SuperSlicer).
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct VaseModeConfig {
    /// Number of solid bottom layers before the continuous spiral perimeter begins (`>= 1`).
    pub bottom_solid_layers: u8,
    /// Extrusion width of the single outer spiral wall (typically `1.25–1.8×` nozzle diameter
    /// for watertightness and overhang tolerance, e.g. `0.65 mm` on a `0.4 mm` nozzle).
    pub outer_wall_line_width: Length,
    /// Layer height for the spiral helix (e.g. `0.20 mm`).
    pub layer_height: Length,
    /// Enable smooth spiral Z-transition in OrcaSlicer / Bambu Studio (`spiral_mode_smooth`).
    pub smooth_spiral: bool,
}

impl VaseModeConfig {
    /// Standard `0.4 mm`-nozzle vase-mode profile (`0.65 mm` single wall, `0.20 mm` layers, 5 bottom layers).
    pub fn standard_04mm() -> Self {
        Self {
            bottom_solid_layers: 5,
            outer_wall_line_width: Length::from_mm_f64(0.65),
            layer_height: Length::from_mm_f64(0.20),
            smooth_spiral: true,
        }
    }

    /// Fine-detail `0.4 mm`-nozzle vase-mode profile (`0.50 mm` wall, `0.12 mm` layers, 6 bottom layers).
    pub fn fine_04mm() -> Self {
        Self {
            bottom_solid_layers: 6,
            outer_wall_line_width: Length::from_mm_f64(0.50),
            layer_height: Length::from_mm_f64(0.12),
            smooth_spiral: true,
        }
    }

    /// Heavy-duty `0.6 mm`-nozzle vase-mode profile (`0.90 mm` wall, `0.28 mm` layers, 4 bottom layers).
    pub fn heavy_06mm() -> Self {
        Self {
            bottom_solid_layers: 4,
            outer_wall_line_width: Length::from_mm_f64(0.90),
            layer_height: Length::from_mm_f64(0.28),
            smooth_spiral: true,
        }
    }

    /// Maximum horizontal step-over per layer (`0.65 * outer_wall_line_width`) that still bonds
    /// reliably in a single unsupported spiral perimeter.
    pub fn max_layer_stepover_mm(&self) -> f64 {
        0.65 * self.outer_wall_line_width.as_mm_f64()
    }

    /// Maximum recommended single-wall overhang angle from vertical (degrees), capped at `55°`.
    pub fn max_overhang_deg(&self) -> f64 {
        let lh = self.layer_height.as_mm_f64().max(0.05);
        self.max_layer_stepover_mm()
            .atan2(lh)
            .to_degrees()
            .clamp(25.0, 55.0)
    }

    /// Height of the solid bottom base (`bottom_solid_layers * layer_height`).
    pub fn bottom_solid_height_mm(&self) -> f64 {
        (self.bottom_solid_layers as f64) * self.layer_height.as_mm_f64()
    }
}

impl Default for VaseModeConfig {
    fn default() -> Self {
        Self::standard_04mm()
    }
}

/// Placed slicer modifier volume inside a [`Plate`].
#[derive(Clone)]
pub struct PlacedModifier {
    pub name: String,
    pub node_id: NodeId,
    pub manifold: Arc<Manifold>,
    pub transform: RigidTransform,
    pub settings: ModifierSettings,
}

impl std::fmt::Debug for PlacedModifier {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PlacedModifier")
            .field("name", &self.name)
            .field("node_id", &self.node_id)
            .field("transform", &self.transform)
            .field("settings", &self.settings)
            .finish()
    }
}

/// Placed entry inside an [`Assembly`] or [`Plate`].
#[derive(Clone)]
pub struct PlacedSolid {
    pub name: String,
    pub node_id: NodeId,
    pub call_site: crate::provenance::CallSiteId,
    pub manifold: Arc<Manifold>,
    pub transform: RigidTransform,
    pub settings: ModifierSettings,
    /// Optional AMS/MMU filament slot & display color for multi-color 3MF/STL export
    /// and true-color `fabio-render` shading.
    pub filament: Option<Filament>,
}

impl std::fmt::Debug for PlacedSolid {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PlacedSolid")
            .field("name", &self.name)
            .field("node_id", &self.node_id)
            .field("call_site", &self.call_site)
            .field("transform", &self.transform)
            .field("settings", &self.settings)
            .field("filament", &self.filament)
            .finish()
    }
}

/// Placed protected clearance envelope inside an [`Assembly`].
#[derive(Clone)]
pub struct PlacedKeepOut {
    pub name: String,
    pub node_id: NodeId,
    pub call_site: crate::provenance::CallSiteId,
    pub manifold: Arc<Manifold>,
    pub transform: RigidTransform,
}

impl std::fmt::Debug for PlacedKeepOut {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PlacedKeepOut")
            .field("name", &self.name)
            .field("node_id", &self.node_id)
            .field("call_site", &self.call_site)
            .field("transform", &self.transform)
            .finish()
    }
}

/// In-use mating coordinate space. Assembly invariants (`keepout_disjoint`,
/// mating clearances) run here.
#[derive(Clone, Debug, Default)]
pub struct Assembly {
    pub solids: Vec<PlacedSolid>,
    pub keepouts: Vec<PlacedKeepOut>,
}

impl Assembly {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_solid(self, solid: Solid, transform: RigidTransform) -> Self {
        self.add_solid_internal(solid, transform, None)
    }

    /// Adds a solid to the assembly tagged with a [`Filament`] color for true-color assembly renders.
    pub fn add_solid_with_filament(
        self,
        solid: Solid,
        transform: RigidTransform,
        filament: Filament,
    ) -> Self {
        self.add_solid_internal(solid, transform, Some(filament))
    }

    fn add_solid_internal(
        mut self,
        solid: Solid,
        transform: RigidTransform,
        filament: Option<Filament>,
    ) -> Self {
        let (manifold, name, call_site) = with_active_ctx(|ctx| {
            let n = ctx.node(solid.0);
            (
                Arc::new(transform.apply(&n.manifold)),
                n.name
                    .clone()
                    .unwrap_or_else(|| format!("part_{}", self.solids.len() + 1)),
                n.call_site,
            )
        });
        self.solids.push(PlacedSolid {
            name,
            node_id: solid.0,
            call_site,
            manifold,
            transform,
            settings: ModifierSettings::default(),
            filament,
        });
        self
    }

    pub fn add_keepout(mut self, keepout: KeepOut, transform: RigidTransform) -> Self {
        let (manifold, name, call_site) = with_active_ctx(|ctx| {
            let n = ctx.node(keepout.0);
            (
                Arc::new(transform.apply(&n.manifold)),
                n.name
                    .clone()
                    .unwrap_or_else(|| format!("keepout_{}", self.keepouts.len() + 1)),
                n.call_site,
            )
        });
        self.keepouts.push(PlacedKeepOut {
            name,
            node_id: keepout.0,
            call_site,
            manifold,
            transform,
        });
        self
    }

    pub fn bounds(&self) -> Aabb3 {
        let mut iter = self
            .solids
            .iter()
            .map(|s| Aabb3::from_manifold(&s.manifold))
            .chain(
                self.keepouts
                    .iter()
                    .map(|k| Aabb3::from_manifold(&k.manifold)),
            );
        let Some(first) = iter.next() else {
            return Aabb3::EMPTY;
        };
        iter.fold(first, |acc, b| acc.union(&b))
    }
}

/// Build-bed coordinate space. Printability invariants and 3MF export run here.
#[derive(Clone, Debug, Default)]
pub struct Plate {
    pub items: Vec<PlacedSolid>,
    pub modifiers: Vec<PlacedModifier>,
    /// Optional project-level filament cooling / fan / min-layer-time overrides
    /// exported to `Metadata/project_settings.config` in 3MF.
    pub cooling: Option<CoolingProfile>,
    /// Optional Spiral Vase Mode configuration exported to slicer 3MF metadata
    /// and validated automatically during `verify_build`.
    pub vase_mode: Option<VaseModeConfig>,
    /// Registered pause-and-insert captive hardware pockets (`M601` pauses exported
    /// to `Metadata/custom_gcode_per_print_z.xml` and verified by `fabio-verify`).
    pub inserts: Vec<EmbeddedInsert>,
    /// Single-extruder layer-height filament swaps (`M600`, `type="1"` in
    /// `Metadata/custom_gcode_per_print_z.xml`).
    pub color_changes: Vec<ColorChange>,
}

impl Plate {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn place(self, solid: Solid, placement: Placement) -> Self {
        self.place_internal(solid, placement, ModifierSettings::default(), None)
    }

    /// Places a solid on the build plate assigned to a specific AMS/MMU [`Filament`] slot.
    pub fn place_with_filament(
        self,
        solid: Solid,
        placement: Placement,
        filament: Filament,
    ) -> Self {
        self.place_internal(
            solid,
            placement,
            ModifierSettings::default(),
            Some(filament),
        )
    }

    /// Places a solid on the build plate with per-part slicer overrides exported
    /// in `Metadata/Slic3r_PE_model.config`.
    pub fn place_with_settings(
        self,
        solid: Solid,
        placement: Placement,
        settings: ModifierSettings,
    ) -> Self {
        self.place_internal(solid, placement, settings, None)
    }

    /// Places a solid on the build plate with both a [`Filament`] slot and per-part
    /// [`ModifierSettings`].
    pub fn place_with_filament_and_settings(
        self,
        solid: Solid,
        placement: Placement,
        filament: Filament,
        settings: ModifierSettings,
    ) -> Self {
        self.place_internal(solid, placement, settings, Some(filament))
    }

    fn place_internal(
        mut self,
        solid: Solid,
        placement: Placement,
        settings: ModifierSettings,
        filament: Option<Filament>,
    ) -> Self {
        let (raw, name, call_site) = with_active_ctx(|ctx| {
            let n = ctx.node(solid.0);
            (
                Arc::clone(&n.manifold),
                n.name
                    .clone()
                    .unwrap_or_else(|| format!("part_{}", self.items.len() + 1)),
                n.call_site,
            )
        });

        let transform = match placement {
            Placement::OnBed => {
                let b = Aabb3::from_manifold(&raw);
                RigidTransform {
                    translate: [0.0, 0.0, -b.min[2]],
                    rotate_deg: [0.0; 3],
                }
            }
            Placement::Exact(t) => t,
            Placement::FlipZ => {
                let flipped = raw.rotate(180.0, 0.0, 0.0);
                let b = Aabb3::from_manifold(&flipped);
                RigidTransform {
                    translate: [0.0, 0.0, -b.min[2]],
                    rotate_deg: [180.0, 0.0, 0.0],
                }
            }
            Placement::RightOf { gap } => {
                let cur_max_x = self
                    .items
                    .iter()
                    .map(|p| Aabb3::from_manifold(&p.manifold).max[0])
                    .fold(f64::NEG_INFINITY, f64::max);
                let b = Aabb3::from_manifold(&raw);
                let dx = if cur_max_x.is_finite() {
                    (cur_max_x + gap.as_mm_f64()) - b.min[0]
                } else {
                    0.0
                };
                RigidTransform {
                    translate: [dx, 0.0, -b.min[2]],
                    rotate_deg: [0.0; 3],
                }
            }
            Placement::AutoOrient(policy) => policy.choose_transform(&raw),
        };

        let placed = Arc::new(transform.apply(&raw));
        self.items.push(PlacedSolid {
            name,
            node_id: solid.0,
            call_site,
            manifold: placed,
            transform,
            settings,
            filament,
        });
        self
    }

    /// Attaches optional project-level filament cooling / fan / min-layer-time
    /// overrides exported to `Metadata/project_settings.config` in 3MF.
    pub fn with_cooling(mut self, cooling: CoolingProfile) -> Self {
        self.cooling = if cooling.is_empty() {
            None
        } else {
            Some(cooling)
        };
        self
    }

    /// Configures this plate for Spiral Vase Mode ("Spiralize Outer Contour").
    pub fn with_vase_mode(mut self, vase_mode: VaseModeConfig) -> Self {
        self.vase_mode = Some(vase_mode);
        self
    }

    /// Registers an [`EmbeddedInsert`] on this build plate so `fabio-verify` validates
    /// its pocket printability/reachability and `fabio-export` emits slicer pause G-code.
    pub fn with_insert(mut self, insert: EmbeddedInsert) -> Self {
        self.inserts.push(insert);
        self
    }

    /// Registers multiple [`EmbeddedInsert`]s on this build plate.
    pub fn with_inserts(mut self, inserts: impl IntoIterator<Item = EmbeddedInsert>) -> Self {
        self.inserts.extend(inserts);
        self
    }

    /// Schedules a single-extruder layer-height filament swap (`M600`, `type="1"`).
    pub fn with_color_change(mut self, change: ColorChange) -> Self {
        self.color_changes.push(change);
        self
    }

    /// Schedules multiple single-extruder layer-height filament swaps (`M600`).
    pub fn with_color_changes(mut self, changes: impl IntoIterator<Item = ColorChange>) -> Self {
        self.color_changes.extend(changes);
        self
    }

    /// Returns `true` if any placed part has an assigned [`Filament`] or any
    /// [`ColorChange`] is scheduled on this plate.
    pub fn has_multicolor(&self) -> bool {
        self.items.iter().any(|i| i.filament.is_some()) || !self.color_changes.is_empty()
    }

    /// Returns `true` if placed items on this plate require more than one distinct
    /// filament `(rgb, material)` or mix tagged non-slot-1 parts with untagged default-slot parts.
    pub fn has_multiple_item_colors(&self) -> bool {
        let mut distinct: std::collections::BTreeSet<([u8; 3], String)> =
            std::collections::BTreeSet::new();
        let mut has_untagged = false;
        let mut has_non_default_slot = false;
        for item in &self.items {
            if let Some(f) = &item.filament {
                distinct.insert((f.rgb, f.material.to_ascii_uppercase()));
                if f.slot != 1 {
                    has_non_default_slot = true;
                }
            } else {
                has_untagged = true;
            }
        }
        distinct.len() > 1 || (has_untagged && has_non_default_slot)
    }

    /// Returns the effective layer-height [`ColorChange`] entries sorted by snapped Z,
    /// eliding any no-op swap whose target `(rgb, material)` already matches the currently
    /// active filament (so a multi-color model rendered in a single color/material never emits `M600`).
    pub fn effective_color_changes(&self, printer: &Printer) -> Vec<ColorChange> {
        if self.color_changes.is_empty() {
            return Vec::new();
        }
        let mut sorted = self.color_changes.clone();
        sorted.sort_by_key(|cc| cc.snapped_z(printer).um());

        // Starting filament identity: slot-1 item if present, otherwise first tagged item.
        let mut active: Option<([u8; 3], String)> = self
            .items
            .iter()
            .filter_map(|i| i.filament.as_ref())
            .find(|f| f.slot == 1)
            .or_else(|| self.items.iter().find_map(|i| i.filament.as_ref()))
            .map(|f| (f.rgb, f.material.to_ascii_uppercase()));

        let mut out = Vec::with_capacity(sorted.len());
        for cc in sorted {
            let key = (cc.filament.rgb, cc.filament.material.to_ascii_uppercase());
            if active.as_ref() == Some(&key) {
                continue;
            }
            active = Some(key);
            out.push(cc);
        }
        out
    }

    /// Returns the deduplicated, slot-sorted list of [`Filament`] spools referenced
    /// by placed parts and layer color changes on this plate.
    pub fn filament_palette(&self) -> Vec<Filament> {
        let mut by_slot: std::collections::BTreeMap<u8, Filament> =
            std::collections::BTreeMap::new();
        for item in &self.items {
            if let Some(f) = &item.filament {
                by_slot.entry(f.slot).or_insert_with(|| f.clone());
            }
        }
        for cc in &self.color_changes {
            by_slot
                .entry(cc.filament.slot)
                .or_insert_with(|| cc.filament.clone());
        }
        by_slot.into_values().collect()
    }

    /// Groups all registered inserts by their quantized `pause_z` (in micrometers),
    /// returning sorted [`PauseLayer`] entries so multiple magnets sharing the same
    /// roof height trigger a single slicer pause (`M601`) instead of duplicate pauses.
    pub fn coalesced_pauses(&self, printer: &Printer) -> Vec<PauseLayer> {
        let mut by_z: std::collections::BTreeMap<i64, Vec<&EmbeddedInsert>> =
            std::collections::BTreeMap::new();
        for ins in &self.inserts {
            let pz = ins.pause_z(printer);
            by_z.entry(pz.um()).or_default().push(ins);
        }
        by_z.into_iter()
            .map(|(z_um, group)| {
                let items: Vec<String> = group
                    .iter()
                    .map(|ins| format!("{} ({})", ins.label, ins.kind.short_desc()))
                    .collect();
                PauseLayer {
                    print_z_mm: (z_um as f64) / 1000.0,
                    message: format!("Insert {}", items.join("; ")),
                    insert_count: group.len(),
                }
            })
            .collect()
    }

    /// Attaches a slicer modifier volume (`Metadata/model_settings.config` in 3MF)
    /// at an explicit bed-space [`RigidTransform`].
    pub fn add_modifier(
        mut self,
        volume: Solid,
        transform: RigidTransform,
        settings: ModifierSettings,
    ) -> Self {
        let (raw, name) = with_active_ctx(|ctx| {
            let n = ctx.node(volume.0);
            (
                Arc::clone(&n.manifold),
                n.name
                    .clone()
                    .unwrap_or_else(|| format!("modifier_{}", self.modifiers.len() + 1)),
            )
        });
        let placed = Arc::new(transform.apply(&raw));
        self.modifiers.push(PlacedModifier {
            name,
            node_id: volume.0,
            manifold: placed,
            transform,
            settings,
        });
        self
    }

    /// Attaches a slicer modifier volume defined in the local frame of the most
    /// recently placed part on this plate, automatically inheriting its exact
    /// [`RigidTransform`] (including [`Placement::AutoOrient`] rotations!).
    pub fn add_modifier_for_last(mut self, volume: Solid, settings: ModifierSettings) -> Self {
        let transform = self
            .items
            .last()
            .map(|p| p.transform)
            .unwrap_or(RigidTransform::IDENTITY);
        self = self.add_modifier(volume, transform, settings);
        self
    }

    /// Combines all placed items on the plate into a single `Manifold` (preserving
    /// disconnected shells for multi-body print-in-place checks).
    pub fn combined_manifold(&self) -> Manifold {
        if self.items.is_empty() {
            return Manifold::empty();
        }
        let parts: Vec<Manifold> = self.items.iter().map(|i| (*i.manifold).clone()).collect();
        Manifold::compose(&parts)
    }

    pub fn bounds(&self) -> Aabb3 {
        let Some(first) = self
            .items
            .first()
            .map(|i| Aabb3::from_manifold(&i.manifold))
        else {
            return Aabb3::EMPTY;
        };
        self.items[1..].iter().fold(first, |acc, i| {
            acc.union(&Aabb3::from_manifold(&i.manifold))
        })
    }
}

/// Complete output of evaluating a model entry point.
#[derive(Clone, Debug)]
pub struct BuildOutput {
    pub assembly: Assembly,
    pub plate: Plate,
    pub checks: Vec<CheckRequest>,
    pub warnings: Vec<EvalWarning>,
    pub provenance: ProvenanceTable,
    pub suppressions: Vec<Suppression>,
    pub choices: ChoiceTape,
}

impl BuildOutput {
    pub fn from_plate(plate: Plate) -> Self {
        Self {
            assembly: Assembly::new(),
            plate,
            checks: Vec::new(),
            warnings: Vec::new(),
            provenance: ProvenanceTable::new(),
            suppressions: Vec::new(),
            choices: ChoiceTape::new(),
        }
    }

    pub fn new(assembly: Assembly, plate: Plate) -> Self {
        Self {
            assembly,
            plate,
            checks: Vec::new(),
            warnings: Vec::new(),
            provenance: ProvenanceTable::new(),
            suppressions: Vec::new(),
            choices: ChoiceTape::new(),
        }
    }

    /// Attaches provenance, checks, warnings, and suppressions from `ctx`.
    pub fn with_context_data(mut self, ctx: Context, choices: ChoiceTape) -> Self {
        self.checks = ctx.checks;
        self.warnings = ctx.warnings;
        self.suppressions = ctx.provenance.suppressions().to_vec();
        self.provenance = ctx.provenance;
        self.choices = choices;
        self
    }

    /// Evaluates a model closure in a fresh isolated context and `ChoiceTape`.
    pub fn eval(replay_choices: Vec<usize>, f: impl FnOnce() -> BuildOutput) -> Self {
        let ((mut out, ctx), tape) =
            crate::rand::with_choice_tape(replay_choices, || with_context(f));
        out.checks = ctx.checks;
        out.warnings = ctx.warnings;
        out.suppressions = ctx.provenance.suppressions().to_vec();
        out.provenance = ctx.provenance;
        out.choices = tape;
        out
    }

    /// Helper to rotate a placement by `angle` around Z.
    pub fn rot_z(angle: Angle) -> RigidTransform {
        RigidTransform {
            translate: [0.0; 3],
            rotate_deg: [0.0, 0.0, angle.as_deg_f64()],
        }
    }
}

/// Convenience helper for converting a single `Solid` straight into a `BuildOutput`.
pub fn single_part(solid: Solid) -> BuildOutput {
    BuildOutput::from_plate(Plate::new().place(solid, OnBed))
}
