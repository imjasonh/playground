//! Signed-margin Tier-1 FDM verification checks backed by `manifold-rust` and
//! `parry3d-f64` BVH queries, with triangle-to-source provenance reporting.

use fabio_core::{
    Aabb3, Angle, Area, BuildOutput, CallSiteId, CheckKind, CoolingProfile, InsertKind,
    InsertReachFace, JointMotion, Length, ModifierSettings, Plate, Printer, ProvenanceTable,
    UnitExt,
};
use manifold_rust::linalg::Vec3;
use manifold_rust::manifold::Manifold;
use manifold_rust::types::MeshGL64;
use parry3d_f64::math::{Pose, Rotation, Vector};
use parry3d_f64::query::{self, Ray, RayCast};
use parry3d_f64::shape::TriMesh;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;

/// Outcome status of a single verification check.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum CheckStatus {
    Pass,
    Fail,
    Suppressed { reason: String },
}

/// Quantitative diagnostic contract for every built-in and user-written check.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CheckOutcome {
    pub check_name: String,
    pub status: CheckStatus,
    /// Signed physical margin; values below `0.0` are violations.
    pub margin: f64,
    pub unit: String,
    pub region: Option<Aabb3>,
    pub culprits: Vec<CallSiteId>,
    pub culprit_spans: Vec<String>,
    pub failing_tris: Vec<u32>,
    pub message: String,
    pub help: Option<String>,
}

impl CheckOutcome {
    pub fn is_fail(&self) -> bool {
        matches!(self.status, CheckStatus::Fail)
    }

    fn resolve_spans(culprits: &[CallSiteId], prov: &ProvenanceTable) -> Vec<String> {
        culprits
            .iter()
            .filter_map(|&id| prov.get(id).map(|s| s.to_string()))
            .collect()
    }
}

/// Full verification report returned by `fab check` / `fab verify`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VerifyReport {
    pub passed: bool,
    pub outcomes: Vec<CheckOutcome>,
    pub warnings: Vec<String>,
    pub suppressions: Vec<String>,
    pub worst_margin: Option<(String, f64, String)>,
}

impl VerifyReport {
    /// Collects the union of all failing triangle indices for renderer highlighting.
    pub fn failing_triangles(&self) -> HashSet<u32> {
        self.outcomes
            .iter()
            .filter(|o| o.is_fail())
            .flat_map(|o| o.failing_tris.iter().copied())
            .collect()
    }

    /// Returns the world AABB of the highest-severity failing check (for `--cutaway auto-fail`).
    pub fn worst_failure_region(&self) -> Option<Aabb3> {
        self.outcomes
            .iter()
            .filter(|o| o.is_fail() && o.region.is_some())
            .min_by(|a, b| {
                a.margin
                    .partial_cmp(&b.margin)
                    .unwrap_or(std::cmp::Ordering::Equal)
            })
            .and_then(|o| o.region)
    }

    /// Formats a human-readable diagnostic report including compiler-style
    /// `file:line:col` source excerpts for every failing check.
    pub fn format_human(&self, prov: &ProvenanceTable) -> String {
        let mut out = String::new();
        for o in &self.outcomes {
            let tag = match &o.status {
                CheckStatus::Pass => "PASS",
                CheckStatus::Fail => "FAIL",
                CheckStatus::Suppressed { .. } => "SUPP",
            };
            out.push_str(&format!(
                "[{tag}] {:<20} margin={:+.3} {:<7} {}\n",
                o.check_name, o.margin, o.unit, o.message
            ));
            if o.is_fail() {
                for &cid in &o.culprits {
                    if let Some(span) = prov.get(cid) {
                        let note = span.label.as_deref().unwrap_or(&o.check_name);
                        out.push_str(&fabio_core::format_span_excerpt(
                            &span.file,
                            span.line,
                            span.column,
                            note,
                        ));
                        out.push('\n');
                    }
                }
                if let Some(help) = &o.help {
                    out.push_str(&format!("   help: {help}\n"));
                }
            }
        }
        for w in &self.warnings {
            out.push_str(&format!("[WARN] {w}\n"));
        }
        for s in &self.suppressions {
            out.push_str(&format!("[SUPP] {s}\n"));
        }
        out
    }
}

fn tri_positions(mesh: &MeshGL64, tri_idx: usize) -> Option<[[f64; 3]; 3]> {
    let np = mesh.num_prop as usize;
    if np < 3 {
        return None;
    }
    let b = tri_idx * 3;
    let mut out = [[0.0; 3]; 3];
    for (k, dst) in out.iter_mut().enumerate() {
        let vi = *mesh.tri_verts.get(b + k)? as usize * np;
        *dst = [
            *mesh.vert_properties.get(vi)?,
            *mesh.vert_properties.get(vi + 1)?,
            *mesh.vert_properties.get(vi + 2)?,
        ];
    }
    Some(out)
}

fn tri_normal_and_centroid(pts: [[f64; 3]; 3]) -> ([f64; 3], [f64; 3]) {
    let e1 = [
        pts[1][0] - pts[0][0],
        pts[1][1] - pts[0][1],
        pts[1][2] - pts[0][2],
    ];
    let e2 = [
        pts[2][0] - pts[0][0],
        pts[2][1] - pts[0][1],
        pts[2][2] - pts[0][2],
    ];
    let n = [
        e1[1] * e2[2] - e1[2] * e2[1],
        e1[2] * e2[0] - e1[0] * e2[2],
        e1[0] * e2[1] - e1[1] * e2[0],
    ];
    let len = (n[0] * n[0] + n[1] * n[1] + n[2] * n[2]).sqrt();
    let unit = if len > 1e-12 {
        [n[0] / len, n[1] / len, n[2] / len]
    } else {
        [0.0, 0.0, 0.0]
    };
    let c = [
        (pts[0][0] + pts[1][0] + pts[2][0]) / 3.0,
        (pts[0][1] + pts[1][1] + pts[2][1]) / 3.0,
        (pts[0][2] + pts[1][2] + pts[2][2]) / 3.0,
    ];
    (unit, c)
}

fn manifold_to_trimesh(m: &Manifold) -> Option<TriMesh> {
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

fn check_aabb_union(acc: &mut Option<Aabb3>, pts: [[f64; 3]; 3]) {
    let tri_box = Aabb3 {
        min: [
            pts[0][0].min(pts[1][0]).min(pts[2][0]),
            pts[0][1].min(pts[1][1]).min(pts[2][1]),
            pts[0][2].min(pts[1][2]).min(pts[2][2]),
        ],
        max: [
            pts[0][0].max(pts[1][0]).max(pts[2][0]),
            pts[0][1].max(pts[1][1]).max(pts[2][1]),
            pts[0][2].max(pts[1][2]).max(pts[2][2]),
        ],
    };
    *acc = Some(match acc {
        Some(prev) => prev.union(&tri_box),
        None => tri_box,
    });
}

fn apply_suppression(outcome: &mut CheckOutcome, prov: &ProvenanceTable) {
    if !outcome.is_fail() {
        return;
    }
    for &site in &outcome.culprits {
        if let Some(reason) = prov.suppression_reason(&outcome.check_name, site) {
            outcome.status = CheckStatus::Suppressed {
                reason: reason.to_string(),
            };
            outcome.message = format!("suppressed ({reason}): {}", outcome.message);
            return;
        }
    }
}

fn signed_mesh_volume(m: &Manifold) -> f64 {
    let gl = m.get_mesh_gl64(0);
    let num_tris = gl.tri_verts.len() / 3;
    let mut vol6 = 0.0;
    for t in 0..num_tris {
        let Some(pts) = tri_positions(&gl, t) else {
            continue;
        };
        let (a, b, c) = (pts[0], pts[1], pts[2]);
        let cx = b[1] * c[2] - b[2] * c[1];
        let cy = b[2] * c[0] - b[0] * c[2];
        let cz = b[0] * c[1] - b[1] * c[0];
        vol6 += a[0] * cx + a[1] * cy + a[2] * cz;
    }
    vol6 / 6.0
}

/// 1. `single_shell`: verifies the manifold consists of exactly one connected solid shell
///    (ignoring negative-volume internal cavity shells, which are checked by `no_sealed_voids`).
pub fn check_single_shell(
    m: &Manifold,
    fallback_site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let shells = m.decompose();
    let count = shells
        .iter()
        .filter(|s| signed_mesh_volume(s) > 0.0)
        .count();
    let margin = 1.0 - (count as f64 - 1.0).max(0.0) - if count == 0 { 1.0 } else { 0.0 };
    let pass = count == 1;
    let culprits = vec![fallback_site];
    CheckOutcome {
        check_name: "single_shell".to_string(),
        status: if pass {
            CheckStatus::Pass
        } else {
            CheckStatus::Fail
        },
        margin: if pass { 0.0 } else { margin.min(-1.0) },
        unit: "shells".to_string(),
        region: if m.is_empty() {
            None
        } else {
            Some(Aabb3::from_manifold(m))
        },
        culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
        culprits,
        failing_tris: Vec::new(),
        message: if pass {
            "exactly 1 connected shell".to_string()
        } else {
            format!("expected 1 connected shell, found {count}")
        },
        help: if pass {
            None
        } else {
            Some("overlap or join disconnected parts, or use `no_floating_shells()` for print-in-place assemblies".to_string())
        },
    }
}

/// 2. `no_floating_shells`: verifies every disconnected positive-volume shell touches the build bed.
pub fn check_no_floating_shells(
    m: &Manifold,
    printer: &Printer,
    fallback_site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let shells: Vec<Manifold> = m
        .decompose()
        .into_iter()
        .filter(|s| signed_mesh_volume(s) > 0.0)
        .collect();
    let probe_z = (printer.layer_h.as_mm_f64() * 0.5).max(0.05);
    let mut floating = 0usize;
    let mut worst_min_z = f64::INFINITY;
    let mut region: Option<Aabb3> = None;
    let mut culprit_set = HashSet::new();

    for s in &shells {
        let b = Aabb3::from_manifold(s);
        let contact = s.slice(probe_z).area();
        if contact <= 1e-6 {
            floating += 1;
            worst_min_z = worst_min_z.min(b.min[2]);
            region = Some(match region {
                Some(r) => r.union(&b),
                None => b,
            });
            let sgl = s.get_mesh_gl64(0);
            for site in prov.map_mesh_triangles(&sgl, fallback_site) {
                culprit_set.insert(site);
            }
        } else {
            worst_min_z = worst_min_z.min(0.0);
        }
    }

    let overall_min_z = if m.is_empty() {
        0.0
    } else {
        Aabb3::from_manifold(m).min[2]
    };
    let z0_ok = m.is_empty() || overall_min_z.abs() <= 0.05;
    let pass = floating == 0 && z0_ok;
    let margin = if pass {
        0.0
    } else if floating > 0 && worst_min_z.is_finite() && worst_min_z > 0.0 {
        -worst_min_z
    } else if !z0_ok {
        -overall_min_z.abs()
    } else {
        -(floating as f64)
    };
    let mut culprits: Vec<CallSiteId> = if culprit_set.is_empty() {
        vec![fallback_site]
    } else {
        culprit_set.into_iter().collect()
    };
    culprits.sort();
    let mut out = CheckOutcome {
        check_name: "no_floating_shells".to_string(),
        status: if pass {
            CheckStatus::Pass
        } else {
            CheckStatus::Fail
        },
        margin,
        unit: "mm".to_string(),
        region,
        culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
        culprits,
        failing_tris: Vec::new(),
        message: if pass {
            format!(
                "all {} shell(s) sit flat on the build plate (z0={overall_min_z:.3}mm)",
                shells.len()
            )
        } else if floating > 0 {
            format!(
                "{floating} of {} shell(s) float above the build plate (lowest floating z={worst_min_z:.2}mm)",
                shells.len()
            )
        } else {
            format!("plate base z0={overall_min_z:.3}mm is not seated at Z=0 (±0.05mm)")
        },
        help: if pass {
            None
        } else {
            Some("place detached geometry on the build plate with `.align(Align::Bottom, Bed::z0())` or connect it with a solid feature".to_string())
        },
    };
    apply_suppression(&mut out, prov);
    out
}

/// 3. `no_hanging_islands`: bottom-up 2D `CrossSection` layer sweep at `printer.layer_h`
///    catching empty layers and mid-air hanging islands not reached within a 45°
///    step-out (`max_step = 1.25 * layer_h`) from the layer below.
pub fn check_no_hanging_islands(
    m: &Manifold,
    printer: &Printer,
    fallback_site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    if m.is_empty() {
        return CheckOutcome {
            check_name: "no_hanging_islands".to_string(),
            status: CheckStatus::Pass,
            margin: 0.0,
            unit: "islands".to_string(),
            region: None,
            culprits: vec![],
            culprit_spans: vec![],
            failing_tris: vec![],
            message: "empty geometry".to_string(),
            help: None,
        };
    }

    let b = Aabb3::from_manifold(m);
    let layer_h = printer.layer_h.as_mm_f64().max(0.1);
    let step = if (b.max[2] - b.min[2]) > 80.0 {
        (layer_h * 2.0).max(0.3)
    } else {
        layer_h
    };
    let max_step = (step * 1.25).max(0.25);
    let bed_probe = (layer_h * 0.5).max(0.05);
    let z_end = b.max[2] - layer_h * 0.5;

    let mut prev = m.slice(bed_probe);
    let mut islands = 0usize;
    let mut empty_layers = 0usize;
    let mut region: Option<Aabb3> = None;
    let mut z = if b.min[2] > bed_probe + step {
        b.min[2] + layer_h * 0.5
    } else {
        bed_probe + step
    };

    while z <= z_end {
        let cur = m.slice(z);
        if cur.area() < 1e-3 {
            empty_layers += 1;
            let eb = Aabb3 {
                min: [b.min[0], b.min[1], z - step * 0.5],
                max: [b.max[0], b.max[1], z + step * 0.5],
            };
            region = Some(match region {
                Some(existing) => existing.union(&eb),
                None => eb,
            });
            prev = cur;
            z += step;
            continue;
        }
        let contours = cur.decompose();
        let prev_polys = if prev.num_contour() > 32 {
            Some(prev.to_polygons())
        } else {
            None
        };
        let mut prev_reach: Option<manifold_rust::cross_section::CrossSection> = None;
        for c in &contours {
            let area = c.area();
            if area < 0.01 {
                continue;
            }
            let directly_supported = cross_section_overlaps_fast(c, &prev, prev_polys.as_deref());
            let supported = if directly_supported {
                true
            } else if prev.is_empty() {
                false
            } else {
                let reach = prev_reach.get_or_insert_with(|| prev.offset(max_step));
                c.intersection(reach).area() > 1e-4
            };
            if !supported {
                islands += 1;
                let r = c.bounds();
                let ib = Aabb3 {
                    min: [r.min.x, r.min.y, z - step * 0.5],
                    max: [r.max.x, r.max.y, z + step * 0.5],
                };
                region = Some(match region {
                    Some(existing) => existing.union(&ib),
                    None => ib,
                });
            }
        }
        prev = cur;
        z += step;
    }

    let total_faults = islands + empty_layers;
    let pass = total_faults == 0;
    let culprits = vec![fallback_site];
    let mut out = CheckOutcome {
        check_name: "no_hanging_islands".to_string(),
        status: if pass {
            CheckStatus::Pass
        } else {
            CheckStatus::Fail
        },
        margin: if pass { 0.0 } else { -(total_faults as f64) },
        unit: "islands".to_string(),
        region,
        culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
        culprits,
        failing_tris: Vec::new(),
        message: if pass {
            "no empty layers or mid-air hanging islands detected across Z sweep".to_string()
        } else if empty_layers > 0 && islands == 0 {
            format!("found {empty_layers} empty layer gap(s) across Z sweep")
        } else if empty_layers > 0 {
            format!(
                "found {islands} mid-air hanging island(s) and {empty_layers} empty layer gap(s)"
            )
        } else {
            format!(
                "found {islands} mid-air hanging island contour(s) with no support on layer below"
            )
        },
        help: if pass {
            None
        } else {
            Some(
                "add a 45° chamfer/corbel underneath or reorient the part on the build plate"
                    .to_string(),
            )
        },
    };
    apply_suppression(&mut out, prov);
    out
}

/// Even-odd point-in-multipolygon test handling outer CCW contours and CW holes.
fn point_in_polygons(px: f64, py: f64, polys: &[Vec<manifold_rust::linalg::Vec2>]) -> bool {
    let mut inside = false;
    for ring in polys {
        let n = ring.len();
        if n < 3 {
            continue;
        }
        let mut j = n - 1;
        for i in 0..n {
            let xi = ring[i].x;
            let yi = ring[i].y;
            let xj = ring[j].x;
            let yj = ring[j].y;
            if ((yi > py) != (yj > py)) && (px < (xj - xi) * (py - yi) / (yj - yi) + xi) {
                inside = !inside;
            }
            j = i;
        }
    }
    inside
}

/// Sound overlap test between a single connected contour `c` and the previous
/// layer `prev`. Uses an O(V) interior-point witness on dense perforated slices
/// (>32 contours) before falling back to exact 2D `CrossSection::intersection`.
fn cross_section_overlaps_fast(
    c: &manifold_rust::cross_section::CrossSection,
    prev: &manifold_rust::cross_section::CrossSection,
    prev_polys: Option<&[Vec<manifold_rust::linalg::Vec2>]>,
) -> bool {
    if prev.is_empty() {
        return false;
    }
    let cb = c.bounds();
    let pb = prev.bounds();
    if cb.max.x < pb.min.x || cb.min.x > pb.max.x || cb.max.y < pb.min.y || cb.min.y > pb.max.y {
        return false;
    }
    if let Some(pp) = prev_polys {
        let c_polys = c.to_polygons();
        if let Some(outer) = c_polys.first() {
            let n = outer.len();
            if n >= 3 {
                let stride = (n / 12).max(1);
                for i in (0..n).step_by(stride) {
                    let a = outer[i];
                    let b = outer[(i + 1) % n];
                    let ex = b.x - a.x;
                    let ey = b.y - a.y;
                    let len = ex.hypot(ey);
                    if len < 1e-6 {
                        continue;
                    }
                    let nx = -ey / len;
                    let ny = ex / len;
                    let mx = 0.5 * (a.x + b.x) + nx * 0.05;
                    let my = 0.5 * (a.y + b.y) + ny * 0.05;
                    if point_in_polygons(mx, my, &c_polys) && point_in_polygons(mx, my, pp) {
                        return true;
                    }
                }
            }
        }
    }
    c.intersection(prev).area() > 1e-4
}

/// Tests whether a downward-facing overhang/arch/bridge point `c` (with outward
/// normal `n`) is supported on both opposing sides along a horizontal axis
/// within `max_span` mm just below `c[2]`.
fn is_supported_bridge(
    trimesh: &TriMesh,
    c: [f64; 3],
    n: [f64; 3],
    layer_h: f64,
    max_span: f64,
) -> bool {
    let dz = (layer_h * 0.5).max(0.05);
    let probe_z = c[2] - dz;
    if probe_z <= 0.0 {
        return true;
    }
    let origin = Vector::new(c[0] + n[0] * 0.04, c[1] + n[1] * 0.04, probe_z);
    let diag = std::f64::consts::FRAC_1_SQRT_2;
    for axis in [
        (Vector::new(1.0, 0.0, 0.0), Vector::new(-1.0, 0.0, 0.0)),
        (Vector::new(0.0, 1.0, 0.0), Vector::new(0.0, -1.0, 0.0)),
        (Vector::new(diag, diag, 0.0), Vector::new(-diag, -diag, 0.0)),
        (Vector::new(diag, -diag, 0.0), Vector::new(-diag, diag, 0.0)),
    ] {
        let hit_pos = trimesh.cast_local_ray(&Ray::new(origin, axis.0), max_span, false);
        let hit_neg = trimesh.cast_local_ray(&Ray::new(origin, axis.1), max_span, false);
        if let (Some(d1), Some(d2)) = (hit_pos, hit_neg)
            && d1 + d2 <= max_span + 1e-3
        {
            return true;
        }
    }
    false
}

/// 4. `max_overhang(deg)`: flags downward-facing triangles steeper than `max_angle`
///    from vertical above the first layer, grouped by `CallSiteId`, exempting
///    horizontal bridges and arched ceilings supported on opposing walls
///    within `printer.max_bridge`.
pub fn check_max_overhang(
    m: &Manifold,
    max_angle: Angle,
    printer: &Printer,
    fallback_site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let gl = m.get_mesh_gl64(0);
    let num_tris = gl.tri_verts.len() / 3;
    let tri_sites = prov.map_mesh_triangles(&gl, fallback_site);
    let max_deg = max_angle.as_deg_f64();
    let layer_h = printer.layer_h.as_mm_f64();
    let z_floor = layer_h * 1.1;
    let max_bridge = printer.max_bridge.as_mm_f64();
    let mut bridge_trimesh: Option<Option<TriMesh>> = None;

    let mut worst_deg = 0.0f64;
    let mut total_area = 0.0f64;
    let mut failing_area = 0.0f64;
    let mut failing_tris = Vec::new();
    let mut culprit_set = HashSet::new();
    let mut region: Option<Aabb3> = None;

    for (t, &site) in tri_sites.iter().enumerate().take(num_tris) {
        let Some(pts) = tri_positions(&gl, t) else {
            continue;
        };
        let (n, c) = tri_normal_and_centroid(pts);
        let ux = pts[1][0] - pts[0][0];
        let uy = pts[1][1] - pts[0][1];
        let uz = pts[1][2] - pts[0][2];
        let vx = pts[2][0] - pts[0][0];
        let vy = pts[2][1] - pts[0][1];
        let vz = pts[2][2] - pts[0][2];
        let tri_area = 0.5
            * ((uy * vz - uz * vy).powi(2)
                + (uz * vx - ux * vz).powi(2)
                + (ux * vy - uy * vx).powi(2))
            .sqrt();
        total_area += tri_area;

        if c[2] <= z_floor {
            continue;
        }
        // Only downward-facing surfaces can overhang.
        if n[2] < -1e-6 {
            let angle_from_vert = (-n[2]).clamp(0.0, 1.0).asin().to_degrees();
            if angle_from_vert > max_deg + 0.5 {
                let supported_bridge = if max_bridge > 0.0 {
                    let tm = bridge_trimesh.get_or_insert_with(|| manifold_to_trimesh(m));
                    tm.as_ref()
                        .is_some_and(|mesh| is_supported_bridge(mesh, c, n, layer_h, max_bridge))
                } else {
                    false
                };
                if !supported_bridge {
                    if angle_from_vert > worst_deg {
                        worst_deg = angle_from_vert;
                    }
                    failing_area += tri_area;
                    failing_tris.push(t as u32);
                    culprit_set.insert(site);
                    check_aabb_union(&mut region, pts);
                }
            } else if angle_from_vert > worst_deg {
                worst_deg = angle_from_vert;
            }
        }
    }

    let oh_pct = 100.0 * failing_area / total_area.max(1e-6);
    let margin = max_deg - worst_deg;
    let pass = failing_tris.is_empty();
    let mut culprits: Vec<CallSiteId> = culprit_set.into_iter().collect();
    culprits.sort();
    let mut out = CheckOutcome {
        check_name: "max_overhang".to_string(),
        status: if pass {
            CheckStatus::Pass
        } else {
            CheckStatus::Fail
        },
        margin: if pass {
            margin.max(0.0)
        } else {
            margin.min(-0.1)
        },
        unit: "deg".to_string(),
        region,
        culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
        culprits,
        failing_tris,
        message: if pass {
            format!(
                "worst overhang {worst_deg:.1}° <= limit {max_deg:.1}° (0.00% unsupported area)"
            )
        } else {
            format!(
                "overhang reaches {worst_deg:.1}° (limit {max_deg:.1}°, {oh_pct:.2}% of surface area)"
            )
        },
        help: if pass {
            None
        } else {
            Some("chamfer the underside to <= 45°, reorient the part, or add `allow_check(\"max_overhang\", ...)` for an intentional bridge".to_string())
        },
    };
    apply_suppression(&mut out, prov);
    out
}

/// 5. `min_bed_contact(area)`: checks cross-sectional contact area at `z = 0.05 mm`.
pub fn check_min_bed_contact(
    m: &Manifold,
    min_area: Area,
    fallback_site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let contact = m.slice(0.05).area();
    let margin = contact - min_area.as_mm2();
    let pass = margin >= 0.0;
    let culprits = vec![fallback_site];
    let mut out = CheckOutcome {
        check_name: "min_bed_contact".to_string(),
        status: if pass {
            CheckStatus::Pass
        } else {
            CheckStatus::Fail
        },
        margin,
        unit: "mm2".to_string(),
        region: if m.is_empty() {
            None
        } else {
            Some(Aabb3::from_manifold(m))
        },
        culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
        culprits,
        failing_tris: Vec::new(),
        message: format!(
            "bed contact {contact:.2} mm² (required {:.2} mm²)",
            min_area.as_mm2()
        ),
        help: if pass {
            None
        } else {
            Some("widen the base footprint or lay the largest flat face onto Z=0".to_string())
        },
    };
    apply_suppression(&mut out, prov);
    out
}

/// 6. `min_clearance(a, b, mm)`: `parry3d-f64` BVH distance paired with Manifold
///    intersection volume check for negative penetration margin.
pub fn check_min_clearance(
    a: &Manifold,
    b: &Manifold,
    min_gap: Length,
    label_a: &str,
    label_b: &str,
    site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let overlap_vol = a.intersection(b).volume();
    let min_mm = min_gap.as_mm_f64();

    let (dist, message) = if overlap_vol > 1e-6 {
        (
            -overlap_vol.cbrt(),
            format!("`{label_a}` and `{label_b}` collide with {overlap_vol:.3} mm³ overlap"),
        )
    } else if let (Some(ta), Some(tb)) = (manifold_to_trimesh(a), manifold_to_trimesh(b)) {
        let d = query::distance(&Pose::IDENTITY, &ta, &Pose::IDENTITY, &tb)
            .map(|sd| sd.distance)
            .unwrap_or(0.0);
        (
            d,
            format!(
                "clearance between `{label_a}` and `{label_b}` is {d:.3} mm (min {min_mm:.3} mm)"
            ),
        )
    } else {
        (0.0, "empty mesh in clearance check".to_string())
    };

    let margin = dist - min_mm;
    let pass = margin >= -1e-6;
    let culprits = vec![site];
    let mut out = CheckOutcome {
        check_name: "min_clearance".to_string(),
        status: if pass {
            CheckStatus::Pass
        } else {
            CheckStatus::Fail
        },
        margin,
        unit: "mm".to_string(),
        region: Some(Aabb3::from_manifold(a).union(&Aabb3::from_manifold(b))),
        culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
        culprits,
        failing_tris: Vec::new(),
        message,
        help: if pass {
            None
        } else {
            Some("increase spacing or adjust layout constraints to preserve clearance".to_string())
        },
    };
    apply_suppression(&mut out, prov);
    out
}

fn motion_pose_at(motion: Option<JointMotion>, t: f64) -> Pose {
    match motion {
        None => Pose::IDENTITY,
        Some(JointMotion::Revolute {
            origin_mm,
            axis,
            start_deg,
            end_deg,
        }) => {
            let deg = start_deg + (end_deg - start_deg) * t;
            let o = Vector::new(origin_mm[0], origin_mm[1], origin_mm[2]);
            let ax = Vector::new(axis[0], axis[1], axis[2]).normalize_or_zero();
            if ax.length_squared() < 1e-12 {
                return Pose::IDENTITY;
            }
            let rot = Rotation::from_axis_angle(ax, deg.to_radians());
            let trans = o - rot * o;
            Pose::from_parts(trans, rot)
        }
        Some(JointMotion::Prismatic {
            axis,
            start_mm,
            end_mm,
        }) => {
            let d = start_mm + (end_mm - start_mm) * t;
            let ax = Vector::new(axis[0], axis[1], axis[2]).normalize_or_zero();
            Pose::from_parts(ax * d, Rotation::IDENTITY)
        }
    }
}

fn format_motion_pose(motion: Option<JointMotion>, t: f64) -> Option<String> {
    match motion? {
        JointMotion::Revolute {
            start_deg, end_deg, ..
        } => Some(format!("{:.1}°", start_deg + (end_deg - start_deg) * t)),
        JointMotion::Prismatic {
            start_mm, end_mm, ..
        } => Some(format!("{:.2} mm", start_mm + (end_mm - start_mm) * t)),
    }
}

/// 6b. `swept_clearance`: verifies that two rigid bodies maintain `>= min_gap` across
/// `steps + 1` evenly-spaced poses (`t ∈ [0.0, 1.0]`) along optional revolute or prismatic
/// kinematic paths, reusing `parry3d` BVHs with zero CSG rebuilds per pose.
#[allow(clippy::too_many_arguments)]
pub fn check_swept_clearance(
    a: &Manifold,
    b: &Manifold,
    target_motion: Option<JointMotion>,
    other_motion: Option<JointMotion>,
    steps: usize,
    min_gap: Length,
    label_a: &str,
    label_b: &str,
    site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let min_mm = min_gap.as_mm_f64();
    let n_steps = steps.max(1);

    let (Some(ta), Some(tb)) = (manifold_to_trimesh(a), manifold_to_trimesh(b)) else {
        let culprits = vec![site];
        let mut out = CheckOutcome {
            check_name: "swept_clearance".to_string(),
            status: CheckStatus::Fail,
            margin: -min_mm,
            unit: "mm".to_string(),
            region: None,
            culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
            culprits,
            failing_tris: Vec::new(),
            message: format!("empty mesh in swept_clearance between `{label_a}` and `{label_b}`"),
            help: None,
        };
        apply_suppression(&mut out, prov);
        return out;
    };

    let mut worst_dist = f64::INFINITY;
    let mut worst_t = 0.0f64;
    let mut first_fail_t: Option<f64> = None;

    for i in 0..=n_steps {
        let t = i as f64 / n_steps as f64;
        let pose_a = motion_pose_at(target_motion, t);
        let pose_b = motion_pose_at(other_motion, t);
        let dist = query::distance(&pose_a, &ta, &pose_b, &tb)
            .map(|sd| sd.distance)
            .unwrap_or(0.0);

        if dist < worst_dist {
            worst_dist = dist;
            worst_t = t;
        }
        if first_fail_t.is_none() && (dist - min_mm) < -1e-6 {
            first_fail_t = Some(t);
        }
    }

    // If surfaces are disjoint at t=0, also guard against one solid completely nested inside the other.
    if worst_dist > 1e-6 && target_motion.is_none() && other_motion.is_none() {
        let overlap_vol = a.intersection(b).volume();
        if overlap_vol > 1e-6 {
            worst_dist = -overlap_vol.cbrt();
            worst_t = 0.0;
            first_fail_t = Some(0.0);
        }
    }

    let margin = worst_dist - min_mm;
    let pass = margin >= -1e-6;
    let describe_t = |t: f64| -> String {
        match (
            format_motion_pose(target_motion, t),
            format_motion_pose(other_motion, t),
        ) {
            (Some(sa), Some(sb)) => format!("({sa}, {sb})"),
            (Some(sa), None) => sa,
            (None, Some(sb)) => sb,
            (None, None) => format!("t={t:.2}"),
        }
    };

    let message = if pass {
        format!(
            "swept clearance between `{label_a}` and `{label_b}` >= {worst_dist:.3} mm across {} poses (min {min_mm:.3} mm, tightest at {})",
            n_steps + 1,
            describe_t(worst_t),
        )
    } else if worst_dist <= 1e-6 {
        let first_str = first_fail_t
            .map(describe_t)
            .unwrap_or_else(|| describe_t(worst_t));
        format!(
            "`{label_a}` and `{label_b}` collide during joint sweep (first interference at {first_str}, min required {min_mm:.3} mm)"
        )
    } else {
        format!(
            "swept clearance between `{label_a}` and `{label_b}` drops to {worst_dist:.3} mm at {} (min {min_mm:.3} mm)",
            describe_t(worst_t),
        )
    };

    let culprits = vec![site];
    let mut out = CheckOutcome {
        check_name: "swept_clearance".to_string(),
        status: if pass {
            CheckStatus::Pass
        } else {
            CheckStatus::Fail
        },
        margin,
        unit: "mm".to_string(),
        region: Some(Aabb3::from_manifold(a).union(&Aabb3::from_manifold(b))),
        culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
        culprits,
        failing_tris: Vec::new(),
        message,
        help: if pass {
            None
        } else {
            Some(
                "increase joint clearance, adjust pivot axis/offset, or narrow the motion range"
                    .to_string(),
            )
        },
    };
    apply_suppression(&mut out, prov);
    out
}

/// 7. `keepout_disjoint`: verifies solids do not intrude into any `KeepOut` volume.
pub fn check_keepout_disjoint(
    solid: &Manifold,
    keepout: &Manifold,
    solid_name: &str,
    keepout_name: &str,
    site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let overlap = solid.intersection(keepout);
    let vol = overlap.volume();
    let pass = vol <= 1e-6;
    let margin = if pass { 0.0 } else { -vol.cbrt() };
    let region = if pass {
        None
    } else {
        Some(Aabb3::from_manifold(&overlap))
    };
    let culprits = vec![site];
    let mut out = CheckOutcome {
        check_name: "keepout_disjoint".to_string(),
        status: if pass {
            CheckStatus::Pass
        } else {
            CheckStatus::Fail
        },
        margin,
        unit: "mm".to_string(),
        region,
        culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
        culprits,
        failing_tris: Vec::new(),
        message: if pass {
            format!("`{solid_name}` is disjoint from KeepOut `{keepout_name}`")
        } else {
            format!("`{solid_name}` intrudes into KeepOut `{keepout_name}` by {vol:.3} mm³")
        },
        help: if pass {
            None
        } else {
            Some("move or carve material away from the protected KeepOut envelope".to_string())
        },
    };
    apply_suppression(&mut out, prov);
    out
}

/// 7b. `retains_keepout`: verifies an enclosure physically retains a `KeepOut` device along `+Z`
/// via opposing inward retaining lips overhanging above `keepout.max_z` on at least one opposing
/// axis pair (`±X` or `±Y`) by at least `min_overhang`.
pub fn check_retains_keepout(
    solid: &Manifold,
    keepout: &Manifold,
    solid_name: &str,
    keepout_name: &str,
    min_overhang: Length,
    site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let req = min_overhang.as_mm_f64().max(0.1);
    let ko_bb = Aabb3::from_manifold(keepout);
    let ko_h_z = (ko_bb.max[2] - ko_bb.min[2]).max(0.1);
    let z_top = ko_bb.max[2];
    let cx = 0.5 * (ko_bb.min[0] + ko_bb.max[0]);
    let cy = 0.5 * (ko_bb.min[1] + ko_bb.max[1]);

    // Project the exact KeepOut XY silhouette upward from z_top to z_top + 10 mm.
    let proj_h = 10.0;
    let ko_proj = keepout
        .translate(Vec3::new(0.0, 0.0, -ko_bb.min[2]))
        .scale(Vec3::new(1.0, 1.0, proj_h / ko_h_z))
        .translate(Vec3::new(0.0, 0.0, z_top));

    let overlap = solid.intersection(&ko_proj);
    let (ov_neg_x, ov_pos_x, ov_neg_y, ov_pos_y) = if overlap.is_empty() || overlap.volume() <= 1e-4
    {
        (0.0, 0.0, 0.0, 0.0)
    } else {
        let measure_half = |ox: f64, oy: f64, sx: f64, sy: f64| -> Option<Aabb3> {
            let box_m = Manifold::cube(Vec3::new(sx, sy, proj_h + 2.0), false)
                .translate(Vec3::new(ox, oy, z_top - 1.0));
            let part = overlap.intersection(&box_m);
            if part.is_empty() || part.volume() <= 1e-5 {
                None
            } else {
                Some(Aabb3::from_manifold(&part))
            }
        };
        let ko_w = (ko_bb.max[0] - ko_bb.min[0]).max(1.0);
        let ko_h = (ko_bb.max[1] - ko_bb.min[1]).max(1.0);
        let mid_y_span = 0.50 * ko_h;
        let mid_x_span = 0.50 * ko_w;
        let nx = measure_half(
            ko_bb.min[0] - 2.0,
            cy - 0.5 * mid_y_span,
            (cx - ko_bb.min[0]) + 2.0,
            mid_y_span,
        )
        .map(|b| (b.max[0] - ko_bb.min[0]).max(0.0))
        .unwrap_or(0.0);
        let px = measure_half(
            cx,
            cy - 0.5 * mid_y_span,
            (ko_bb.max[0] - cx) + 2.0,
            mid_y_span,
        )
        .map(|b| (ko_bb.max[0] - b.min[0]).max(0.0))
        .unwrap_or(0.0);
        let ny = measure_half(
            cx - 0.5 * mid_x_span,
            ko_bb.min[1] - 2.0,
            mid_x_span,
            (cy - ko_bb.min[1]) + 2.0,
        )
        .map(|b| (b.max[1] - ko_bb.min[1]).max(0.0))
        .unwrap_or(0.0);
        let py = measure_half(
            cx - 0.5 * mid_x_span,
            cy,
            mid_x_span,
            (ko_bb.max[1] - cy) + 2.0,
        )
        .map(|b| (ko_bb.max[1] - b.min[1]).max(0.0))
        .unwrap_or(0.0);
        (nx, px, ny, py)
    };

    let x_pair = ov_neg_x.min(ov_pos_x);
    let y_pair = ov_neg_y.min(ov_pos_y);
    let best_opposing = x_pair.max(y_pair);
    let margin = best_opposing - req;
    let pass = margin >= -1e-4;
    let culprits = vec![site];
    let mut out = CheckOutcome {
        check_name: "retains_keepout".to_string(),
        status: if pass {
            CheckStatus::Pass
        } else {
            CheckStatus::Fail
        },
        margin,
        unit: "mm".to_string(),
        region: if pass { None } else { Some(ko_bb) },
        culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
        culprits,
        failing_tris: Vec::new(),
        message: if pass {
            format!(
                "`{solid_name}` retains `{keepout_name}` along +Z (opposing overhang {best_opposing:.2} mm >= {req:.2} mm; ±X=({ov_neg_x:.2}, {ov_pos_x:.2}), ±Y=({ov_neg_y:.2}, {ov_pos_y:.2}))"
            )
        } else {
            format!(
                "`{solid_name}` does not retain `{keepout_name}` along +Z (best opposing overhang {best_opposing:.2} mm < {req:.2} mm; ±X=({ov_neg_x:.2}, {ov_pos_x:.2}), ±Y=({ov_neg_y:.2}, {ov_pos_y:.2}))"
            )
        },
        help: if pass {
            None
        } else {
            Some(
                "add inward 45° self-supporting retaining bezel lips above the KeepOut top face on opposing walls so the device cannot fall out"
                    .to_string(),
            )
        },
    };
    apply_suppression(&mut out, prov);
    out
}

/// 8. `min_wall_thickness(mm)`: inward face-centroid raycasts against a
///    `parry3d-f64` BVH `TriMesh` (filtering out orthogonal corner hits via
///    opposing-normal alignment) supplemented by stratified 2D Z-slice erosion.
pub fn check_min_wall_thickness(
    m: &Manifold,
    min_wall: Length,
    fallback_site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let threshold = min_wall.as_mm_f64();
    let gl = m.get_mesh_gl64(0);
    let tri_sites = prov.map_mesh_triangles(&gl, fallback_site);
    let Some(trimesh) = manifold_to_trimesh(m) else {
        return CheckOutcome {
            check_name: "min_wall_thickness".to_string(),
            status: CheckStatus::Pass,
            margin: 0.0,
            unit: "mm".to_string(),
            region: None,
            culprits: vec![],
            culprit_spans: vec![],
            failing_tris: vec![],
            message: "empty geometry".to_string(),
            help: None,
        };
    };

    let num_tris = gl.tri_verts.len() / 3;
    let mut thinnest = f64::INFINITY;
    let mut failing_tris = Vec::new();
    let mut culprit_set = HashSet::new();
    let mut region: Option<Aabb3> = None;
    let eps = 1e-3;

    // Scan all triangles on typical parts (<= 2000 tris), striding only very dense meshes.
    let stride = (num_tris / 2000).max(1);
    for t in (0..num_tris).step_by(stride) {
        let Some(pts) = tri_positions(&gl, t) else {
            continue;
        };
        let (n, c) = tri_normal_and_centroid(pts);
        if n[0] == 0.0 && n[1] == 0.0 && n[2] == 0.0 {
            continue;
        }
        let origin = Vector::new(c[0] - n[0] * eps, c[1] - n[1] * eps, c[2] - n[2] * eps);
        let dir = Vector::new(-n[0], -n[1], -n[2]);
        let ray = Ray::new(origin, dir);
        if let Some(hit) = trimesh.cast_local_ray_and_get_normal(&ray, threshold * 2.5, true) {
            // Require roughly parallel/opposing hit wall (|dot| > 0.5) so grazing
            // hits against adjacent 90° walls at corners do not false-fail.
            let align = (hit.normal.x * n[0] + hit.normal.y * n[1] + hit.normal.z * n[2]).abs();
            if align < 0.5 {
                continue;
            }
            let thickness = hit.time_of_impact + eps;
            if thickness > 0.02 && thickness < thinnest {
                thinnest = thickness;
            }
            if thickness > 0.02 && thickness < threshold - 1e-3 {
                failing_tris.push(t as u32);
                culprit_set.insert(tri_sites[t]);
                check_aabb_union(&mut region, pts);
            }
        }
    }

    // Supplement with multi-height 2D Z-slice erosion checks for thin vertical webs.
    let b = Aabb3::from_manifold(m);
    let height = b.max[2] - b.min[2];
    if height > 0.2 {
        for frac in [0.15, 0.32, 0.5, 0.68, 0.85] {
            let z = b.min[2] + height * frac;
            let slice = m.slice(z);
            if !slice.is_empty() {
                let eroded = slice.offset(-0.5 * threshold);
                if eroded.is_empty() && slice.area() > 0.1 && thinnest > threshold {
                    thinnest = threshold * 0.5;
                    culprit_set.insert(fallback_site);
                    region = Some(b);
                    break;
                }
            }
        }
    }

    let measured = if thinnest.is_finite() {
        thinnest
    } else {
        threshold
    };
    let margin = measured - threshold;
    let pass = margin >= -1e-3 && failing_tris.is_empty();
    let mut culprits: Vec<CallSiteId> = culprit_set.into_iter().collect();
    culprits.sort();
    let mut out = CheckOutcome {
        check_name: "min_wall_thickness".to_string(),
        status: if pass {
            CheckStatus::Pass
        } else {
            CheckStatus::Fail
        },
        margin,
        unit: "mm".to_string(),
        region,
        culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
        culprits,
        failing_tris,
        message: if pass {
            format!("minimum wall thickness {measured:.3} mm >= {threshold:.3} mm")
        } else {
            format!("thin wall {measured:.3} mm < minimum {threshold:.3} mm")
        },
        help: if pass {
            None
        } else {
            Some("thicken the highlighted wall to at least 2 × nozzle diameter".to_string())
        },
    };
    apply_suppression(&mut out, prov);
    out
}

/// 9. `fits_bed`: verifies the part/plate dimensions fit within `printer.bed_size`.
pub fn check_fits_bed(
    m: &Manifold,
    printer: &Printer,
    fallback_site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let b = Aabb3::from_manifold(m);
    let size = b.size();
    let bed = printer.bed_size_mm();
    let mx = bed[0] - size[0];
    let my = bed[1] - size[1];
    let mz = bed[2] - size[2];
    let margin = mx.min(my).min(mz);
    let pass = margin >= -1e-6;
    let culprits = vec![fallback_site];
    let mut out = CheckOutcome {
        check_name: "fits_bed".to_string(),
        status: if pass {
            CheckStatus::Pass
        } else {
            CheckStatus::Fail
        },
        margin,
        unit: "mm".to_string(),
        region: if m.is_empty() { None } else { Some(b) },
        culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
        culprits,
        failing_tris: Vec::new(),
        message: format!(
            "plate size {:.1}×{:.1}×{:.1} mm vs {} bed {:.0}×{:.0}×{:.0} mm",
            size[0], size[1], size[2], printer.name, bed[0], bed[1], bed[2]
        ),
        help: if pass {
            None
        } else {
            Some("reduce model dimensions, split into multiple parts, or select a larger printer profile".to_string())
        },
    };
    apply_suppression(&mut out, prov);
    out
}

/// 10. `watertight`: verifies manifold kernel status and strict 2-manifold closed
///     half-edge pairing (every directed edge `(u, v)` has an exact opposite `(v, u)`).
pub fn check_watertight(
    m: &Manifold,
    fallback_site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let gl = m.get_mesh_gl64(0);
    let num_tris = gl.tri_verts.len() / 3;
    let mut edges: std::collections::HashMap<(u64, u64), i32> =
        std::collections::HashMap::with_capacity(num_tris * 3);
    for t in 0..num_tris {
        let a = gl.tri_verts[t * 3];
        let b = gl.tri_verts[t * 3 + 1];
        let c = gl.tri_verts[t * 3 + 2];
        for (u, v) in [(a, b), (b, c), (c, a)] {
            if u < v {
                *edges.entry((u, v)).or_insert(0) += 1;
            } else {
                *edges.entry((v, u)).or_insert(0) -= 1;
            }
        }
    }
    let open_or_nonmanifold = edges.values().filter(|&&cnt| cnt != 0).count();
    let status_ok = matches!(m.status(), manifold_rust::types::Error::NoError);
    let pass = status_ok && open_or_nonmanifold == 0;
    let culprits = vec![fallback_site];
    let mut out = CheckOutcome {
        check_name: "watertight".to_string(),
        status: if pass {
            CheckStatus::Pass
        } else {
            CheckStatus::Fail
        },
        margin: if pass {
            0.0
        } else {
            -(open_or_nonmanifold.max(1) as f64)
        },
        unit: "edges".to_string(),
        region: if m.is_empty() {
            None
        } else {
            Some(Aabb3::from_manifold(m))
        },
        culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
        culprits,
        failing_tris: Vec::new(),
        message: if pass {
            format!("watertight 2-manifold ({num_tris} triangles, 0 open/non-manifold edges)")
        } else {
            format!(
                "mesh not watertight: status={:?}, {open_or_nonmanifold} unpaired/non-manifold edge(s)",
                m.status()
            )
        },
        help: if pass {
            None
        } else {
            Some("avoid coplanar/tangent face contacts and ensure all 2D profiles are simple closed loops".to_string())
        },
    };
    apply_suppression(&mut out, prov);
    out
}

/// 11. `expected_shells(n)`: verifies a plate/part decomposes into exactly `expected`
///     disconnected solid shells (e.g., 2 pieces for a flat-pack ruin + floor deck).
pub fn check_expected_shells(
    m: &Manifold,
    expected: usize,
    fallback_site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let shells = m.decompose();
    let count = shells
        .iter()
        .filter(|s| signed_mesh_volume(s) > 0.0)
        .count();
    let pass = count == expected;
    let margin = -((count as isize - expected as isize).abs() as f64);
    let culprits = vec![fallback_site];
    let mut out = CheckOutcome {
        check_name: "expected_shells".to_string(),
        status: if pass {
            CheckStatus::Pass
        } else {
            CheckStatus::Fail
        },
        margin,
        unit: "shells".to_string(),
        region: if m.is_empty() {
            None
        } else {
            Some(Aabb3::from_manifold(m))
        },
        culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
        culprits,
        failing_tris: Vec::new(),
        message: if pass {
            format!("exact shell count {count} == expected {expected}")
        } else {
            format!("found {count} shell(s), expected {expected}")
        },
        help: if pass {
            None
        } else {
            Some("check for unintended detached fragments or fused flat-pack pieces".to_string())
        },
    };
    apply_suppression(&mut out, prov);
    out
}

/// 12. `no_sealed_voids(max_vol)`: detects closed internal negative-volume cavity
///     shells larger than `max_void_mm3` via union-find connected components on raw
///     mesh triangles (ported from `printcheck/mesh.py`).
pub fn check_no_sealed_voids(
    m: &Manifold,
    max_void_mm3: f64,
    fallback_site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    check_no_sealed_voids_with_allowed(m, max_void_mm3, &[], fallback_site, prov)
}

fn check_no_sealed_voids_with_allowed(
    m: &Manifold,
    max_void_mm3: f64,
    allowed_voids: &[Aabb3],
    fallback_site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let gl = m.get_mesh_gl64(0);
    let num_prop = gl.num_prop as usize;
    let num_verts = gl.vert_properties.len().checked_div(num_prop).unwrap_or(0);
    let num_tris = gl.tri_verts.len() / 3;
    let tri_sites = prov.map_mesh_triangles(&gl, fallback_site);

    let mut parent: Vec<usize> = (0..num_verts).collect();
    fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    }
    fn uf_union(parent: &mut [usize], a: usize, b: usize) {
        let ra = uf_find(parent, a);
        let rb = uf_find(parent, b);
        if ra != rb {
            parent[ra] = rb;
        }
    }

    for t in 0..num_tris {
        let a = gl.tri_verts[t * 3] as usize;
        let b = gl.tri_verts[t * 3 + 1] as usize;
        let c = gl.tri_verts[t * 3 + 2] as usize;
        if a < num_verts && b < num_verts && c < num_verts {
            uf_union(&mut parent, a, b);
            uf_union(&mut parent, b, c);
        }
    }

    let mut groups: std::collections::HashMap<usize, Vec<usize>> = std::collections::HashMap::new();
    for t in 0..num_tris {
        let a = gl.tri_verts[t * 3] as usize;
        if a < num_verts {
            let r = uf_find(&mut parent, a);
            groups.entry(r).or_default().push(t);
        }
    }

    let mut big_voids = 0usize;
    let mut whitelisted_voids = 0usize;
    let mut worst_void_vol = 0.0f64;
    let mut failing_tris = Vec::new();
    let mut culprit_set = HashSet::new();
    let mut region: Option<Aabb3> = None;

    for tris in groups.values() {
        let mut vol6 = 0.0f64;
        let mut void_box: Option<Aabb3> = None;
        for &t in tris {
            let Some(pts) = tri_positions(&gl, t) else {
                continue;
            };
            let a = pts[0];
            let b = pts[1];
            let c = pts[2];
            let cx = b[1] * c[2] - b[2] * c[1];
            let cy = b[2] * c[0] - b[0] * c[2];
            let cz = b[0] * c[1] - b[1] * c[0];
            vol6 += a[0] * cx + a[1] * cy + a[2] * cz;
            check_aabb_union(&mut void_box, pts);
        }
        let vol = vol6 / 6.0;
        if vol < -max_void_mm3 {
            // Whitelist intentional sealed pockets registered via `Plate::with_insert`.
            let is_registered_insert = void_box.is_some_and(|vb| {
                const TOL: f64 = 0.35;
                allowed_voids.iter().any(|ab| {
                    vb.min[0] >= ab.min[0] - TOL
                        && vb.max[0] <= ab.max[0] + TOL
                        && vb.min[1] >= ab.min[1] - TOL
                        && vb.max[1] <= ab.max[1] + TOL
                        && vb.min[2] >= ab.min[2] - TOL
                        && vb.max[2] <= ab.max[2] + TOL
                })
            });
            if is_registered_insert {
                whitelisted_voids += 1;
                continue;
            }
            big_voids += 1;
            let abs_v = -vol;
            if abs_v > worst_void_vol {
                worst_void_vol = abs_v;
            }
            for &t in tris {
                failing_tris.push(t as u32);
                culprit_set.insert(tri_sites[t]);
                if let Some(pts) = tri_positions(&gl, t) {
                    check_aabb_union(&mut region, pts);
                }
            }
        }
    }

    let pass = big_voids == 0;
    let margin = max_void_mm3 - worst_void_vol;
    let mut culprits: Vec<CallSiteId> = if culprit_set.is_empty() {
        vec![fallback_site]
    } else {
        culprit_set.into_iter().collect()
    };
    culprits.sort();
    let mut out = CheckOutcome {
        check_name: "no_sealed_voids".to_string(),
        status: if pass {
            CheckStatus::Pass
        } else {
            CheckStatus::Fail
        },
        margin: if pass { margin.max(0.0) } else { margin },
        unit: "mm3".to_string(),
        region,
        culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
        culprits,
        failing_tris,
        message: if pass {
            if whitelisted_voids > 0 {
                format!(
                    "no unregistered sealed internal voids > {max_void_mm3:.2} mm³ ({whitelisted_voids} registered insert cavity/cavities whitelisted)"
                )
            } else {
                format!("no sealed internal voids > {max_void_mm3:.2} mm³")
            }
        } else {
            format!(
                "found {big_voids} sealed internal void(s) up to {worst_void_vol:.2} mm³ (limit {max_void_mm3:.2} mm³)"
            )
        },
        help: if pass {
            None
        } else {
            Some("open the internal pocket to the exterior or ensure overlapping solids merge cleanly without air gaps".to_string())
        },
    };
    apply_suppression(&mut out, prov);
    out
}

/// 13. `no_hanging_tips`: O(V+F) vertex-adjacency stalactite detector catching any
///     mesh vertex above `z_thresh` that is strictly lower in Z than every adjacent
///     vertex (ported from `printcheck/mesh.py::count_hanging_tips`).
pub fn check_no_hanging_tips(
    m: &Manifold,
    printer: &Printer,
    fallback_site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let gl = m.get_mesh_gl64(0);
    let num_prop = gl.num_prop as usize;
    let num_verts = if num_prop >= 3 {
        gl.vert_properties.len() / num_prop
    } else {
        0
    };
    let num_tris = gl.tri_verts.len() / 3;
    let tri_sites = prov.map_mesh_triangles(&gl, fallback_site);
    let z_thresh = (printer.layer_h.as_mm_f64() * 3.0).max(0.5);
    let eps = 0.05;

    let mut min_nbr_z = vec![f64::INFINITY; num_verts];
    let mut vert_nz_sum = vec![0.0f64; num_verts];
    let mut vert_tri: Vec<Option<usize>> = vec![None; num_verts];

    for t in 0..num_tris {
        let idx = [
            gl.tri_verts[t * 3] as usize,
            gl.tri_verts[t * 3 + 1] as usize,
            gl.tri_verts[t * 3 + 2] as usize,
        ];
        if idx.iter().any(|&v| v >= num_verts) {
            continue;
        }
        let p0 = [
            gl.vert_properties[idx[0] * num_prop],
            gl.vert_properties[idx[0] * num_prop + 1],
            gl.vert_properties[idx[0] * num_prop + 2],
        ];
        let p1 = [
            gl.vert_properties[idx[1] * num_prop],
            gl.vert_properties[idx[1] * num_prop + 1],
            gl.vert_properties[idx[1] * num_prop + 2],
        ];
        let p2 = [
            gl.vert_properties[idx[2] * num_prop],
            gl.vert_properties[idx[2] * num_prop + 1],
            gl.vert_properties[idx[2] * num_prop + 2],
        ];
        // Area-weighted Z component of outward triangle normal (2 * signed XY area).
        let nz_2a = (p1[0] - p0[0]) * (p2[1] - p0[1]) - (p1[1] - p0[1]) * (p2[0] - p0[0]);
        let zs = [p0[2], p1[2], p2[2]];
        for (a, b) in [(0, 1), (1, 2), (2, 0)] {
            if zs[b] < min_nbr_z[idx[a]] {
                min_nbr_z[idx[a]] = zs[b];
            }
            if zs[a] < min_nbr_z[idx[b]] {
                min_nbr_z[idx[b]] = zs[a];
            }
        }
        for &v in &idx {
            vert_nz_sum[v] += nz_2a;
            if vert_tri[v].is_none() {
                vert_tri[v] = Some(t);
            }
        }
    }

    let mut hanging = 0usize;
    let mut failing_tris = Vec::new();
    let mut culprit_set = HashSet::new();
    let mut region: Option<Aabb3> = None;

    for v in 0..num_verts {
        let z = gl.vert_properties[v * num_prop + 2];
        // True downward stalactite tips have z strictly below every neighbor AND
        // downward-facing incident triangles (air underneath, not a concave valley).
        if z > z_thresh
            && min_nbr_z[v].is_finite()
            && (z + eps) < min_nbr_z[v]
            && vert_nz_sum[v] < -1e-4
        {
            hanging += 1;
            let x = gl.vert_properties[v * num_prop];
            let y = gl.vert_properties[v * num_prop + 1];
            let vb = Aabb3 {
                min: [x - 0.5, y - 0.5, z - 0.5],
                max: [x + 0.5, y + 0.5, z + 0.5],
            };
            region = Some(match region {
                Some(r) => r.union(&vb),
                None => vb,
            });
            if let Some(t) = vert_tri[v] {
                failing_tris.push(t as u32);
                culprit_set.insert(tri_sites[t]);
            }
        }
    }

    let pass = hanging == 0;
    let mut culprits: Vec<CallSiteId> = if culprit_set.is_empty() {
        vec![fallback_site]
    } else {
        culprit_set.into_iter().collect()
    };
    culprits.sort();
    let mut out = CheckOutcome {
        check_name: "no_hanging_tips".to_string(),
        status: if pass {
            CheckStatus::Pass
        } else {
            CheckStatus::Fail
        },
        margin: if pass { 0.0 } else { -(hanging as f64) },
        unit: "tips".to_string(),
        region,
        culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
        culprits,
        failing_tris,
        message: if pass {
            "0 hanging stalactite vertices above bed".to_string()
        } else {
            format!("found {hanging} downward stalactite tip vertex(es) starting in mid-air")
        },
        help: if pass {
            None
        } else {
            Some(
                "clip downward bosses/keystones or add a 45° corbel support underneath".to_string(),
            )
        },
    };
    apply_suppression(&mut out, prov);
    out
}

/// 14. `within_footprint(polygon_mm, min_margin)`: verifies every XY mesh vertex
///     stays inside a CCW convex 2D footprint polygon with at least `min_margin`
///     inward clearance (ported from `printcheck/footprint.py`).
pub fn check_within_footprint(
    m: &Manifold,
    polygon_mm: &[[f64; 2]],
    min_margin: Length,
    fallback_site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let req_mm = min_margin.as_mm_f64();
    if polygon_mm.len() < 3 || m.is_empty() {
        return CheckOutcome {
            check_name: "within_footprint".to_string(),
            status: CheckStatus::Pass,
            margin: 0.0,
            unit: "mm".to_string(),
            region: None,
            culprits: vec![fallback_site],
            culprit_spans: CheckOutcome::resolve_spans(&[fallback_site], prov),
            failing_tris: Vec::new(),
            message: "empty mesh or degenerate footprint".to_string(),
            help: None,
        };
    }

    // Ensure CCW winding so left-hand normals point inward.
    let mut area2 = 0.0f64;
    for i in 0..polygon_mm.len() {
        let a = polygon_mm[i];
        let b = polygon_mm[(i + 1) % polygon_mm.len()];
        area2 += a[0] * b[1] - b[0] * a[1];
    }
    let mut poly: Vec<[f64; 2]> = polygon_mm.to_vec();
    if area2 < 0.0 {
        poly.reverse();
    }

    let mut edges = Vec::with_capacity(poly.len());
    for i in 0..poly.len() {
        let a = poly[i];
        let b = poly[(i + 1) % poly.len()];
        let ex = b[0] - a[0];
        let ey = b[1] - a[1];
        let len = ex.hypot(ey);
        if len > 1e-9 {
            edges.push((a, [-ey / len, ex / len]));
        }
    }

    let gl = m.get_mesh_gl64(0);
    let num_prop = gl.num_prop as usize;
    let num_verts = if num_prop >= 3 {
        gl.vert_properties.len() / num_prop
    } else {
        0
    };
    let num_tris = gl.tri_verts.len() / 3;
    let tri_sites = prov.map_mesh_triangles(&gl, fallback_site);

    let mut vert_clearance = vec![f64::INFINITY; num_verts];
    let mut worst_dist = f64::INFINITY;
    let mut region: Option<Aabb3> = None;

    for v in 0..num_verts {
        let x = gl.vert_properties[v * num_prop];
        let y = gl.vert_properties[v * num_prop + 1];
        let z = gl.vert_properties[v * num_prop + 2];
        let mut d = f64::INFINITY;
        for &(a, inward) in &edges {
            let dist = (x - a[0]) * inward[0] + (y - a[1]) * inward[1];
            if dist < d {
                d = dist;
            }
        }
        vert_clearance[v] = d;
        if d < worst_dist {
            worst_dist = d;
        }
        if d < req_mm - 1e-3 {
            let vb = Aabb3 {
                min: [x - 0.5, y - 0.5, z - 0.5],
                max: [x + 0.5, y + 0.5, z + 0.5],
            };
            region = Some(match region {
                Some(r) => r.union(&vb),
                None => vb,
            });
        }
    }

    let mut failing_tris = Vec::new();
    let mut culprit_set = HashSet::new();
    for t in 0..num_tris {
        let a = gl.tri_verts[t * 3] as usize;
        let b = gl.tri_verts[t * 3 + 1] as usize;
        let c = gl.tri_verts[t * 3 + 2] as usize;
        if (a < num_verts && vert_clearance[a] < req_mm - 1e-3)
            || (b < num_verts && vert_clearance[b] < req_mm - 1e-3)
            || (c < num_verts && vert_clearance[c] < req_mm - 1e-3)
        {
            failing_tris.push(t as u32);
            culprit_set.insert(tri_sites[t]);
        }
    }

    let margin = worst_dist - req_mm;
    let pass = margin >= -1e-3;
    let mut culprits: Vec<CallSiteId> = if culprit_set.is_empty() {
        vec![fallback_site]
    } else {
        culprit_set.into_iter().collect()
    };
    culprits.sort();
    let mut out = CheckOutcome {
        check_name: "within_footprint".to_string(),
        status: if pass {
            CheckStatus::Pass
        } else {
            CheckStatus::Fail
        },
        margin,
        unit: "mm".to_string(),
        region,
        culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
        culprits,
        failing_tris,
        message: if pass {
            format!(
                "minimum footprint edge clearance {worst_dist:.2} mm >= required {req_mm:.2} mm"
            )
        } else {
            format!(
                "geometry reaches within {worst_dist:.2} mm of footprint edge (required {req_mm:.2} mm)"
            )
        },
        help: if pass {
            None
        } else {
            Some("clamp feature positions using their full rotated bounding extent, not just centers".to_string())
        },
    };
    apply_suppression(&mut out, prov);
    out
}

fn convex_hull_2d(mut pts: Vec<[f64; 2]>) -> Vec<[f64; 2]> {
    pts.sort_by(|a, b| a[0].total_cmp(&b[0]).then_with(|| a[1].total_cmp(&b[1])));
    pts.dedup_by(|a, b| (a[0] - b[0]).abs() < 1e-6 && (a[1] - b[1]).abs() < 1e-6);
    if pts.len() < 3 {
        return pts;
    }
    let cross = |o: [f64; 2], a: [f64; 2], b: [f64; 2]| -> f64 {
        (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    };
    let mut lower = Vec::new();
    for &p in &pts {
        while lower.len() >= 2 && cross(lower[lower.len() - 2], lower[lower.len() - 1], p) <= 0.0 {
            lower.pop();
        }
        lower.push(p);
    }
    let mut upper = Vec::new();
    for &p in pts.iter().rev() {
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

/// Verifies the solid's volumetric center of mass projects inside the 2D convex hull
/// of its `Z = 0` bed-contact polygon with at least `min_margin` inward distance to
/// every tipping edge.
pub fn check_tip_stability(
    manifold: &Manifold,
    min_margin: Length,
    fallback_site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let req_mm = min_margin.as_mm_f64().max(0.0);
    let bb = Aabb3::from_manifold(manifold);
    let z_min = bb.min[2];
    let culprits = vec![fallback_site];
    if manifold.volume() <= 1e-9 {
        let mut out = CheckOutcome {
            check_name: "tip_stability".to_string(),
            status: CheckStatus::Fail,
            margin: -req_mm,
            unit: "mm".to_string(),
            message: "empty or zero-volume mesh has no center of mass".to_string(),
            culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
            culprits,
            failing_tris: Vec::new(),
            region: None,
            help: Some("ensure the solid has positive volume resting on Z = 0".to_string()),
        };
        apply_suppression(&mut out, prov);
        return out;
    }
    let com = fabio_core::manifold_center_of_mass(manifold);

    let gl = manifold.get_mesh_gl64(0);
    let np = gl.num_prop as usize;
    let mut bed_pts = Vec::new();
    if np >= 3 {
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
            if a[2] <= z_min + 0.35 && b[2] <= z_min + 0.35 && c[2] <= z_min + 0.35 {
                bed_pts.push([a[0], a[1]]);
                bed_pts.push([b[0], b[1]]);
                bed_pts.push([c[0], c[1]]);
            }
        }
    }

    let hull = convex_hull_2d(bed_pts);
    if hull.len() < 3 {
        let mut out = CheckOutcome {
            check_name: "tip_stability".to_string(),
            status: CheckStatus::Fail,
            margin: -req_mm - 1.0,
            unit: "mm".to_string(),
            message: "bed contact footprint is degenerate (< 3 convex hull vertices)".to_string(),
            culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
            culprits,
            failing_tris: Vec::new(),
            region: Some(bb),
            help: Some("add a flat base, chamfered plinth, or mouse ears on Z = 0".to_string()),
        };
        apply_suppression(&mut out, prov);
        return out;
    }

    let mut min_inward = f64::INFINITY;
    for i in 0..hull.len() {
        let a = hull[i];
        let b = hull[(i + 1) % hull.len()];
        let ex = b[0] - a[0];
        let ey = b[1] - a[1];
        let elen = ex.hypot(ey);
        if elen <= 1e-9 {
            continue;
        }
        // For CCW hull, inward normal is (-ey, ex) / elen.
        let signed = ((com[0] - a[0]) * (-ey) + (com[1] - a[1]) * ex) / elen;
        if signed < min_inward {
            min_inward = signed;
        }
    }

    let margin = min_inward - req_mm;
    let passed = margin >= -1e-6;
    let mut out = CheckOutcome {
        check_name: "tip_stability".to_string(),
        status: if passed {
            CheckStatus::Pass
        } else {
            CheckStatus::Fail
        },
        margin,
        unit: "mm".to_string(),
        message: if passed {
            format!(
                "CoM projects {min_inward:.2} mm inside bed support hull (limit >= {req_mm:.2} mm)"
            )
        } else if min_inward < 0.0 {
            format!(
                "CoM overhangs {:.2} mm OUTSIDE bed support hull (part will tip over!)",
                -min_inward
            )
        } else {
            format!(
                "CoM projects only {min_inward:.2} mm inside bed support hull (required >= {req_mm:.2} mm)"
            )
        },
        culprit_spans: CheckOutcome::resolve_spans(&culprits, prov),
        culprits,
        failing_tris: Vec::new(),
        region: if passed { None } else { Some(bb) },
        help: if passed {
            None
        } else {
            Some(
                "widen the base, add mouse ears, or use Placement::AutoOrient to lower the center of mass"
                    .to_string(),
            )
        },
    };
    apply_suppression(&mut out, prov);
    out
}

/// User-written custom validator closure signature.
pub type CustomValidator<'a> = &'a dyn Fn(&BuildOutput, &Printer) -> CheckOutcome;

/// Evaluates all declared checks plus automatic `keepout_disjoint` checks in
/// `Assembly` space and returns a structured [`VerifyReport`].
pub fn verify_build(out: &BuildOutput, printer: &Printer) -> VerifyReport {
    verify_build_with_custom(out, printer, &[])
}

/// Evaluates all built-in checks plus any caller-supplied custom validators.
pub fn verify_build_with_custom(
    out: &BuildOutput,
    printer: &Printer,
    custom: &[CustomValidator<'_>],
) -> VerifyReport {
    let combined = out.plate.combined_manifold();
    let default_site = out
        .plate
        .items
        .first()
        .map(|i| i.call_site)
        .unwrap_or(CallSiteId(0));
    let mut outcomes = Vec::new();

    let floating_check_manifold = || -> std::borrow::Cow<'_, Manifold> {
        if out.plate.items.len() > 1 {
            let merged = out.plate.items[1..]
                .iter()
                .fold((*out.plate.items[0].manifold).clone(), |acc, item| {
                    acc.union(&item.manifold)
                });
            std::borrow::Cow::Owned(merged)
        } else {
            std::borrow::Cow::Borrowed(&combined)
        }
    };

    if out.checks.is_empty() {
        // Run baseline printability invariants when no explicit check! list was given.
        outcomes.push(check_watertight(&combined, default_site, &out.provenance));
        let fc = floating_check_manifold();
        outcomes.push(check_no_floating_shells(
            fc.as_ref(),
            printer,
            default_site,
            &out.provenance,
        ));
        outcomes.push(check_no_hanging_islands(
            &combined,
            printer,
            default_site,
            &out.provenance,
        ));
        outcomes.push(check_fits_bed(
            &combined,
            printer,
            default_site,
            &out.provenance,
        ));
    } else {
        for req in &out.checks {
            // Resolve the placed solid matching `req.target` when present so multi-part
            // plates check individual targets accurately instead of conflating all parts.
            let target_item = out.plate.items.iter().find(|i| i.node_id == req.target);
            let target_manifold: &Manifold = target_item
                .map(|i| i.manifold.as_ref())
                .unwrap_or(&combined);
            let target_site = target_item.map(|i| i.call_site).unwrap_or(default_site);

            let outcome = match &req.kind {
                CheckKind::SingleShell => {
                    check_single_shell(target_manifold, target_site, &out.provenance)
                }
                CheckKind::ExpectedShells(expected) => {
                    check_expected_shells(&combined, *expected, target_site, &out.provenance)
                }
                CheckKind::Watertight => {
                    check_watertight(target_manifold, target_site, &out.provenance)
                }
                CheckKind::NoFloatingShells => {
                    let fc = floating_check_manifold();
                    check_no_floating_shells(fc.as_ref(), printer, target_site, &out.provenance)
                }
                CheckKind::NoSealedVoids { max_void_mm3 } => {
                    let insert_aabbs: Vec<Aabb3> = out
                        .plate
                        .inserts
                        .iter()
                        .map(|ins| ins.cavity_aabb(printer))
                        .collect();
                    check_no_sealed_voids_with_allowed(
                        target_manifold,
                        *max_void_mm3,
                        &insert_aabbs,
                        target_site,
                        &out.provenance,
                    )
                }
                CheckKind::NoHangingTips => {
                    check_no_hanging_tips(target_manifold, printer, target_site, &out.provenance)
                }
                CheckKind::NoHangingIslands => {
                    check_no_hanging_islands(target_manifold, printer, target_site, &out.provenance)
                }
                CheckKind::MaxOverhang(deg) => {
                    check_max_overhang(target_manifold, *deg, printer, target_site, &out.provenance)
                }
                CheckKind::MinBedContact(area) => {
                    check_min_bed_contact(target_manifold, *area, target_site, &out.provenance)
                }
                CheckKind::MinWallThickness(mm) => {
                    check_min_wall_thickness(target_manifold, *mm, target_site, &out.provenance)
                }
                CheckKind::FitsBed => {
                    check_fits_bed(&combined, printer, target_site, &out.provenance)
                }
                CheckKind::WithinFootprint {
                    polygon_mm,
                    min_margin,
                } => {
                    // Footprint checks evaluate in Assembly space when declared there
                    // (e.g. tabletop game footprint), falling back to Plate geometry.
                    let asm_item = out.assembly.solids.iter().find(|s| s.node_id == req.target);
                    let (fp_m, fp_site) = if let Some(s) = asm_item {
                        (s.manifold.as_ref(), s.call_site)
                    } else {
                        (target_manifold, target_site)
                    };
                    check_within_footprint(fp_m, polygon_mm, *min_margin, fp_site, &out.provenance)
                }
                CheckKind::TipStability { min_margin } => {
                    check_tip_stability(target_manifold, *min_margin, target_site, &out.provenance)
                }
                CheckKind::VaseModeCompatible(cfg) => {
                    check_vase_mode_compatible(target_manifold, cfg, target_site, &out.provenance)
                }
                CheckKind::EmbeddedInsertsValid => {
                    check_embedded_inserts(&out.plate, printer, target_site, &out.provenance)
                }
                CheckKind::MulticolorValid => {
                    check_multicolor_plate(&out.plate, printer, target_site, &out.provenance)
                }
                CheckKind::KeepoutDisjoint => {
                    let mut worst: Option<CheckOutcome> = None;
                    for s in &out.assembly.solids {
                        for k in &out.assembly.keepouts {
                            let res = check_keepout_disjoint(
                                &s.manifold,
                                &k.manifold,
                                &s.name,
                                &k.name,
                                s.call_site,
                                &out.provenance,
                            );
                            if worst.as_ref().is_none_or(|w| res.margin < w.margin) {
                                worst = Some(res);
                            }
                        }
                    }
                    worst.unwrap_or(CheckOutcome {
                        check_name: "keepout_disjoint".to_string(),
                        status: CheckStatus::Pass,
                        margin: 0.0,
                        unit: "mm".to_string(),
                        region: None,
                        culprits: vec![],
                        culprit_spans: vec![],
                        failing_tris: vec![],
                        message: "no keepout volumes declared".to_string(),
                        help: None,
                    })
                }
                CheckKind::RetainsKeepout {
                    keepout_name,
                    min_overhang,
                } => {
                    let target_name = target_item
                        .map(|i| i.name.as_str())
                        .unwrap_or("target_solid");
                    if let Some(ko) = out
                        .assembly
                        .keepouts
                        .iter()
                        .find(|k| k.name == *keepout_name)
                    {
                        check_retains_keepout(
                            target_manifold,
                            &ko.manifold,
                            target_name,
                            &ko.name,
                            *min_overhang,
                            target_site,
                            &out.provenance,
                        )
                    } else {
                        CheckOutcome {
                            check_name: "retains_keepout".to_string(),
                            status: CheckStatus::Fail,
                            margin: -min_overhang.as_mm_f64(),
                            unit: "mm".to_string(),
                            region: None,
                            culprits: vec![target_site],
                            culprit_spans: CheckOutcome::resolve_spans(&[target_site], &out.provenance),
                            failing_tris: vec![],
                            message: format!(
                                "KeepOut `{keepout_name}` not found in assembly for retains_keepout check"
                            ),
                            help: Some("ensure the device KeepOut is added to Assembly::add_keepout with a matching .named(...)".to_string()),
                        }
                    }
                }
                CheckKind::MinPlateClearance(min) => {
                    let mut worst: Option<CheckOutcome> = None;
                    for i in 0..out.plate.items.len() {
                        for j in (i + 1)..out.plate.items.len() {
                            let a = &out.plate.items[i];
                            let b = &out.plate.items[j];
                            let mut res = check_min_clearance(
                                &a.manifold,
                                &b.manifold,
                                *min,
                                &a.name,
                                &b.name,
                                a.call_site,
                                &out.provenance,
                            );
                            res.check_name = "min_plate_clearance".to_string();
                            if worst.as_ref().is_none_or(|w| res.margin < w.margin) {
                                worst = Some(res);
                            }
                        }
                    }
                    worst.unwrap_or(CheckOutcome {
                        check_name: "min_plate_clearance".to_string(),
                        status: CheckStatus::Pass,
                        margin: min.as_mm_f64(),
                        unit: "mm".to_string(),
                        region: None,
                        culprits: vec![],
                        culprit_spans: vec![],
                        failing_tris: vec![],
                        message: "fewer than 2 parts on plate".to_string(),
                        help: None,
                    })
                }
                CheckKind::MinClearance { other, min } => {
                    let asm_pair = out
                        .assembly
                        .solids
                        .iter()
                        .find(|s| s.node_id == req.target)
                        .zip(out.assembly.solids.iter().find(|s| s.node_id == *other));
                    let plate_pair = out
                        .plate
                        .items
                        .iter()
                        .find(|s| s.node_id == req.target)
                        .zip(out.plate.items.iter().find(|s| s.node_id == *other));
                    if let Some((a, b)) = asm_pair {
                        check_min_clearance(
                            &a.manifold,
                            &b.manifold,
                            *min,
                            &a.name,
                            &b.name,
                            a.call_site,
                            &out.provenance,
                        )
                    } else if let Some((a, b)) = plate_pair {
                        check_min_clearance(
                            &a.manifold,
                            &b.manifold,
                            *min,
                            &a.name,
                            &b.name,
                            a.call_site,
                            &out.provenance,
                        )
                    } else {
                        let mut worst: Option<CheckOutcome> = None;
                        for i in 0..out.assembly.solids.len() {
                            for j in (i + 1)..out.assembly.solids.len() {
                                let a = &out.assembly.solids[i];
                                let b = &out.assembly.solids[j];
                                let res = check_min_clearance(
                                    &a.manifold,
                                    &b.manifold,
                                    *min,
                                    &a.name,
                                    &b.name,
                                    a.call_site,
                                    &out.provenance,
                                );
                                if worst.as_ref().is_none_or(|w| res.margin < w.margin) {
                                    worst = Some(res);
                                }
                            }
                        }
                        worst.unwrap_or(CheckOutcome {
                            check_name: "min_clearance".to_string(),
                            status: CheckStatus::Pass,
                            margin: min.as_mm_f64(),
                            unit: "mm".to_string(),
                            region: None,
                            culprits: vec![],
                            culprit_spans: vec![],
                            failing_tris: vec![],
                            message: "fewer than 2 assembly solids".to_string(),
                            help: None,
                        })
                    }
                }
                CheckKind::SweptClearance {
                    other,
                    target_motion,
                    other_motion,
                    steps,
                    min,
                } => {
                    let asm_pair = out
                        .assembly
                        .solids
                        .iter()
                        .find(|s| s.node_id == req.target)
                        .zip(out.assembly.solids.iter().find(|s| s.node_id == *other));
                    let plate_pair = out
                        .plate
                        .items
                        .iter()
                        .find(|s| s.node_id == req.target)
                        .zip(out.plate.items.iter().find(|s| s.node_id == *other));
                    if let Some((a, b)) = asm_pair {
                        check_swept_clearance(
                            &a.manifold,
                            &b.manifold,
                            *target_motion,
                            *other_motion,
                            *steps,
                            *min,
                            &a.name,
                            &b.name,
                            a.call_site,
                            &out.provenance,
                        )
                    } else if let Some((a, b)) = plate_pair {
                        check_swept_clearance(
                            &a.manifold,
                            &b.manifold,
                            *target_motion,
                            *other_motion,
                            *steps,
                            *min,
                            &a.name,
                            &b.name,
                            a.call_site,
                            &out.provenance,
                        )
                    } else {
                        CheckOutcome {
                            check_name: "swept_clearance".to_string(),
                            status: CheckStatus::Fail,
                            margin: -min.as_mm_f64(),
                            unit: "mm".to_string(),
                            region: None,
                            culprits: vec![target_site],
                            culprit_spans: CheckOutcome::resolve_spans(
                                &[target_site],
                                &out.provenance,
                            ),
                            failing_tris: Vec::new(),
                            message: "target or other solid not found in assembly or plate for swept_clearance".to_string(),
                            help: Some(
                                "add both solids to Assembly or Plate before checking swept_clearance"
                                    .to_string(),
                            ),
                        }
                    }
                }
            };
            outcomes.push(outcome);
        }
    }

    // Always enforce build-volume fit on non-empty plates unless already declared.
    if !combined.is_empty()
        && !out.checks.is_empty()
        && !out
            .checks
            .iter()
            .any(|c| matches!(c.kind, CheckKind::FitsBed))
    {
        outcomes.push(check_fits_bed(
            &combined,
            printer,
            default_site,
            &out.provenance,
        ));
    }

    // Always enforce KeepOut disjointness whenever Assembly contains both solids and keepouts.
    if !out
        .checks
        .iter()
        .any(|c| matches!(c.kind, CheckKind::KeepoutDisjoint))
        && !out.assembly.solids.is_empty()
        && !out.assembly.keepouts.is_empty()
    {
        for s in &out.assembly.solids {
            for k in &out.assembly.keepouts {
                outcomes.push(check_keepout_disjoint(
                    &s.manifold,
                    &k.manifold,
                    &s.name,
                    &k.name,
                    s.call_site,
                    &out.provenance,
                ));
            }
        }
    }

    // Always validate modifier volumes, per-part slicer settings, and cooling profiles
    // whenever present on the plate so broken 3MF metadata is caught early (including in DST).
    if !out.plate.modifiers.is_empty() {
        outcomes.push(check_modifier_volumes(&out.plate));
    }
    if out.plate.modifiers.iter().any(|m| !m.settings.is_empty())
        || out.plate.items.iter().any(|i| !i.settings.is_empty())
    {
        outcomes.push(check_slicer_modifier_settings(&out.plate));
    }
    if let Some(cooling) = &out.plate.cooling {
        outcomes.push(check_cooling_profile(cooling));
    }
    if let Some(vase_cfg) = &out.plate.vase_mode {
        outcomes.push(check_vase_mode_plate(&out.plate, vase_cfg));
    }
    if !out.plate.inserts.is_empty()
        && !out
            .checks
            .iter()
            .any(|c| matches!(c.kind, CheckKind::EmbeddedInsertsValid))
    {
        outcomes.push(check_embedded_inserts(
            &out.plate,
            printer,
            default_site,
            &out.provenance,
        ));
    }
    if out.plate.has_multicolor()
        && !out
            .checks
            .iter()
            .any(|c| matches!(c.kind, CheckKind::MulticolorValid))
    {
        outcomes.push(check_multicolor_plate(
            &out.plate,
            printer,
            default_site,
            &out.provenance,
        ));
    }

    for validator in custom {
        outcomes.push(validator(out, printer));
    }

    let passed = !outcomes.iter().any(|o| o.is_fail());
    let worst_margin = outcomes
        .iter()
        .min_by(|a, b| {
            a.margin
                .partial_cmp(&b.margin)
                .unwrap_or(std::cmp::Ordering::Equal)
        })
        .map(|o| (o.check_name.clone(), o.margin, o.unit.clone()));
    let warnings = out
        .warnings
        .iter()
        .map(|w| format!("{}: {}", w.code, w.message))
        .collect();
    let suppressions = out
        .suppressions
        .iter()
        .map(|s| format!("allow_check(\"{}\"): {}", s.check_name, s.reason))
        .collect();

    VerifyReport {
        passed,
        outcomes,
        warnings,
        suppressions,
        worst_margin,
    }
}

fn aabb_overlaps(a: &Aabb3, b: &Aabb3) -> bool {
    a.min[0] <= b.max[0]
        && a.max[0] >= b.min[0]
        && a.min[1] <= b.max[1]
        && a.max[1] >= b.min[1]
        && a.min[2] <= b.max[2]
        && a.max[2] >= b.min[2]
}

/// Validates that every placed 3MF modifier volume is non-empty, watertight, and
/// overlaps at least one placed part's bounding box on the plate.
pub fn check_modifier_volumes(plate: &Plate) -> CheckOutcome {
    let part_aabbs: Vec<Aabb3> = plate
        .items
        .iter()
        .map(|i| Aabb3::from_manifold(&i.manifold))
        .collect();
    let mut issues = Vec::new();

    for m in &plate.modifiers {
        if m.manifold.is_empty() {
            issues.push(format!("modifier '{}' is empty", m.name));
            continue;
        }
        if m.manifold.status() != manifold_rust::types::Error::NoError {
            issues.push(format!(
                "modifier '{}' is not a valid manifold ({:?})",
                m.name,
                m.manifold.status()
            ));
            continue;
        }
        let m_bb = Aabb3::from_manifold(&m.manifold);
        if !part_aabbs.iter().any(|p_bb| aabb_overlaps(&m_bb, p_bb)) {
            issues.push(format!(
                "modifier '{}' does not overlap any placed part on the plate",
                m.name
            ));
        }
    }

    if issues.is_empty() {
        CheckOutcome {
            check_name: "modifier_volumes_valid".to_string(),
            status: CheckStatus::Pass,
            margin: plate.modifiers.len() as f64,
            unit: "modifiers".to_string(),
            region: None,
            culprits: vec![],
            culprit_spans: vec![],
            failing_tris: vec![],
            message: format!(
                "all {} modifier volume(s) are watertight and overlap placed parts",
                plate.modifiers.len()
            ),
            help: None,
        }
    } else {
        CheckOutcome {
            check_name: "modifier_volumes_valid".to_string(),
            status: CheckStatus::Fail,
            margin: -(issues.len() as f64),
            unit: "issues".to_string(),
            region: None,
            culprits: vec![],
            culprit_spans: vec![],
            failing_tris: vec![],
            message: issues.join("; "),
            help: Some(
                "ensure modifier volumes use the same RigidTransform (or add_modifier_for_last) as the target part".to_string(),
            ),
        }
    }
}

fn validate_modifier_settings_entry(name: &str, s: &ModifierSettings, issues: &mut Vec<String>) {
    if let Some(pct) = s.sparse_infill_density_pct
        && pct > 100
    {
        issues.push(format!("{name}: sparse_infill_density_pct={pct} > 100"));
    }
    if let Some(loops) = s.wall_loops
        && loops == 0
    {
        issues.push(format!("{name}: wall_loops=0 is invalid (must be >= 1)"));
    }
    let speeds = [
        ("outer_wall_speed_mms", s.outer_wall_speed_mms),
        ("inner_wall_speed_mms", s.inner_wall_speed_mms),
        ("bridge_speed_mms", s.bridge_speed_mms),
        ("overhang_1_4_speed_mms", s.overhang_1_4_speed_mms),
        ("overhang_2_4_speed_mms", s.overhang_2_4_speed_mms),
        ("overhang_3_4_speed_mms", s.overhang_3_4_speed_mms),
        ("overhang_4_4_speed_mms", s.overhang_4_4_speed_mms),
    ];
    for (field, val) in speeds {
        if let Some(v) = val
            && (v == 0 || v > 1000)
        {
            issues.push(format!("{name}: {field}={v} out of range 1..=1000 mm/s"));
        }
    }
    if let (Some(s1), Some(s4)) = (s.overhang_1_4_speed_mms, s.overhang_4_4_speed_mms)
        && s4 > s1
    {
        issues.push(format!(
            "{name}: overhang_4_4_speed_mms ({s4}) exceeds overhang_1_4_speed_mms ({s1})"
        ));
    }
}

/// Validates all per-part and modifier-volume slicer settings on `plate`.
pub fn check_slicer_modifier_settings(plate: &Plate) -> CheckOutcome {
    let mut issues = Vec::new();
    for item in &plate.items {
        if !item.settings.is_empty() {
            validate_modifier_settings_entry(&item.name, &item.settings, &mut issues);
        }
    }
    for m in &plate.modifiers {
        if !m.settings.is_empty() {
            validate_modifier_settings_entry(&m.name, &m.settings, &mut issues);
        }
    }

    if issues.is_empty() {
        CheckOutcome {
            check_name: "slicer_modifier_settings_valid".to_string(),
            status: CheckStatus::Pass,
            margin: 1.0,
            unit: "ok".to_string(),
            region: None,
            culprits: vec![],
            culprit_spans: vec![],
            failing_tris: vec![],
            message: "all per-part and modifier slicer settings are within valid bounds"
                .to_string(),
            help: None,
        }
    } else {
        CheckOutcome {
            check_name: "slicer_modifier_settings_valid".to_string(),
            status: CheckStatus::Fail,
            margin: -(issues.len() as f64),
            unit: "issues".to_string(),
            region: None,
            culprits: vec![],
            culprit_spans: vec![],
            failing_tris: vec![],
            message: issues.join("; "),
            help: Some(
                "check ModifierSettings percentages (0..=100), wall_loops (>=1), and speeds (1..=1000 mm/s)".to_string(),
            ),
        }
    }
}

/// Validates a [`CoolingProfile`] destined for `Metadata/project_settings.config`.
pub fn check_cooling_profile(c: &CoolingProfile) -> CheckOutcome {
    let mut issues = Vec::new();
    let pcts = [
        ("fan_min_speed_pct", c.fan_min_speed_pct),
        ("fan_max_speed_pct", c.fan_max_speed_pct),
        ("overhang_fan_speed_pct", c.overhang_fan_speed_pct),
        ("overhang_fan_threshold_pct", c.overhang_fan_threshold_pct),
        (
            "additional_cooling_fan_speed_pct",
            c.additional_cooling_fan_speed_pct,
        ),
    ];
    for (field, val) in pcts {
        if let Some(v) = val
            && v > 100
        {
            issues.push(format!("{field}={v} > 100%"));
        }
    }
    if let (Some(lo), Some(hi)) = (c.fan_min_speed_pct, c.fan_max_speed_pct)
        && lo > hi
    {
        issues.push(format!(
            "fan_min_speed_pct ({lo}) > fan_max_speed_pct ({hi})"
        ));
    }
    if let Some(min_spd) = c.slow_down_min_speed_mms
        && (min_spd == 0 || min_spd > 500)
    {
        issues.push(format!(
            "slow_down_min_speed_mms={min_spd} out of range 1..=500 mm/s"
        ));
    }
    if let Some(t) = c.slow_down_layer_time_s
        && t > 300
    {
        issues.push(format!("slow_down_layer_time_s={t} > 300s"));
    }
    if let (Some(close), Some(full)) = (c.close_fan_the_first_x_layers, c.full_fan_speed_layer)
        && close > full
    {
        issues.push(format!(
            "close_fan_the_first_x_layers ({close}) > full_fan_speed_layer ({full})"
        ));
    }

    if issues.is_empty() {
        CheckOutcome {
            check_name: "cooling_profile_valid".to_string(),
            status: CheckStatus::Pass,
            margin: 1.0,
            unit: "ok".to_string(),
            region: None,
            culprits: vec![],
            culprit_spans: vec![],
            failing_tris: vec![],
            message: "CoolingProfile fan, overhang, and min-layer-time settings are valid"
                .to_string(),
            help: None,
        }
    } else {
        CheckOutcome {
            check_name: "cooling_profile_valid".to_string(),
            status: CheckStatus::Fail,
            margin: -(issues.len() as f64),
            unit: "issues".to_string(),
            region: None,
            culprits: vec![],
            culprit_spans: vec![],
            failing_tris: vec![],
            message: issues.join("; "),
            help: Some(
                "ensure fan percentages are 0..=100, fan_min <= fan_max, slow_down_min_speed >= 1, and close_fan_the_first_x_layers <= full_fan_speed_layer".to_string(),
            ),
        }
    }
}

/// Counts connected closed contour loops produced by slicing `mesh` at horizontal plane `z_plane`.
fn count_horizontal_slice_loops(vert_properties: &[f64], tri_verts: &[u64], z_plane: f64) -> usize {
    use std::collections::{HashMap, HashSet};

    // Tiny deterministic offset avoids exact-vertex degeneracy on flat mesh rings.
    let z = z_plane + 1.37e-5;
    let quant = |x: f64, y: f64| -> (i64, i64) {
        ((x * 1000.0).round() as i64, (y * 1000.0).round() as i64)
    };

    let mut adj: HashMap<(i64, i64), Vec<(i64, i64)>> = HashMap::new();
    let tri_count = tri_verts.len() / 3;
    for t in 0..tri_count {
        let i0 = tri_verts[3 * t] as usize;
        let i1 = tri_verts[3 * t + 1] as usize;
        let i2 = tri_verts[3 * t + 2] as usize;
        let p = [
            [
                vert_properties[3 * i0],
                vert_properties[3 * i0 + 1],
                vert_properties[3 * i0 + 2],
            ],
            [
                vert_properties[3 * i1],
                vert_properties[3 * i1 + 1],
                vert_properties[3 * i1 + 2],
            ],
            [
                vert_properties[3 * i2],
                vert_properties[3 * i2 + 1],
                vert_properties[3 * i2 + 2],
            ],
        ];
        let mut hits = [[0.0f64; 2]; 2];
        let mut nh = 0usize;
        for (a, b) in [(0, 1), (1, 2), (2, 0)] {
            let za = p[a][2] - z;
            let zb = p[b][2] - z;
            if (za < 0.0 && zb > 0.0) || (za > 0.0 && zb < 0.0) {
                let f = za / (za - zb);
                if nh < 2 {
                    hits[nh] = [
                        p[a][0] + f * (p[b][0] - p[a][0]),
                        p[a][1] + f * (p[b][1] - p[a][1]),
                    ];
                    nh += 1;
                }
            }
        }
        if nh == 2 {
            let qa = quant(hits[0][0], hits[0][1]);
            let qb = quant(hits[1][0], hits[1][1]);
            if qa != qb {
                adj.entry(qa).or_default().push(qb);
                adj.entry(qb).or_default().push(qa);
            }
        }
    }

    let mut visited: HashSet<(i64, i64)> = HashSet::with_capacity(adj.len());
    let mut components = 0usize;
    let mut stack = Vec::new();
    for &start in adj.keys() {
        if visited.insert(start) {
            components += 1;
            stack.push(start);
            while let Some(u) = stack.pop() {
                if let Some(nbrs) = adj.get(&u) {
                    for &v in nbrs {
                        if visited.insert(v) {
                            stack.push(v);
                        }
                    }
                }
            }
        }
    }
    components
}

/// Verifies a solid is geometrically compatible with Spiral Vase Mode
/// ("Spiralize Outer Contour"):
/// 1. Rests flat on `Z = 0` and has height above `bottom_solid_layers * layer_height`.
/// 2. Every horizontal slice above the solid base has **exactly 1 simply-connected
///    closed contour** (no split islands, handles, through-holes, or inner walls).
/// 3. All spiral-wall triangles (both outward overhangs and inward ledges below the top
///    rim) stay within `cfg.max_overhang_deg()` from vertical so the single perimeter
///    never leaves gaps or collapses.
pub fn check_vase_mode_compatible(
    manifold: &Manifold,
    cfg: &fabio_core::VaseModeConfig,
    site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let mesh = manifold.get_mesh_gl64(0);
    let bounds = Aabb3::from_manifold(manifold);
    let lh = cfg.layer_height.as_mm_f64().max(0.05);
    let base_h = cfg.bottom_solid_height_mm();
    let max_slope_deg = cfg.max_overhang_deg();
    let culprit_spans = CheckOutcome::resolve_spans(&[site], prov);

    if bounds.min[2].abs() > 0.15 {
        return CheckOutcome {
            check_name: "vase_mode_compatible".to_string(),
            status: CheckStatus::Fail,
            margin: -bounds.min[2].abs(),
            unit: "mm".to_string(),
            region: Some(bounds),
            culprits: vec![site],
            culprit_spans,
            failing_tris: vec![],
            message: format!(
                "vase base sits at z={:.3} mm (must rest flat on Z=0 for spiral vase mode)",
                bounds.min[2]
            ),
            help: Some("align the bottom of the vase to Bed::z0()".to_string()),
        };
    }

    let total_h = bounds.max[2] - bounds.min[2];
    if total_h <= base_h + 2.0 * lh {
        return CheckOutcome {
            check_name: "vase_mode_compatible".to_string(),
            status: CheckStatus::Fail,
            margin: total_h - (base_h + 2.0 * lh),
            unit: "mm".to_string(),
            region: Some(bounds),
            culprits: vec![site],
            culprit_spans,
            failing_tris: vec![],
            message: format!(
                "part height {:.2} mm is too short for {} solid bottom layers ({:.2} mm)",
                total_h, cfg.bottom_solid_layers, base_h
            ),
            help: Some("increase part height or reduce bottom_solid_layers".to_string()),
        };
    }

    // 1. Sample horizontal slices from base through top rim to guarantee single-contour topology.
    let z_lo = bounds.min[2] + (0.5 * lh).min(0.25);
    let z_hi = bounds.max[2] - 0.5 * lh;
    let slice_count = (((z_hi - z_lo) / lh).ceil() as usize).clamp(16, 80);
    for i in 0..=slice_count {
        let z_s = z_lo + (z_hi - z_lo) * (i as f64) / (slice_count as f64);
        let loops = count_horizontal_slice_loops(&mesh.vert_properties, &mesh.tri_verts, z_s);
        if loops != 1 {
            return CheckOutcome {
                check_name: "vase_mode_compatible".to_string(),
                status: CheckStatus::Fail,
                margin: -((loops as i64 - 1).abs().max(1) as f64),
                unit: "loops".to_string(),
                region: Some(Aabb3 {
                    min: [bounds.min[0], bounds.min[1], z_s - lh],
                    max: [bounds.max[0], bounds.max[1], z_s + lh],
                }),
                culprits: vec![site],
                culprit_spans,
                failing_tris: vec![],
                message: format!(
                    "slice at Z={z_s:.2} mm has {loops} contour loop(s); spiral vase mode requires exactly 1 simply-connected loop per layer"
                ),
                help: Some(
                    "remove internal cavities, through-holes, handles, or split islands (or model a solid outer volume so the slicer hollows it in vase mode)".to_string(),
                ),
            };
        }
    }

    // 2. Check single-wall slope (both outward overhangs AND inward horizontal ledges)
    //    on all wall triangles strictly between the solid bottom and the top cap.
    let z_wall_lo = bounds.min[2] + base_h.max(0.5 * lh);
    let z_wall_hi = bounds.max[2] - 1.25 * lh;
    let mut worst_slope_deg = 0.0f64;
    let mut worst_z = 0.0f64;
    let mut worst_is_ledge = false;
    let mut failing_tris = Vec::new();

    let tri_count = mesh.tri_verts.len() / 3;
    for t in 0..tri_count {
        let i0 = mesh.tri_verts[3 * t] as usize;
        let i1 = mesh.tri_verts[3 * t + 1] as usize;
        let i2 = mesh.tri_verts[3 * t + 2] as usize;
        let p0 = [
            mesh.vert_properties[3 * i0],
            mesh.vert_properties[3 * i0 + 1],
            mesh.vert_properties[3 * i0 + 2],
        ];
        let p1 = [
            mesh.vert_properties[3 * i1],
            mesh.vert_properties[3 * i1 + 1],
            mesh.vert_properties[3 * i1 + 2],
        ];
        let p2 = [
            mesh.vert_properties[3 * i2],
            mesh.vert_properties[3 * i2 + 1],
            mesh.vert_properties[3 * i2 + 2],
        ];
        let zc = (p0[2] + p1[2] + p2[2]) / 3.0;
        if zc <= z_wall_lo || zc >= z_wall_hi {
            continue;
        }
        let e1 = [p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2]];
        let e2 = [p2[0] - p0[0], p2[1] - p0[1], p2[2] - p0[2]];
        let nx = e1[1] * e2[2] - e1[2] * e2[1];
        let ny = e1[2] * e2[0] - e1[0] * e2[2];
        let nz = e1[0] * e2[1] - e1[1] * e2[0];
        let n_len = (nx * nx + ny * ny + nz * nz).sqrt();
        let area = 0.5 * n_len;
        if area < 0.02 || n_len < 1e-12 {
            continue;
        }
        let nz_u = (nz / n_len).clamp(-1.0, 1.0);
        // Angle from vertical (0° = vertical wall, 90° = flat horizontal overhang or ledge).
        let slope_deg = nz_u.abs().asin().to_degrees();
        if slope_deg > worst_slope_deg {
            worst_slope_deg = slope_deg;
            worst_z = zc;
            worst_is_ledge = nz_u > 0.0;
        }
        if slope_deg > max_slope_deg + 0.5 {
            failing_tris.push(t as u32);
        }
    }

    let margin_deg = max_slope_deg - worst_slope_deg;
    if !failing_tris.is_empty() {
        let kind = if worst_is_ledge {
            "inward horizontal shoulder/ledge (leaves an open gap when top_solid_layers=0)"
        } else {
            "outward single-wall overhang"
        };
        return CheckOutcome {
            check_name: "vase_mode_compatible".to_string(),
            status: CheckStatus::Fail,
            margin: margin_deg,
            unit: "deg".to_string(),
            region: Some(Aabb3 {
                min: [bounds.min[0], bounds.min[1], worst_z - lh],
                max: [bounds.max[0], bounds.max[1], worst_z + lh],
            }),
            culprits: vec![site],
            culprit_spans,
            failing_tris,
            message: format!(
                "worst {kind} is {worst_slope_deg:.1}° at Z={worst_z:.2} mm (limit {max_slope_deg:.1}° for {:.2} mm wall / {:.2} mm layer height)",
                cfg.outer_wall_line_width.as_mm_f64(),
                lh
            ),
            help: Some(
                "soften the wall slope, increase outer_wall_line_width, or reduce layer_height"
                    .to_string(),
            ),
        };
    }

    CheckOutcome {
        check_name: "vase_mode_compatible".to_string(),
        status: CheckStatus::Pass,
        margin: margin_deg,
        unit: "deg".to_string(),
        region: Some(bounds),
        culprits: vec![site],
        culprit_spans,
        failing_tris: vec![],
        message: format!(
            "vase-mode OK ({} slices verified single-contour, max wall slope {worst_slope_deg:.1}° <= {max_slope_deg:.1}°)",
            slice_count + 1
        ),
        help: None,
    }
}

/// Validates plate-level [`VaseModeConfig`] constraints automatically when
/// `Plate::vase_mode` is enabled.
pub fn check_vase_mode_plate(plate: &Plate, cfg: &fabio_core::VaseModeConfig) -> CheckOutcome {
    let mut issues = Vec::new();
    if plate.items.len() != 1 {
        issues.push(format!(
            "spiral vase mode requires exactly 1 part on the plate, found {}",
            plate.items.len()
        ));
    }
    if !plate.modifiers.is_empty() {
        issues.push(format!(
            "spiral vase mode does not support modifier volumes (found {})",
            plate.modifiers.len()
        ));
    }
    if cfg.bottom_solid_layers == 0 || cfg.bottom_solid_layers > 20 {
        issues.push(format!(
            "bottom_solid_layers={} out of range 1..=20",
            cfg.bottom_solid_layers
        ));
    }
    let lh = cfg.layer_height.as_mm_f64();
    if !(0.05..=1.0).contains(&lh) {
        issues.push(format!(
            "layer_height={lh:.3} mm out of range 0.05..=1.0 mm"
        ));
    }
    let lw = cfg.outer_wall_line_width.as_mm_f64();
    if !(0.25..=2.0).contains(&lw) {
        issues.push(format!(
            "outer_wall_line_width={lw:.3} mm out of range 0.25..=2.0 mm"
        ));
    }

    if issues.is_empty() {
        CheckOutcome {
            check_name: "vase_mode_plate_valid".to_string(),
            status: CheckStatus::Pass,
            margin: 1.0,
            unit: "ok".to_string(),
            region: None,
            culprits: vec![],
            culprit_spans: vec![],
            failing_tris: vec![],
            message: format!(
                "VaseModeConfig valid (1 part, {} bottom layers, {:.2} mm wall, {:.2} mm layer height)",
                cfg.bottom_solid_layers, lw, lh
            ),
            help: None,
        }
    } else {
        CheckOutcome {
            check_name: "vase_mode_plate_valid".to_string(),
            status: CheckStatus::Fail,
            margin: -(issues.len() as f64),
            unit: "issues".to_string(),
            region: None,
            culprits: vec![],
            culprit_spans: vec![],
            failing_tris: vec![],
            message: issues.join("; "),
            help: Some(
                "place exactly 1 part on a vase-mode plate with no modifier volumes and valid layer/wall dimensions".to_string(),
            ),
        }
    }
}

/// Validates all [`EmbeddedInsert`](fabio_core::EmbeddedInsert) pockets registered on `plate`:
/// 1. Layer-snapped pause height with `>= 1` layer nozzle clearance above the hardware.
/// 2. Solid floor (`>= 2` layers) beneath the pocket and solid bridging roof (`>= 2` layers) above.
/// 3. Pocket cavity actually subtracted from the part (no solid plastic obstructing the pocket).
/// 4. Bridge span across the pocket stays within `printer.max_bridge`.
/// 5. Open-top drop-in access at `Z <= pause_z` verified via a vertical `Prismatic` swept clearance
///    lowering the physical hardware solid straight down into the pocket.
/// 6. External magnetic reachability: plastic skin thickness `<= max_skin` and analytical N52 axial
///    magnetic flux $B(z) \ge \text{min\_flux\_mt}$ at `face_distance + external_gap`.
pub fn check_embedded_inserts(
    plate: &Plate,
    printer: &Printer,
    fallback_site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let culprit_spans = CheckOutcome::resolve_spans(&[fallback_site], prov);
    if plate.inserts.is_empty() {
        return CheckOutcome {
            check_name: "embedded_inserts_valid".to_string(),
            status: CheckStatus::Pass,
            margin: 0.0,
            unit: "mm".to_string(),
            region: None,
            culprits: vec![fallback_site],
            culprit_spans,
            failing_tris: vec![],
            message: "no embedded inserts registered on plate".to_string(),
            help: None,
        };
    }

    let combined = plate.combined_manifold();
    if combined.is_empty() {
        return CheckOutcome {
            check_name: "embedded_inserts_valid".to_string(),
            status: CheckStatus::Fail,
            margin: -1.0,
            unit: "mm".to_string(),
            region: None,
            culprits: vec![fallback_site],
            culprit_spans,
            failing_tris: vec![],
            message: "plate has embedded inserts registered but no placed geometry".to_string(),
            help: Some(
                "place at least one solid containing the subtracted insert cavity".to_string(),
            ),
        };
    }

    let bounds = Aabb3::from_manifold(&combined);
    let lh = printer.layer_h.as_mm_f64().max(0.05);
    let min_skin_mm = 2.0 * lh;
    let max_bridge_mm = printer.max_bridge.as_mm_f64();

    let mut issues: Vec<String> = Vec::new();
    let mut worst_margin = f64::INFINITY;
    let mut worst_region: Option<Aabb3> = None;
    let mut summaries: Vec<String> = Vec::new();

    for ins in &plate.inserts {
        let floor_z = ins.floor_z.as_mm_f64();
        let insert_h = ins.kind.height().as_mm_f64();
        let pause_z = ins.pause_z(printer).as_mm_f64();
        let headroom = pause_z - (floor_z + insert_h);
        let span_mm = ins.cavity_span_mm();
        let cav_bb = ins.cavity_aabb(printer);
        let [cx, cy] = ins.center_xy_mm;

        let mut ins_ok = true;

        // 1. Nozzle Z clearance above seated insert.
        let headroom_margin = headroom - lh;
        if headroom_margin < -1e-4 {
            ins_ok = false;
            worst_margin = worst_margin.min(headroom_margin);
            worst_region = Some(cav_bb);
            issues.push(format!(
                "{}: nozzle clearance {:.2} mm < 1 layer ({lh:.2} mm)",
                ins.label, headroom
            ));
        } else {
            worst_margin = worst_margin.min(headroom_margin);
        }

        // 2. Bridge span across pocket roof.
        // Thin flat NFC inlays (<= 0.5 mm thick with <= 0.35 mm headroom) directly support
        // the bridging roof across their flat surface, allowing up to 35 mm diameter inlays.
        let effective_max_bridge = match ins.kind {
            InsertKind::NfcTag { height, .. } if height.as_mm_f64() <= 0.55 && headroom <= 0.35 => {
                max_bridge_mm.max(35.0)
            }
            _ => max_bridge_mm,
        };
        let bridge_margin = effective_max_bridge - span_mm;
        if bridge_margin < -1e-4 {
            ins_ok = false;
            worst_margin = worst_margin.min(bridge_margin);
            worst_region = Some(cav_bb);
            issues.push(format!(
                "{}: pocket bridge span {span_mm:.2} mm exceeds max_bridge ({effective_max_bridge:.2} mm)",
                ins.label
            ));
        } else {
            worst_margin = worst_margin.min(bridge_margin);
        }

        // 2b. NFC RF metal-detuning clearance: keep 13.56 MHz NFC antennas at least 5 mm clear
        // of metallic magnets or steel ballast on the same plate.
        if let InsertKind::NfcTag { diameter, .. } = ins.kind {
            let nfc_r = diameter.to_radius().as_mm_f64();
            for other in &plate.inserts {
                let metal_r = match other.kind {
                    InsertKind::DiscMagnet { diameter: d, .. }
                    | InsertKind::Ballast { diameter: d, .. } => d.to_radius().as_mm_f64(),
                    _ => continue,
                };
                let dx = cx - other.center_xy_mm[0];
                let dy = cy - other.center_xy_mm[1];
                let edge_gap = (dx * dx + dy * dy).sqrt() - (nfc_r + metal_r);
                let rf_margin = edge_gap - 5.0;
                if rf_margin < -1e-4 {
                    ins_ok = false;
                    worst_margin = worst_margin.min(rf_margin);
                    worst_region = Some(cav_bb);
                    issues.push(format!(
                        "{}: NFC tag is only {edge_gap:.2} mm from metallic insert '{}' (require >= 5.0 mm RF clearance to prevent 13.56 MHz detuning)",
                        ins.label, other.label
                    ));
                } else {
                    worst_margin = worst_margin.min(rf_margin);
                }
            }
        }

        // 3. Vertical probe column at (cx, cy) to measure exact floor skin, roof skin, and cavity openness.
        let probe_w = 0.6;
        let probe_h = (bounds.max[2] - bounds.min[2]) + 4.0;
        let probe = Manifold::cube(Vec3::new(probe_w, probe_w, probe_h), false).translate(
            Vec3::new(cx - 0.5 * probe_w, cy - 0.5 * probe_w, bounds.min[2] - 2.0),
        );
        let col = combined.intersection(&probe);
        let mut cavity_blocked = false;
        let mut floor_seg: Option<(f64, f64)> = None;
        let mut roof_seg: Option<(f64, f64)> = None;

        for piece in col.decompose() {
            let pb = Aabb3::from_manifold(&piece);
            if pb.max[2] <= floor_z + 0.05 {
                // Solid segment below pocket floor; keep the segment closest to floor_z.
                if floor_seg.is_none_or(|(_, hi)| pb.max[2] > hi) {
                    floor_seg = Some((pb.min[2], pb.max[2]));
                }
            } else if pb.min[2] >= pause_z - 0.05 {
                // Solid segment above pocket roof; keep the segment closest to pause_z.
                if roof_seg.is_none_or(|(lo, _)| pb.min[2] < lo) {
                    roof_seg = Some((pb.min[2], pb.max[2]));
                }
            } else if pb.max[2] > floor_z + 0.05 && pb.min[2] < pause_z - 0.05 {
                cavity_blocked = true;
            }
        }

        if cavity_blocked {
            ins_ok = false;
            worst_margin = worst_margin.min(-1.0);
            worst_region = Some(cav_bb);
            issues.push(format!(
                "{}: solid material detected inside pocket Z=[{floor_z:.2}, {pause_z:.2}] mm (did you subtract insert.cavity_void(printer)?)",
                ins.label
            ));
        }

        let (floor_skin_mm, floor_bot_z) = match floor_seg {
            Some((lo, hi)) => ((hi - lo).max(0.0), lo),
            None => (0.0, 0.0),
        };
        let (roof_skin_mm, roof_top_z) = match roof_seg {
            Some((lo, hi)) => ((hi - lo).max(0.0), hi),
            None => (0.0, pause_z),
        };

        let floor_margin = floor_skin_mm - min_skin_mm;
        if floor_margin < -0.02 {
            ins_ok = false;
            worst_margin = worst_margin.min(floor_margin);
            worst_region = Some(cav_bb);
            issues.push(format!(
                "{}: bottom floor skin {floor_skin_mm:.2} mm < 2 layers ({min_skin_mm:.2} mm)",
                ins.label
            ));
        } else {
            worst_margin = worst_margin.min(floor_margin);
        }

        let roof_margin = roof_skin_mm - min_skin_mm;
        if roof_margin < -0.02 {
            ins_ok = false;
            worst_margin = worst_margin.min(roof_margin);
            worst_region = Some(cav_bb);
            issues.push(format!(
                "{}: top bridging roof {roof_skin_mm:.2} mm < 2 layers ({min_skin_mm:.2} mm)",
                ins.label
            ));
        } else {
            worst_margin = worst_margin.min(roof_margin);
        }

        // 4. Open-top drop-in access at Z <= pause_z via vertical prismatic swept clearance.
        let half_h = (pause_z - 0.02) - (bounds.min[2] - 2.0);
        if half_h > 0.1 {
            let half_space = Manifold::cube(
                Vec3::new(
                    (bounds.max[0] - bounds.min[0]) + 4.0,
                    (bounds.max[1] - bounds.min[1]) + 4.0,
                    half_h,
                ),
                false,
            )
            .translate(Vec3::new(
                bounds.min[0] - 2.0,
                bounds.min[1] - 2.0,
                bounds.min[2] - 2.0,
            ));
            let printed_at_pause = combined.intersection(&half_space);
            let hw = ins.hardware_manifold();
            let drop_in = check_swept_clearance(
                &printed_at_pause,
                &hw,
                None,
                Some(JointMotion::Prismatic {
                    axis: [0.0, 0.0, 1.0],
                    start_mm: 0.05,
                    end_mm: (pause_z - floor_z) + 12.0,
                }),
                12,
                0.03.mm(),
                "printed_at_pause",
                &ins.label,
                fallback_site,
                prov,
            );
            if drop_in.is_fail() {
                ins_ok = false;
                worst_margin = worst_margin.min(drop_in.margin);
                worst_region = Some(cav_bb);
                issues.push(format!(
                    "{}: drop-in path at pause Z={pause_z:.2} mm is obstructed ({})",
                    ins.label, drop_in.message
                ));
            }
        }

        // 5. External magnetic reachability: max_skin and analytical N52 axial flux B(z).
        let bottom_dist_mm = (floor_z - floor_bot_z).max(0.0);
        let top_dist_mm = (roof_top_z - (floor_z + insert_h)).max(0.0);
        let (active_skin_mm, active_flux_dist_mm) = match ins.active_face {
            InsertReachFace::Bottom => (floor_skin_mm, bottom_dist_mm),
            InsertReachFace::Top => (roof_skin_mm, top_dist_mm),
            InsertReachFace::NearestExterior => {
                if bottom_dist_mm <= top_dist_mm {
                    (floor_skin_mm, bottom_dist_mm)
                } else {
                    (roof_skin_mm, top_dist_mm)
                }
            }
        };

        if let Some(max_skin) = ins.max_skin {
            let skin_margin = max_skin.as_mm_f64() - active_skin_mm;
            if skin_margin < -0.02 {
                ins_ok = false;
                worst_margin = worst_margin.min(skin_margin);
                worst_region = Some(cav_bb);
                issues.push(format!(
                    "{}: active-face skin {active_skin_mm:.2} mm exceeds max_skin ({:.2} mm)",
                    ins.label,
                    max_skin.as_mm_f64()
                ));
            } else {
                worst_margin = worst_margin.min(skin_margin);
            }
        }

        let flux_note = if let Some(min_flux) = ins.min_flux_mt {
            let total_dist = active_flux_dist_mm + ins.external_gap.as_mm_f64();
            let flux_mt = ins.axial_flux_mt(total_dist).unwrap_or(0.0);
            if flux_mt < min_flux {
                ins_ok = false;
                worst_margin = worst_margin.min(flux_mt - min_flux);
                worst_region = Some(cav_bb);
                issues.push(format!(
                    "{}: axial flux {flux_mt:.1} mT at {total_dist:.2} mm (skin {active_flux_dist_mm:.2} + gap {:.2} mm) < required {min_flux:.1} mT",
                    ins.label,
                    ins.external_gap.as_mm_f64()
                ));
            }
            format!(", B={flux_mt:.1} mT @ {total_dist:.2} mm")
        } else {
            String::new()
        };

        if ins_ok {
            summaries.push(format!(
                "{} @ Z={pause_z:.2} mm (floor={floor_skin_mm:.2}, roof={roof_skin_mm:.2} mm{flux_note})",
                ins.label
            ));
        }
    }

    if !worst_margin.is_finite() {
        worst_margin = 0.0;
    }

    if issues.is_empty() {
        let pauses = plate.coalesced_pauses(printer);
        CheckOutcome {
            check_name: "embedded_inserts_valid".to_string(),
            status: CheckStatus::Pass,
            margin: worst_margin.max(0.0),
            unit: "mm".to_string(),
            region: None,
            culprits: vec![fallback_site],
            culprit_spans,
            failing_tris: vec![],
            message: format!(
                "{} embedded insert(s) valid across {} pause layer(s): {}",
                plate.inserts.len(),
                pauses.len(),
                summaries.join("; ")
            ),
            help: None,
        }
    } else {
        CheckOutcome {
            check_name: "embedded_inserts_valid".to_string(),
            status: CheckStatus::Fail,
            margin: worst_margin.min(-0.01),
            unit: "mm".to_string(),
            region: worst_region,
            culprits: vec![fallback_site],
            culprit_spans,
            failing_tris: vec![],
            message: issues.join("; "),
            help: Some(
                "subtract insert.cavity_void(printer), ensure >=2 layers of floor & roof, keep drop-in path open at Z <= pause_z, and keep active magnetic skin thin enough to meet min_flux_mt".to_string(),
            ),
        }
    }
}

/// Validates multi-color filament configuration on `plate`:
/// 1. Every assigned [`Filament`](fabio_core::Filament) slot is in `1..=16` and slot colors are consistent.
/// 2. Distinct-filament volumes on the same plate do not interpenetrate (`overlap <= 0.10 mm³`;
///    use [`flush_inlay`](fabio_core::flush_inlay) to carve flush multi-color inlays cleanly).
/// 3. Filament-tagged volumes are at least `2 * layer_h` thick along Z to prevent bleed-through.
/// 4. Every [`ColorChange`](fabio_core::ColorChange) sits strictly within `(0, plate_max_z)` with no
///    duplicate swaps at the same snapped layer height.
pub fn check_multicolor_plate(
    plate: &Plate,
    printer: &Printer,
    fallback_site: CallSiteId,
    prov: &ProvenanceTable,
) -> CheckOutcome {
    let culprit_spans = CheckOutcome::resolve_spans(&[fallback_site], prov);
    if !plate.has_multicolor() {
        return CheckOutcome {
            check_name: "multicolor_valid".to_string(),
            status: CheckStatus::Pass,
            margin: 0.0,
            unit: "mm".to_string(),
            region: None,
            culprits: vec![fallback_site],
            culprit_spans,
            failing_tris: vec![],
            message: "no multi-color filaments or color changes configured".to_string(),
            help: None,
        };
    }

    let lh = printer.layer_h.as_mm_f64().max(0.05);
    let min_inlay_z = 2.0 * lh;
    let plate_bounds = plate.bounds();
    let plate_max_z = plate_bounds.max[2];

    let mut issues: Vec<String> = Vec::new();
    let mut worst_margin = f64::INFINITY;
    let mut worst_region: Option<Aabb3> = None;
    let mut slot_rgb: std::collections::HashMap<u8, ([u8; 3], String)> =
        std::collections::HashMap::new();

    // 1. Validate slots, color consistency, and minimum inlay Z thickness per shell.
    let mut item_aabbs: Vec<Aabb3> = Vec::with_capacity(plate.items.len());
    for item in &plate.items {
        let bb = Aabb3::from_manifold(&item.manifold);
        item_aabbs.push(bb);
        if let Some(f) = &item.filament {
            if !(1..=16).contains(&f.slot) {
                worst_margin = worst_margin.min(-1.0);
                worst_region = Some(bb);
                issues.push(format!(
                    "{}: filament slot {} out of range 1..=16",
                    item.name, f.slot
                ));
            } else if let Some((prev_rgb, prev_name)) = slot_rgb.get(&f.slot) {
                if *prev_rgb != f.rgb {
                    worst_margin = worst_margin.min(-1.0);
                    worst_region = Some(bb);
                    issues.push(format!(
                        "{}: filament slot {} color {} conflicts with '{}' (#{:02X}{:02X}{:02X})",
                        item.name,
                        f.slot,
                        f.hex(),
                        prev_name,
                        prev_rgb[0],
                        prev_rgb[1],
                        prev_rgb[2]
                    ));
                }
            } else {
                slot_rgb.insert(f.slot, (f.rgb, f.name.clone()));
            }

            let shells = item.manifold.decompose();
            let positive_shells: Vec<_> = shells.into_iter().filter(|s| s.volume() > 0.0).collect();
            let shell_bbs: Vec<Aabb3> = if positive_shells.is_empty() {
                vec![bb]
            } else {
                positive_shells.iter().map(Aabb3::from_manifold).collect()
            };
            for (shell_idx, sbb) in shell_bbs.iter().enumerate() {
                let h_z = sbb.max[2] - sbb.min[2];
                let z_margin = h_z - min_inlay_z;
                if z_margin < -0.01 {
                    worst_margin = worst_margin.min(z_margin);
                    worst_region = Some(*sbb);
                    if shell_bbs.len() > 1 {
                        issues.push(format!(
                            "{} (shell {}): multi-color thickness {h_z:.2} mm < 2 layers ({min_inlay_z:.2} mm; risk of color bleed-through)",
                            item.name,
                            shell_idx + 1
                        ));
                    } else {
                        issues.push(format!(
                            "{}: multi-color thickness {h_z:.2} mm < 2 layers ({min_inlay_z:.2} mm; risk of color bleed-through)",
                            item.name
                        ));
                    }
                } else {
                    worst_margin = worst_margin.min(z_margin);
                }
            }
        }
    }

    // 2. Check pairwise non-interpenetration between distinct-filament items
    // (treating untagged items as default slot 1).
    for i in 0..plate.items.len() {
        let slot_i = plate.items[i]
            .filament
            .as_ref()
            .map(|f| f.slot)
            .unwrap_or(1);
        for j in (i + 1)..plate.items.len() {
            let slot_j = plate.items[j]
                .filament
                .as_ref()
                .map(|f| f.slot)
                .unwrap_or(1);
            if slot_i == slot_j || !aabb_overlaps(&item_aabbs[i], &item_aabbs[j]) {
                continue;
            }
            let inter = plate.items[i]
                .manifold
                .intersection(&plate.items[j].manifold);
            let overlap_vol = inter.volume();
            if overlap_vol > 0.10 {
                worst_margin = worst_margin.min(-overlap_vol);
                worst_region = Some(Aabb3::from_manifold(&inter));
                issues.push(format!(
                    "'{}' (slot {slot_i}) overlaps '{}' (slot {slot_j}) by {overlap_vol:.2} mm³",
                    plate.items[i].name, plate.items[j].name
                ));
            }
        }
    }

    // 3. Validate single-extruder M600 layer color changes.
    let layer_h_mm = printer.layer_h.as_mm_f64().max(0.05);
    let pause_z_ums: std::collections::HashSet<i64> = plate
        .coalesced_pauses(printer)
        .iter()
        .map(|p| (p.print_z_mm * 1000.0).round() as i64)
        .collect();
    let mut seen_swap_z: std::collections::HashSet<i64> = std::collections::HashSet::new();
    for cc in &plate.color_changes {
        if !(1..=16).contains(&cc.filament.slot) {
            worst_margin = worst_margin.min(-1.0);
            issues.push(format!(
                "color_change '{}': filament slot {} out of range 1..=16",
                cc.filament.name, cc.filament.slot
            ));
        } else if let Some((prev_rgb, prev_name)) = slot_rgb.get(&cc.filament.slot) {
            if *prev_rgb != cc.filament.rgb {
                worst_margin = worst_margin.min(-1.0);
                issues.push(format!(
                    "color_change '{}': filament slot {} color {} conflicts with '{}' (#{:02X}{:02X}{:02X})",
                    cc.filament.name,
                    cc.filament.slot,
                    cc.filament.hex(),
                    prev_name,
                    prev_rgb[0],
                    prev_rgb[1],
                    prev_rgb[2]
                ));
            }
        } else {
            slot_rgb.insert(
                cc.filament.slot,
                (cc.filament.rgb, cc.filament.name.clone()),
            );
        }
        let z_mm = cc.z.as_mm_f64();
        let snapped = cc.snapped_z(printer);
        let snapped_mm = snapped.as_mm_f64();
        if z_mm <= 0.0
            || snapped_mm <= 0.0
            || (plate_max_z > 0.0
                && (z_mm >= plate_max_z - 0.01 || snapped_mm >= plate_max_z - 0.01))
        {
            worst_margin = worst_margin.min(-1.0);
            issues.push(format!(
                "color_change '{}' at Z={z_mm:.2} mm (snapped {snapped_mm:.2} mm) is outside printable height (0.00..{plate_max_z:.2} mm)",
                cc.filament.name
            ));
        }
        if !seen_swap_z.insert(snapped.um()) {
            worst_margin = worst_margin.min(-1.0);
            issues.push(format!(
                "duplicate color_change at snapped Z={snapped_mm:.2} mm"
            ));
        }
        // Reject color swaps that land on the same PrusaSlicer print_z layer as an
        // embedded-insert M601 pause (PrusaSlicer only supports one custom event per layer).
        let swap_print_z_um = ((snapped_mm + layer_h_mm) * 1000.0).round() as i64;
        if pause_z_ums.contains(&swap_print_z_um) || pause_z_ums.contains(&snapped.um()) {
            worst_margin = worst_margin.min(-1.0);
            issues.push(format!(
                "color_change '{}' at snapped Z={snapped_mm:.2} mm collides with an embedded-insert pause layer",
                cc.filament.name
            ));
        }
    }

    if !worst_margin.is_finite() {
        worst_margin = 0.0;
    }

    if issues.is_empty() {
        let palette = plate.filament_palette();
        let names: Vec<String> = palette
            .iter()
            .map(|f| format!("T{} {} ({})", f.slot, f.name, f.hex()))
            .collect();
        CheckOutcome {
            check_name: "multicolor_valid".to_string(),
            status: CheckStatus::Pass,
            margin: worst_margin.max(0.0),
            unit: "mm".to_string(),
            region: None,
            culprits: vec![fallback_site],
            culprit_spans,
            failing_tris: vec![],
            message: format!(
                "multi-color plate valid ({} filament(s): {}; {} M600 swap(s))",
                palette.len(),
                names.join(", "),
                plate.color_changes.len()
            ),
            help: None,
        }
    } else {
        CheckOutcome {
            check_name: "multicolor_valid".to_string(),
            status: CheckStatus::Fail,
            margin: worst_margin.min(-0.01),
            unit: "mm".to_string(),
            region: worst_region,
            culprits: vec![fallback_site],
            culprit_spans,
            failing_tris: vec![],
            message: issues.join("; "),
            help: Some(
                "use flush_inlay(base, inlay) for non-overlapping multi-color volumes, keep inlays >= 2 layers thick, and keep slots in 1..=16".to_string(),
            ),
        }
    }
}
