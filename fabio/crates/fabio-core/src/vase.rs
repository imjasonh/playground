//! Parametric Spiral Vase Mode geometry primitives and lofting helpers.
//!
//! All solids produced here are watertight, simply-connected closed volumes resting
//! flat on `Z = 0` so slicers in Spiral Vase Mode ("Spiralize Outer Contour") can
//! print them as a solid bottom base followed by one continuous helical perimeter.

use std::f64::consts::{PI, TAU};

use serde::{Deserialize, Serialize};

use crate::geometry::{Shape, Solid};
use crate::units::{Angle, Length, Radius, UnitExt};

/// Builds a watertight closed solid resting on `Z = 0` from a continuous radial
/// surface `r(theta, z_frac)` where `theta ∈ [0, 2π)` and `z_frac ∈ [0, 1]`.
///
/// The bottom (`z = 0`) and top (`z = height`) are closed with fan caps so the solid
/// is a valid 2-manifold ready for Spiral Vase Mode slicing.
#[track_caller]
pub fn loft_radial<F>(height: Length, z_steps: usize, theta_steps: usize, radius_fn: F) -> Solid
where
    F: Fn(f64, f64) -> Length,
{
    let h = height.as_mm_f64().max(1.0);
    let nz = z_steps.max(4);
    let nt = theta_steps.max(16);

    let mut rings: Vec<(Length, Vec<[f64; 2]>)> = Vec::with_capacity(nz + 1);
    for iz in 0..=nz {
        let zf = (iz as f64) / (nz as f64);
        let z = Length::from_mm_f64(zf * h);
        let mut ring = Vec::with_capacity(nt);
        for it in 0..nt {
            let theta = TAU * (it as f64) / (nt as f64);
            let r = radius_fn(theta, zf).as_mm_f64().max(0.5);
            ring.push([r * theta.cos(), r * theta.sin()]);
        }
        rings.push((z, ring));
    }

    loft_sections(&rings).expect("loft_radial always builds >=2 valid CCW rings")
}

/// Resamples a closed 2D polygon ring uniformly by arc length to `target_pts` points,
/// ensuring counter-clockwise winding.
fn resample_ring_ccw(ring: &[[f64; 2]], target_pts: usize) -> Result<Vec<[f64; 2]>, String> {
    if ring.len() < 3 {
        return Err(format!(
            "loft section must have at least 3 vertices, got {}",
            ring.len()
        ));
    }
    // Compute signed area to normalize winding to CCW.
    let mut area2 = 0.0f64;
    for i in 0..ring.len() {
        let a = ring[i];
        let b = ring[(i + 1) % ring.len()];
        area2 += a[0] * b[1] - b[0] * a[1];
    }
    if area2.abs() < 1e-8 {
        return Err("loft section has near-zero area".to_string());
    }
    let ordered: Vec<[f64; 2]> = if area2 < 0.0 {
        ring.iter().rev().copied().collect()
    } else {
        ring.to_vec()
    };

    let n = ordered.len();
    let mut cum = Vec::with_capacity(n + 1);
    cum.push(0.0f64);
    for i in 0..n {
        let a = ordered[i];
        let b = ordered[(i + 1) % n];
        let d = ((b[0] - a[0]).powi(2) + (b[1] - a[1]).powi(2)).sqrt();
        cum.push(cum[i] + d);
    }
    let perim = *cum.last().unwrap_or(&0.0);
    if perim < 1e-6 {
        return Err("loft section perimeter is near zero".to_string());
    }

    let mut out = Vec::with_capacity(target_pts);
    let mut seg = 0usize;
    for k in 0..target_pts {
        let s = perim * (k as f64) / (target_pts as f64);
        while seg + 1 < n && cum[seg + 1] < s {
            seg += 1;
        }
        let seg_len = (cum[seg + 1] - cum[seg]).max(1e-12);
        let t = ((s - cum[seg]) / seg_len).clamp(0.0, 1.0);
        let a = ordered[seg];
        let b = ordered[(seg + 1) % n];
        out.push([a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1])]);
    }
    Ok(out)
}

/// Rotates `ring` cyclically to minimize sum-of-squared distances to `prev`.
fn align_ring_min_twist(prev: &[[f64; 2]], ring: &[[f64; 2]]) -> Vec<[f64; 2]> {
    let n = ring.len();
    let mut best_shift = 0usize;
    let mut best_cost = f64::INFINITY;
    for shift in 0..n {
        let mut cost = 0.0;
        for i in 0..n {
            let a = prev[i];
            let b = ring[(i + shift) % n];
            let dx = b[0] - a[0];
            let dy = b[1] - a[1];
            cost += dx * dx + dy * dy;
        }
        if cost < best_cost {
            best_cost = cost;
            best_shift = shift;
        }
    }
    (0..n).map(|i| ring[(i + best_shift) % n]).collect()
}

/// Lofts an ordered stack of `(z_height, closed_2d_ring)` cross-sections into a
/// watertight closed [`Solid`] with minimum-twist correspondence.
///
/// Requires `sections.len() >= 2` with strictly increasing `z_height`.
#[track_caller]
pub fn loft_sections(sections: &[(Length, Vec<[f64; 2]>)]) -> Result<Solid, String> {
    if sections.len() < 2 {
        return Err(format!(
            "loft_sections requires at least 2 sections, got {}",
            sections.len()
        ));
    }
    for w in sections.windows(2) {
        if w[1].0.as_mm_f64() <= w[0].0.as_mm_f64() + 1e-6 {
            return Err(format!(
                "loft_sections heights must be strictly increasing ({:.3} mm -> {:.3} mm)",
                w[0].0.as_mm_f64(),
                w[1].0.as_mm_f64()
            ));
        }
    }

    let target_pts = sections
        .iter()
        .map(|(_, pts)| pts.len())
        .max()
        .unwrap_or(16)
        .max(16);

    let mut resampled: Vec<(f64, Vec<[f64; 2]>)> = Vec::with_capacity(sections.len());
    for (idx, (z, pts)) in sections.iter().enumerate() {
        let r = resample_ring_ccw(pts, target_pts)?;
        let aligned = if idx == 0 {
            r
        } else {
            align_ring_min_twist(&resampled[idx - 1].1, &r)
        };
        resampled.push((z.as_mm_f64(), aligned));
    }

    let nr = resampled.len();
    let nt = target_pts;
    let mut verts: Vec<[f64; 3]> = Vec::with_capacity(nr * nt + 2);
    for (z, ring) in &resampled {
        for p in ring {
            verts.push([p[0], p[1], *z]);
        }
    }

    // Centroids for bottom and top caps (star-shaped / convex-ish vase bases).
    let bot_c = ring_centroid(&resampled[0].1);
    let top_c = ring_centroid(&resampled[nr - 1].1);
    let bot_center_idx = verts.len() as u32;
    verts.push([bot_c[0], bot_c[1], resampled[0].0]);
    let top_center_idx = verts.len() as u32;
    verts.push([top_c[0], top_c[1], resampled[nr - 1].0]);

    let mut tris: Vec<[u32; 3]> = Vec::with_capacity(2 * (nr - 1) * nt + 2 * nt);
    for iz in 0..(nr - 1) {
        let r0 = (iz * nt) as u32;
        let r1 = ((iz + 1) * nt) as u32;
        for it in 0..nt {
            let it_next = (it + 1) % nt;
            let a = r0 + it as u32;
            let b = r0 + it_next as u32;
            let c = r1 + it_next as u32;
            let d = r1 + it as u32;
            tris.push([a, b, c]);
            tris.push([a, c, d]);
        }
    }
    // Bottom cap (outward normal -Z)
    for it in 0..nt {
        let a = it as u32;
        let b = ((it + 1) % nt) as u32;
        tris.push([bot_center_idx, b, a]);
    }
    // Top cap (outward normal +Z)
    let top_row = ((nr - 1) * nt) as u32;
    for it in 0..nt {
        let a = top_row + it as u32;
        let b = top_row + ((it + 1) % nt) as u32;
        tris.push([top_center_idx, a, b]);
    }

    Ok(Solid::from_mesh(&verts, &tris)?.named("lofted_solid"))
}

fn ring_centroid(ring: &[[f64; 2]]) -> [f64; 2] {
    let n = ring.len().max(1) as f64;
    let mut sx = 0.0;
    let mut sy = 0.0;
    for p in ring {
        sx += p[0];
        sy += p[1];
    }
    [sx / n, sy / n]
}

/// Generates a CCW 2D rounded-rectangle ring centered at the origin, useful for
/// [`loft_sections`] transitions (e.g. rounded square base -> circular rim).
pub fn rounded_rect_ring(
    width: Length,
    depth: Length,
    corner_radius: Length,
    points: usize,
) -> Vec<[f64; 2]> {
    let hw = 0.5 * width.as_mm_f64().max(2.0);
    let hd = 0.5 * depth.as_mm_f64().max(2.0);
    let r = corner_radius.as_mm_f64().clamp(0.2, hw.min(hd) * 0.95);
    let cx = hw - r;
    let cy = hd - r;
    let per_corner = (points / 4).max(4);
    let corners = [
        (cx, cy, 0.0, 0.5 * PI),
        (-cx, cy, 0.5 * PI, PI),
        (-cx, -cy, PI, 1.5 * PI),
        (cx, -cy, 1.5 * PI, TAU),
    ];
    let mut out = Vec::with_capacity(per_corner * 4);
    for (x0, y0, a0, a1) in corners {
        for i in 0..per_corner {
            let t = (i as f64) / (per_corner as f64);
            let a = a0 + t * (a1 - a0);
            out.push([x0 + r * a.cos(), y0 + r * a.sin()]);
        }
    }
    out
}

/// Generates a CCW 2D regular polygon ring with optional corner rounding / subdivision
/// and rotation `twist`.
pub fn regular_polygon_ring(
    radius: Radius,
    sides: usize,
    points_per_edge: usize,
    twist: Angle,
) -> Vec<[f64; 2]> {
    let s = sides.max(3);
    let ppe = points_per_edge.max(1);
    let r = radius.as_mm_f64().max(1.0);
    let tw = twist.as_rad_f64();
    let mut corners = Vec::with_capacity(s);
    for i in 0..s {
        let a = tw + TAU * (i as f64) / (s as f64);
        corners.push([r * a.cos(), r * a.sin()]);
    }
    let mut out = Vec::with_capacity(s * ppe);
    for i in 0..s {
        let a = corners[i];
        let b = corners[(i + 1) % s];
        for j in 0..ppe {
            let t = (j as f64) / (ppe as f64);
            out.push([a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1])]);
        }
    }
    out
}

/// Parametric specification for a twisted architectural fluted vase.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct FlutedVaseSpec {
    pub height: Length,
    pub base_radius: Radius,
    pub belly_radius: Radius,
    pub rim_radius: Radius,
    pub flutes: u32,
    pub flute_depth: Length,
    pub twist: Angle,
}

impl FlutedVaseSpec {
    /// Balanced desktop vase (`120 mm` tall, 14 helical flutes, gentle `<= 30°` slopes).
    pub fn desktop() -> Self {
        Self {
            height: 120.mm(),
            base_radius: 28.mm().rad(),
            belly_radius: 40.mm().rad(),
            rim_radius: 26.mm().rad(),
            flutes: 14,
            flute_depth: 2.2.mm(),
            twist: 75.deg(),
        }
    }
}

/// Generates a twisted fluted architectural vase resting flat on `Z = 0`.
#[track_caller]
pub fn fluted_vase(spec: &FlutedVaseSpec) -> Solid {
    let r_base = spec.base_radius.as_mm_f64().max(5.0);
    let r_belly = spec.belly_radius.as_mm_f64().max(5.0);
    let r_rim = spec.rim_radius.as_mm_f64().max(5.0);
    let flutes = spec.flutes.max(3) as f64;
    let depth = spec.flute_depth.as_mm_f64().max(0.0);
    let twist_rad = spec.twist.as_rad_f64();

    loft_radial(
        spec.height,
        96,
        (spec.flutes.max(6) * 10) as usize,
        |theta, zf| {
            // Smooth quadratic Bezier profile from base -> belly -> rim so slopes stay gentle.
            let omt = 1.0 - zf;
            let profile = omt * omt * r_base + 2.0 * omt * zf * r_belly + zf * zf * r_rim;
            // Fade flutes smoothly in above the solid bottom layers so the base sits crisp on the bed.
            let flute_env = (zf / 0.08).clamp(0.0, 1.0);
            let wave = (flutes * (theta + zf * twist_rad)).sin();
            Length::from_mm_f64(profile + flute_env * depth * wave)
        },
    )
    .named("fluted_vase")
}

/// Parametric specification for a single-contour folded-rib vase-mode organizer bin.
///
/// Uses gentle inward V-pleats along the walls to add bending stiffness while
/// keeping every horizontal slice a single continuous simply-connected perimeter.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct RibbedVaseBoxSpec {
    pub width: Length,
    pub depth: Length,
    pub height: Length,
    pub corner_radius: Length,
    pub ribs_per_side: u32,
    pub rib_depth: Length,
    pub draft_flare: Length,
}

impl RibbedVaseBoxSpec {
    /// Standard desktop pen/parts organizer bin (`70 × 70 × 85 mm`, 3 stiffening ribs/side).
    pub fn desktop_bin() -> Self {
        Self {
            width: 70.mm(),
            depth: 70.mm(),
            height: 85.mm(),
            corner_radius: 8.mm(),
            ribs_per_side: 3,
            rib_depth: 2.0.mm(),
            draft_flare: 4.mm(),
        }
    }
}

/// Generates a single-contour pleated/ribbed vase-mode organizer bin resting flat on `Z = 0`.
#[track_caller]
pub fn ribbed_vase_box(spec: &RibbedVaseBoxSpec) -> Solid {
    let w = spec.width.as_mm_f64().max(20.0);
    let d = spec.depth.as_mm_f64().max(20.0);
    let h = spec.height.as_mm_f64().max(15.0);
    let cr = spec.corner_radius.as_mm_f64().clamp(2.0, w.min(d) * 0.3);
    let ribs = spec.ribs_per_side.max(1) as f64;
    let r_depth = spec.rib_depth.as_mm_f64().clamp(0.0, 6.0);
    let flare = spec.draft_flare.as_mm_f64();

    let nz = 40usize;
    let mut sections: Vec<(Length, Vec<[f64; 2]>)> = Vec::with_capacity(nz + 1);
    for iz in 0..=nz {
        let zf = (iz as f64) / (nz as f64);
        let z = Length::from_mm_f64(zf * h);
        let cur_w = w + 2.0 * flare * zf;
        let cur_d = d + 2.0 * flare * zf;
        let raw_ring = rounded_rect_ring(cur_w.mm(), cur_d.mm(), cr.mm(), 64);
        let base_ring =
            resample_ring_ccw(&raw_ring, 200).expect("rounded_rect_ring is always valid");
        // Smoothly fade pleats in above Z = 4mm and out slightly at the rim for clean lip rigidity.
        let env = (zf / 0.10).clamp(0.0, 1.0) * ((1.0 - zf) / 0.08).clamp(0.25, 1.0);
        let hw = 0.5 * cur_w;
        let hd = 0.5 * cur_d;
        let flat_x = (hw - cr).max(2.0);
        let flat_y = (hd - cr).max(2.0);

        let pleated: Vec<[f64; 2]> = base_ring
            .into_iter()
            .map(|[x, y]| {
                // Apply inward V-pleats only on the flat wall spans (leaving rounded corners smooth).
                if (y.abs() - hd).abs() < 0.2 && x.abs() < flat_x {
                    let u = (x + flat_x) / (2.0 * flat_x); // 0..1
                    let pleat = 0.5 * (1.0 - (TAU * ribs * u).cos());
                    let sign = if y >= 0.0 { 1.0 } else { -1.0 };
                    [x, y - sign * env * r_depth * pleat]
                } else if (x.abs() - hw).abs() < 0.2 && y.abs() < flat_y {
                    let u = (y + flat_y) / (2.0 * flat_y);
                    let pleat = 0.5 * (1.0 - (TAU * ribs * u).cos());
                    let sign = if x >= 0.0 { 1.0 } else { -1.0 };
                    [x - sign * env * r_depth * pleat, y]
                } else {
                    [x, y]
                }
            })
            .collect();
        sections.push((z, pleated));
    }

    loft_sections(&sections)
        .expect("ribbed_vase_box produces valid sections")
        .named("ribbed_vase_box")
}
