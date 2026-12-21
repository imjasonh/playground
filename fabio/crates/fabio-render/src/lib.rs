//! Pure-Rust CPU software z-buffer rasterizer with dihedral crease lines,
//! hatched clip-plane cutaways, fault highlighting, RGB axis triad, and 4-view
//! orthographic diagnostic sheets.

pub mod font;

use fabio_core::{Aabb3, BuildOutput};
use fabio_verify::VerifyReport;
use image::{ImageBuffer, Rgba};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::path::Path;
use tiny_skia::{LineCap, Paint, PathBuilder, Pixmap, Stroke, Transform};

/// Diagnostic camera view direction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ViewKind {
    Front,
    Right,
    Top,
    Iso,
}

/// Optional clip-plane cutaway specification.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct CutPlane {
    /// Axis index: `0 = X`, `1 = Y`, `2 = Z`.
    pub axis: usize,
    pub value: f64,
}

/// Metadata emitted alongside every rendered PNG.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RenderMetadata {
    pub width: u32,
    pub height: u32,
    pub bounds: Aabb3,
    pub cutaway: Option<CutPlane>,
    pub failing_tri_count: usize,
    pub tile_count: usize,
}

#[derive(Clone, Copy, Debug)]
struct Camera {
    origin: [f64; 3],
    right: [f64; 3],
    up: [f64; 3],
    forward: [f64; 3],
    scale: f64,
}

fn dot(a: [f64; 3], b: [f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

fn sub(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [a[0] - b[0], a[1] - b[1], a[2] - b[2]]
}

fn cross(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    ]
}

fn normalize(v: [f64; 3]) -> [f64; 3] {
    let l = dot(v, v).sqrt();
    if l < 1e-12 {
        [0.0, 0.0, 1.0]
    } else {
        [v[0] / l, v[1] / l, v[2] / l]
    }
}

fn make_camera(bounds: Aabb3, view: ViewKind, width: usize, height: usize) -> Camera {
    let origin = bounds.center();
    let s = bounds.size();
    let diag = (s[0] * s[0] + s[1] * s[1] + s[2] * s[2]).sqrt().max(1.0);
    let (forward, world_up) = match view {
        ViewKind::Front => ([0.0, 1.0, 0.0], [0.0, 0.0, 1.0]),
        ViewKind::Right => ([-1.0, 0.0, 0.0], [0.0, 0.0, 1.0]),
        ViewKind::Top => ([0.0, 0.0, -1.0], [0.0, 1.0, 0.0]),
        ViewKind::Iso => (normalize([-1.0, 1.0, -0.75]), [0.0, 0.0, 1.0]),
    };
    let right = normalize(cross(forward, world_up));
    let up = normalize(cross(right, forward));
    let min_dim = (width.min(height) as f64) * 0.72;
    let scale = min_dim / diag;
    Camera {
        origin,
        right,
        up,
        forward,
        scale,
    }
}

fn project(cam: &Camera, p: [f64; 3], w: usize, h: usize) -> (f64, f64, f64) {
    let rel = sub(p, cam.origin);
    let x = dot(rel, cam.right) * cam.scale + (w as f64) * 0.5;
    let y = (h as f64) * 0.5 - dot(rel, cam.up) * cam.scale;
    let z = dot(rel, cam.forward);
    (x, y, z)
}

fn edge_key(a: u32, b: u32) -> (u32, u32) {
    if a < b { (a, b) } else { (b, a) }
}

/// Clips a triangle against the axis-aligned half-space `p[axis] <= value`,
/// returning 0, 1, or 2 triangles.
fn clip_triangle_plane(pts: [[f64; 3]; 3], cp: CutPlane) -> Vec<[[f64; 3]; 3]> {
    let mut poly: Vec<[f64; 3]> = Vec::with_capacity(4);
    for i in 0..3 {
        let a = pts[i];
        let b = pts[(i + 1) % 3];
        let a_in = a[cp.axis] <= cp.value;
        let b_in = b[cp.axis] <= cp.value;
        if a_in {
            poly.push(a);
        }
        if a_in != b_in {
            let denom = b[cp.axis] - a[cp.axis];
            if denom.abs() > 1e-12 {
                let t = ((cp.value - a[cp.axis]) / denom).clamp(0.0, 1.0);
                poly.push([
                    a[0] + t * (b[0] - a[0]),
                    a[1] + t * (b[1] - a[1]),
                    a[2] + t * (b[2] - a[2]),
                ]);
            }
        }
    }
    match poly.len() {
        3 => vec![[poly[0], poly[1], poly[2]]],
        4 => vec![[poly[0], poly[1], poly[2]], [poly[0], poly[2], poly[3]]],
        _ => Vec::new(),
    }
}

fn render_tile(
    out: &BuildOutput,
    failing_tris: &HashSet<u32>,
    view: ViewKind,
    label: &str,
    cutaway: Option<CutPlane>,
    width: usize,
    height: usize,
) -> Vec<u8> {
    let m = out.plate.combined_manifold();
    let bounds = Aabb3::from_manifold(&m);
    let cam = make_camera(bounds, view, width, height);

    let mut rgba = vec![245u8; width * height * 4];
    for px in rgba.as_chunks_mut::<4>().0 {
        px[0] = 246;
        px[1] = 248;
        px[2] = 250;
        px[3] = 255;
    }
    let mut zbuf = vec![f64::INFINITY; width * height];

    let gl = m.get_mesh_gl64(0);
    let np = gl.num_prop as usize;
    let num_tris = gl.tri_verts.len() / 3;

    let mut edge_normals: HashMap<(u32, u32), Vec<[f64; 3]>> = HashMap::new();
    let light_dir = normalize([-0.45, -0.65, 0.75]);
    let base_color = [108.0f64, 142.0, 178.0];
    let fail_color = [230.0f64, 25.0, 75.0]; // #E6194B

    // Rasterize solid triangles.
    if np >= 3 {
        for t in 0..num_tris {
            let b = t * 3;
            let i0 = gl.tri_verts[b] as u32;
            let i1 = gl.tri_verts[b + 1] as u32;
            let i2 = gl.tri_verts[b + 2] as u32;
            let v = |idx: u32| -> [f64; 3] {
                let k = idx as usize * np;
                [
                    gl.vert_properties[k],
                    gl.vert_properties[k + 1],
                    gl.vert_properties[k + 2],
                ]
            };
            let raw_p0 = v(i0);
            let raw_p1 = v(i1);
            let raw_p2 = v(i2);

            let e1 = sub(raw_p1, raw_p0);
            let e2 = sub(raw_p2, raw_p0);
            let n = normalize(cross(e1, e2));

            let tris: Vec<[[f64; 3]; 3]> = if let Some(cp) = cutaway {
                clip_triangle_plane([raw_p0, raw_p1, raw_p2], cp)
            } else {
                vec![[raw_p0, raw_p1, raw_p2]]
            };
            if tris.is_empty() {
                continue;
            }

            if cutaway.is_none()
                || (raw_p0[cutaway.unwrap().axis] <= cutaway.unwrap().value
                    && raw_p1[cutaway.unwrap().axis] <= cutaway.unwrap().value
                    && raw_p2[cutaway.unwrap().axis] <= cutaway.unwrap().value)
            {
                edge_normals.entry(edge_key(i0, i1)).or_default().push(n);
                edge_normals.entry(edge_key(i1, i2)).or_default().push(n);
                edge_normals.entry(edge_key(i2, i0)).or_default().push(n);
            }

            let is_back = dot(n, cam.forward) > 0.0;
            let is_fail = failing_tris.contains(&(t as u32));
            let ndotl = dot(n, light_dir).abs();
            let shade = 0.42 + 0.58 * ndotl;

            for [p0, p1, p2] in tris {
                let s0 = project(&cam, p0, width, height);
                let s1 = project(&cam, p1, width, height);
                let s2 = project(&cam, p2, width, height);

                let min_x = s0.0.min(s1.0).min(s2.0).floor().max(0.0) as usize;
                let max_x = s0.0.max(s1.0).max(s2.0).ceil().min((width - 1) as f64) as usize;
                let min_y = s0.1.min(s1.1).min(s2.1).floor().max(0.0) as usize;
                let max_y = s0.1.max(s1.1).max(s2.1).ceil().min((height - 1) as f64) as usize;

                let area = (s1.0 - s0.0) * (s2.1 - s0.1) - (s2.0 - s0.0) * (s1.1 - s0.1);
                if area.abs() < 1e-6 {
                    continue;
                }
                let inv_area = 1.0 / area;

                for py in min_y..=max_y {
                    let fy = py as f64 + 0.5;
                    for px in min_x..=max_x {
                        let fx = px as f64 + 0.5;
                        let w0 = ((s1.0 - fx) * (s2.1 - fy) - (s2.0 - fx) * (s1.1 - fy)) * inv_area;
                        let w1 = ((s2.0 - fx) * (s0.1 - fy) - (s0.0 - fx) * (s2.1 - fy)) * inv_area;
                        let w2 = 1.0 - w0 - w1;
                        if w0 < -1e-4 || w1 < -1e-4 || w2 < -1e-4 {
                            continue;
                        }
                        let z = w0 * s0.2 + w1 * s1.2 + w2 * s2.2;
                        let idx = py * width + px;
                        if z < zbuf[idx] {
                            zbuf[idx] = z;
                            let col = if is_fail { fail_color } else { base_color };
                            // Diagonal cross-hatch on cutaway interior back-faces.
                            let hatch = if cutaway.is_some() && is_back && ((px + py) % 8 < 2) {
                                0.55
                            } else {
                                1.0
                            };
                            let o = idx * 4;
                            rgba[o] = (col[0] * shade * hatch).clamp(0.0, 255.0) as u8;
                            rgba[o + 1] = (col[1] * shade * hatch).clamp(0.0, 255.0) as u8;
                            rgba[o + 2] = (col[2] * shade * hatch).clamp(0.0, 255.0) as u8;
                            rgba[o + 3] = 255;
                        }
                    }
                }
            }
        }
    }

    // Draw crisp dihedral crease edges (> 25° divergence), depth-tested against
    // `zbuf` so hidden back edges do not bleed through solid front faces.
    let s = bounds.size();
    let diag = (s[0] * s[0] + s[1] * s[1] + s[2] * s[2]).sqrt().max(1.0);
    let z_bias = diag * 0.012;
    let cos_thresh = 25.0f64.to_radians().cos();
    for (&(a, b), norms) in &edge_normals {
        let draw = if norms.len() < 2 {
            true
        } else {
            dot(norms[0], norms[1]) < cos_thresh
        };
        if !draw {
            continue;
        }
        let ka = a as usize * np;
        let kb = b as usize * np;
        let pa = [
            gl.vert_properties[ka],
            gl.vert_properties[ka + 1],
            gl.vert_properties[ka + 2],
        ];
        let pb3 = [
            gl.vert_properties[kb],
            gl.vert_properties[kb + 1],
            gl.vert_properties[kb + 2],
        ];
        let sa = project(&cam, pa, width, height);
        let sb = project(&cam, pb3, width, height);
        let dx = sb.0 - sa.0;
        let dy = sb.1 - sa.1;
        let steps = dx.abs().max(dy.abs()).ceil().max(1.0) as usize;
        for i in 0..=steps {
            let t = i as f64 / steps as f64;
            let px = (sa.0 + dx * t).round() as isize;
            let py = (sa.1 + dy * t).round() as isize;
            if px < 0 || py < 0 || px >= width as isize || py >= height as isize {
                continue;
            }
            let pz = sa.2 + (sb.2 - sa.2) * t;
            let idx = (py as usize) * width + (px as usize);
            if pz <= zbuf[idx] + z_bias {
                let o = idx * 4;
                rgba[o] = 28;
                rgba[o + 1] = 36;
                rgba[o + 2] = 46;
                rgba[o + 3] = 255;
            }
        }
    }

    // Draw RGB +X/+Y/+Z triad in bottom-left corner using tiny-skia.
    if let Some(mut pixmap) = Pixmap::from_vec(
        rgba,
        tiny_skia::IntSize::from_wh(width as u32, height as u32).unwrap(),
    ) {
        let origin_x = 34.0f32;
        let origin_y = (height - 34) as f32;
        let triad_len = 22.0;
        for (axis_vec, color) in [
            ([1.0, 0.0, 0.0], (220, 40, 40)),
            ([0.0, 1.0, 0.0], (30, 160, 60)),
            ([0.0, 0.0, 1.0], (40, 90, 220)),
        ] {
            let dx = (dot(axis_vec, cam.right) * triad_len) as f32;
            let dy = (-dot(axis_vec, cam.up) * triad_len) as f32;
            let mut ab = PathBuilder::new();
            ab.move_to(origin_x, origin_y);
            ab.line_to(origin_x + dx, origin_y + dy);
            if let Some(p) = ab.finish() {
                let mut ap = Paint::default();
                ap.set_color_rgba8(color.0, color.1, color.2, 255);
                ap.anti_alias = true;
                pixmap.stroke_path(
                    &p,
                    &ap,
                    &Stroke {
                        width: 2.0,
                        line_cap: LineCap::Round,
                        ..Stroke::default()
                    },
                    Transform::identity(),
                    None,
                );
            }
        }
        rgba = pixmap.take();
    } else {
        unreachable!("pixmap dimensions are always non-zero");
    }

    // Draw subtle tile border.
    for x in 0..width {
        for y in [0, height - 1] {
            let i = (y * width + x) * 4;
            rgba[i] = 200;
            rgba[i + 1] = 206;
            rgba[i + 2] = 214;
            rgba[i + 3] = 255;
        }
    }
    for y in 0..height {
        for x in [0, width - 1] {
            let i = (y * width + x) * 4;
            rgba[i] = 200;
            rgba[i + 1] = 206;
            rgba[i + 2] = 214;
            rgba[i + 3] = 255;
        }
    }

    font::draw_text(
        &mut rgba,
        (width, height),
        (10, 10),
        2,
        label,
        [30, 38, 48, 255],
    );
    rgba
}

/// Renders a 2×2 orthographic + isometric 4-view diagnostic sheet PNG.
pub fn render_sheet(
    out: &BuildOutput,
    report: Option<&VerifyReport>,
    cutaway: Option<CutPlane>,
    size: u32,
    output_path: impl AsRef<Path>,
) -> Result<RenderMetadata, image::ImageError> {
    let total = size.max(128) as usize;
    let half = total / 2;
    let failing = report.map(|r| r.failing_triangles()).unwrap_or_default();
    let m = out.plate.combined_manifold();
    let bounds = Aabb3::from_manifold(&m);

    let tiles = [
        (0, 0, ViewKind::Front, "FRONT"),
        (half, 0, ViewKind::Right, "RIGHT"),
        (0, half, ViewKind::Top, "TOP"),
        (half, half, ViewKind::Iso, "ISO"),
    ];

    use rayon::prelude::*;
    let rendered: Vec<(usize, usize, Vec<u8>)> = tiles
        .par_iter()
        .map(|&(ox, oy, view, label)| {
            (
                ox,
                oy,
                render_tile(out, &failing, view, label, cutaway, half, half),
            )
        })
        .collect();

    let mut canvas = vec![255u8; total * total * 4];
    for (ox, oy, tile) in rendered {
        for y in 0..half {
            for x in 0..half {
                let src = (y * half + x) * 4;
                let dst = ((oy + y) * total + (ox + x)) * 4;
                canvas[dst..dst + 4].copy_from_slice(&tile[src..src + 4]);
            }
        }
    }

    // Stamp bounding-box dimension footer.
    let s = bounds.size();
    let dim_text = format!("{:.1}X{:.1}X{:.1} MM", s[0], s[1], s[2]);
    font::draw_text(
        &mut canvas,
        (total, total),
        (12, total.saturating_sub(24)),
        2,
        &dim_text,
        [30, 38, 48, 255],
    );

    let img: ImageBuffer<Rgba<u8>, Vec<u8>> =
        ImageBuffer::from_raw(total as u32, total as u32, canvas).expect("buffer size matches");
    if let Some(parent) = output_path.as_ref().parent()
        && !parent.as_os_str().is_empty()
    {
        let _ = std::fs::create_dir_all(parent);
    }
    img.save(output_path)?;

    Ok(RenderMetadata {
        width: total as u32,
        height: total as u32,
        bounds,
        cutaway,
        failing_tri_count: failing.len(),
        tile_count: 4,
    })
}

/// Renders a single isometric view PNG (optionally clipped by a cutaway plane).
pub fn render_single(
    out: &BuildOutput,
    report: Option<&VerifyReport>,
    view: ViewKind,
    cutaway: Option<CutPlane>,
    size: u32,
    output_path: impl AsRef<Path>,
) -> Result<RenderMetadata, image::ImageError> {
    let dim = size.max(64) as usize;
    let failing = report.map(|r| r.failing_triangles()).unwrap_or_default();
    let m = out.plate.combined_manifold();
    let bounds = Aabb3::from_manifold(&m);
    let label = match view {
        ViewKind::Front => "FRONT",
        ViewKind::Right => "RIGHT",
        ViewKind::Top => "TOP",
        ViewKind::Iso => "ISO",
    };
    let buf = render_tile(out, &failing, view, label, cutaway, dim, dim);
    let img: ImageBuffer<Rgba<u8>, Vec<u8>> =
        ImageBuffer::from_raw(dim as u32, dim as u32, buf).expect("buffer size matches");
    if let Some(parent) = output_path.as_ref().parent()
        && !parent.as_os_str().is_empty()
    {
        let _ = std::fs::create_dir_all(parent);
    }
    img.save(output_path)?;

    Ok(RenderMetadata {
        width: dim as u32,
        height: dim as u32,
        bounds,
        cutaway,
        failing_tri_count: failing.len(),
        tile_count: 1,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use fabio_core::{BuildOutput, OnBed, Plate, UnitExt, cuboid, hole};

    #[test]
    fn renders_deterministic_4view_sheet_png() {
        let out = BuildOutput::eval(vec![], || {
            let b = cuboid(30.mm(), 20.mm(), 10.mm()).subtract(hole(4.mm(), 14.mm()));
            BuildOutput::from_plate(Plate::new().place(b, OnBed))
        });
        let tmp = std::env::temp_dir().join("fabio_test_sheet.png");
        let meta = render_sheet(&out, None, None, 256, &tmp).expect("render should succeed");
        assert_eq!(meta.width, 256);
        assert_eq!(meta.height, 256);
        assert_eq!(meta.tile_count, 4);
        assert!(std::fs::metadata(&tmp).unwrap().len() > 200);
        let _ = std::fs::remove_file(&tmp);
    }

    #[test]
    fn clip_triangle_plane_clips_straddling_triangle() {
        let tri = [[0.0, 0.0, 0.0], [10.0, 0.0, 0.0], [0.0, 10.0, 0.0]];
        let clipped = clip_triangle_plane(
            tri,
            CutPlane {
                axis: 0,
                value: 5.0,
            },
        );
        assert_eq!(
            clipped.len(),
            2,
            "straddling triangle should split into quad (2 tris)"
        );
        for t in clipped {
            for p in t {
                assert!(p[0] <= 5.0 + 1e-9);
            }
        }
    }
}
