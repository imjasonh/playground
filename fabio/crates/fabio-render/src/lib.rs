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
    /// Opposite isometric angle (`+X, -Y` looking toward the origin), ideal for inspecting
    /// interior courtyards, corbels, and access ladders of L-shaped assemblies.
    IsoBack,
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
        ViewKind::IsoBack => (normalize([-1.0, -1.0, -0.75]), [0.0, 0.0, 1.0]),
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

const PART_PALETTE: [[f64; 3]; 6] = [
    [108.0, 142.0, 178.0], // steel blue
    [122.0, 166.0, 134.0], // sage green
    [186.0, 148.0, 104.0], // warm ochre
    [154.0, 130.0, 178.0], // muted lavender
    [108.0, 164.0, 172.0], // slate teal
    [176.0, 128.0, 138.0], // dusty rose
];

struct FrameBuf<'a> {
    rgba: &'a mut [u8],
    zbuf: &'a [f64],
    width: usize,
    height: usize,
    cam: &'a Camera,
}

#[derive(Clone, Copy)]
struct LineStyle {
    color: [u8; 4],
    z_bias: f64,
    alpha: f64,
}

struct TileSpec<'a> {
    view: ViewKind,
    label: &'a str,
    cutaway: Option<CutPlane>,
    focus_bounds: Option<Aabb3>,
    width: usize,
    height: usize,
}

fn draw_line_3d(fb: &mut FrameBuf<'_>, pa: [f64; 3], pb: [f64; 3], style: LineStyle) {
    let sa = project(fb.cam, pa, fb.width, fb.height);
    let sb = project(fb.cam, pb, fb.width, fb.height);
    let dx = sb.0 - sa.0;
    let dy = sb.1 - sa.1;
    let steps = dx.abs().max(dy.abs()).ceil().max(1.0) as usize;
    for i in 0..=steps {
        let t = i as f64 / steps as f64;
        let px = (sa.0 + dx * t).round() as isize;
        let py = (sa.1 + dy * t).round() as isize;
        if px < 0 || py < 0 || px >= fb.width as isize || py >= fb.height as isize {
            continue;
        }
        let pz = sa.2 + (sb.2 - sa.2) * t;
        let idx = (py as usize) * fb.width + (px as usize);
        if pz <= fb.zbuf[idx] + style.z_bias {
            let o = idx * 4;
            if style.alpha >= 0.999 {
                fb.rgba[o] = style.color[0];
                fb.rgba[o + 1] = style.color[1];
                fb.rgba[o + 2] = style.color[2];
                fb.rgba[o + 3] = 255;
            } else {
                let inv = 1.0 - style.alpha;
                fb.rgba[o] = (fb.rgba[o] as f64 * inv + style.color[0] as f64 * style.alpha) as u8;
                fb.rgba[o + 1] =
                    (fb.rgba[o + 1] as f64 * inv + style.color[1] as f64 * style.alpha) as u8;
                fb.rgba[o + 2] =
                    (fb.rgba[o + 2] as f64 * inv + style.color[2] as f64 * style.alpha) as u8;
                fb.rgba[o + 3] = 255;
            }
        }
    }
}

fn render_tile(out: &BuildOutput, failing_tris: &HashSet<u32>, spec: &TileSpec<'_>) -> Vec<u8> {
    let TileSpec {
        view,
        label,
        cutaway,
        focus_bounds,
        width,
        height,
    } = *spec;
    let combined = out.plate.combined_manifold();
    let plate_bounds = Aabb3::from_manifold(&combined);
    let cam_bounds = focus_bounds.unwrap_or(plate_bounds);
    let cam = make_camera(cam_bounds, view, width, height);

    let mut rgba = vec![245u8; width * height * 4];
    for px in rgba.as_chunks_mut::<4>().0 {
        px[0] = 246;
        px[1] = 248;
        px[2] = 250;
        px[3] = 255;
    }
    let mut zbuf = vec![f64::INFINITY; width * height];

    // Draw subtle 10 mm reference grid on the Z = 0 build plane before rasterizing solids.
    if !combined.is_empty() {
        let gx0 = ((plate_bounds.min[0] / 10.0).floor() - 1.0) * 10.0;
        let gx1 = ((plate_bounds.max[0] / 10.0).ceil() + 1.0) * 10.0;
        let gy0 = ((plate_bounds.min[1] / 10.0).floor() - 1.0) * 10.0;
        let gy1 = ((plate_bounds.max[1] / 10.0).ceil() + 1.0) * 10.0;
        let style = LineStyle {
            color: [220, 226, 234, 255],
            z_bias: 1e6,
            alpha: 0.7,
        };
        let mut fb = FrameBuf {
            rgba: &mut rgba,
            zbuf: &zbuf,
            width,
            height,
            cam: &cam,
        };
        let mut x = gx0;
        let mut guard = 0;
        while x <= gx1 + 1e-6 && guard < 120 {
            draw_line_3d(&mut fb, [x, gy0, 0.0], [x, gy1, 0.0], LineStyle { ..style });
            x += 10.0;
            guard += 1;
        }
        let mut y = gy0;
        guard = 0;
        while y <= gy1 + 1e-6 && guard < 120 {
            draw_line_3d(&mut fb, [gx0, y, 0.0], [gx1, y, 0.0], LineStyle { ..style });
            y += 10.0;
            guard += 1;
        }
    }

    let light_dir = normalize([-0.45, -0.65, 0.75]);
    let fail_color = [230.0f64, 25.0, 75.0]; // #E6194B
    let s = cam_bounds.size();
    let diag = (s[0] * s[0] + s[1] * s[1] + s[2] * s[2]).sqrt().max(1.0);
    let z_bias = diag * 0.012;
    let cos_thresh = 25.0f64.to_radians().cos();

    // Rasterize each placed solid with a distinct muted palette color and collect
    // crease edges per item (tracking cumulative triangle offset for failing_tris).
    let mut tri_offset = 0usize;
    let mut crease_segments: Vec<([f64; 3], [f64; 3])> = Vec::new();

    for (part_idx, item) in out.plate.items.iter().enumerate() {
        let base_color = PART_PALETTE[part_idx % PART_PALETTE.len()];
        let gl = item.manifold.get_mesh_gl64(0);
        let np = gl.num_prop as usize;
        let num_tris = gl.tri_verts.len() / 3;
        let mut edge_normals: HashMap<(u32, u32), Vec<[f64; 3]>> = HashMap::new();

        if np >= 3 {
            for t in 0..num_tris {
                let global_t = (tri_offset + t) as u32;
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

                if let Some(cp) = cutaway {
                    if raw_p0[cp.axis] <= cp.value
                        && raw_p1[cp.axis] <= cp.value
                        && raw_p2[cp.axis] <= cp.value
                    {
                        edge_normals.entry(edge_key(i0, i1)).or_default().push(n);
                        edge_normals.entry(edge_key(i1, i2)).or_default().push(n);
                        edge_normals.entry(edge_key(i2, i0)).or_default().push(n);
                    }
                } else {
                    edge_normals.entry(edge_key(i0, i1)).or_default().push(n);
                    edge_normals.entry(edge_key(i1, i2)).or_default().push(n);
                    edge_normals.entry(edge_key(i2, i0)).or_default().push(n);
                }

                let is_back = dot(n, cam.forward) > 0.0;
                let is_fail = failing_tris.contains(&global_t);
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
                            let w0 =
                                ((s1.0 - fx) * (s2.1 - fy) - (s2.0 - fx) * (s1.1 - fy)) * inv_area;
                            let w1 =
                                ((s2.0 - fx) * (s0.1 - fy) - (s0.0 - fx) * (s2.1 - fy)) * inv_area;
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
                crease_segments.push((pa, pb3));
            }
        }
        tri_offset += num_tris;
    }

    // Draw crisp dihedral crease edges (> 25° divergence), depth-tested against `zbuf`.
    {
        let mut fb = FrameBuf {
            rgba: &mut rgba,
            zbuf: &zbuf,
            width,
            height,
            cam: &cam,
        };
        let crease_style = LineStyle {
            color: [28, 36, 46, 255],
            z_bias,
            alpha: 1.0,
        };
        for (pa, pb) in crease_segments {
            draw_line_3d(&mut fb, pa, pb, crease_style);
        }

        // Draw translucent cyan wireframes for Assembly KeepOut clearance volumes.
        let ko_style = LineStyle {
            color: [0, 195, 225, 255],
            z_bias: z_bias * 4.0,
            alpha: 0.65,
        };
        for ko in &out.assembly.keepouts {
            let kb = Aabb3::from_manifold(&ko.manifold);
            let corners = [
                [kb.min[0], kb.min[1], kb.min[2]],
                [kb.max[0], kb.min[1], kb.min[2]],
                [kb.max[0], kb.max[1], kb.min[2]],
                [kb.min[0], kb.max[1], kb.min[2]],
                [kb.min[0], kb.min[1], kb.max[2]],
                [kb.max[0], kb.min[1], kb.max[2]],
                [kb.max[0], kb.max[1], kb.max[2]],
                [kb.min[0], kb.max[1], kb.max[2]],
            ];
            for (a, b) in [
                (0, 1),
                (1, 2),
                (2, 3),
                (3, 0),
                (4, 5),
                (5, 6),
                (6, 7),
                (7, 4),
                (0, 4),
                (1, 5),
                (2, 6),
                (3, 7),
            ] {
                draw_line_3d(&mut fb, corners[a], corners[b], ko_style);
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
            let spec = TileSpec {
                view,
                label,
                cutaway,
                focus_bounds: None,
                width: half,
                height: half,
            };
            (ox, oy, render_tile(out, &failing, &spec))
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

/// Renders a single view PNG (optionally clipped by a cutaway plane and
/// auto-framed onto a failing region).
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
    let focus = if cutaway.is_some() {
        report.and_then(|r| r.worst_failure_region()).map(|r| {
            let pad = 6.0;
            Aabb3 {
                min: [r.min[0] - pad, r.min[1] - pad, r.min[2] - pad],
                max: [r.max[0] + pad, r.max[1] + pad, r.max[2] + pad],
            }
        })
    } else {
        None
    };
    let m = out.plate.combined_manifold();
    let bounds = Aabb3::from_manifold(&m);
    let label = match view {
        ViewKind::Front => "FRONT",
        ViewKind::Right => "RIGHT",
        ViewKind::Top => "TOP",
        ViewKind::Iso => "ISO",
        ViewKind::IsoBack => "ISO BACK",
    };
    let spec = TileSpec {
        view,
        label,
        cutaway,
        focus_bounds: focus,
        width: dim,
        height: dim,
    };
    let buf = render_tile(out, &failing, &spec);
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

fn assembly_as_plate_output(out: &BuildOutput) -> BuildOutput {
    let plate = fabio_core::Plate {
        items: out.assembly.solids.clone(),
        modifiers: Vec::new(),
        cooling: None,
        vase_mode: None,
        inserts: Vec::new(),
    };
    BuildOutput::from_plate(plate)
}

/// Renders a 2×2 4-view sheet of the **assembled** `BuildOutput::assembly`
/// (with sub-parts in their mated positions rather than flat-pack print layout).
pub fn render_assembly_sheet(
    out: &BuildOutput,
    cutaway: Option<CutPlane>,
    size: u32,
    output_path: impl AsRef<Path>,
) -> Result<RenderMetadata, image::ImageError> {
    let asm_out = assembly_as_plate_output(out);
    render_sheet(&asm_out, None, cutaway, size, output_path)
}

/// Renders a single view PNG of the **assembled** `BuildOutput::assembly`.
pub fn render_assembly_single(
    out: &BuildOutput,
    view: ViewKind,
    cutaway: Option<CutPlane>,
    size: u32,
    output_path: impl AsRef<Path>,
) -> Result<RenderMetadata, image::ImageError> {
    let asm_out = assembly_as_plate_output(out);
    render_single(&asm_out, None, view, cutaway, size, output_path)
}

/// Renders an N-tile isometric variant contact sheet (`--seed-grid`) stamped
/// with each variant's choice label and pass/fail status.
pub fn render_seed_grid(
    variants: &[(String, BuildOutput, Option<VerifyReport>)],
    tile_size: u32,
    output_path: impl AsRef<Path>,
) -> Result<RenderMetadata, image::ImageError> {
    let n = variants.len().max(1);
    let cols = (n as f64).sqrt().ceil() as usize;
    let rows = n.div_ceil(cols);
    let ts = tile_size.max(128) as usize;
    let total_w = cols * ts;
    let total_h = rows * ts;

    use rayon::prelude::*;
    let tiles: Vec<(usize, Vec<u8>)> = variants
        .par_iter()
        .enumerate()
        .map(|(idx, (lbl, out, rep))| {
            let failing = rep
                .as_ref()
                .map(|r| r.failing_triangles())
                .unwrap_or_default();
            let spec = TileSpec {
                view: ViewKind::Iso,
                label: lbl,
                cutaway: None,
                focus_bounds: None,
                width: ts,
                height: ts,
            };
            (idx, render_tile(out, &failing, &spec))
        })
        .collect();

    let mut canvas = vec![246u8; total_w * total_h * 4];
    for px in canvas.as_chunks_mut::<4>().0 {
        px[0] = 246;
        px[1] = 248;
        px[2] = 250;
        px[3] = 255;
    }
    for (idx, tile) in tiles {
        let col = idx % cols;
        let row = idx / cols;
        let ox = col * ts;
        let oy = row * ts;
        for y in 0..ts {
            for x in 0..ts {
                let src = (y * ts + x) * 4;
                let dst = ((oy + y) * total_w + (ox + x)) * 4;
                canvas[dst..dst + 4].copy_from_slice(&tile[src..src + 4]);
            }
        }
    }

    let img: ImageBuffer<Rgba<u8>, Vec<u8>> =
        ImageBuffer::from_raw(total_w as u32, total_h as u32, canvas).expect("buffer size matches");
    if let Some(parent) = output_path.as_ref().parent()
        && !parent.as_os_str().is_empty()
    {
        let _ = std::fs::create_dir_all(parent);
    }
    img.save(output_path)?;

    let bounds = variants
        .first()
        .map(|(_, o, _)| o.plate.bounds())
        .unwrap_or(Aabb3::EMPTY);
    Ok(RenderMetadata {
        width: total_w as u32,
        height: total_h as u32,
        bounds,
        cutaway: None,
        failing_tri_count: variants
            .iter()
            .filter_map(|(_, _, r)| r.as_ref())
            .map(|r| r.failing_triangles().len())
            .sum(),
        tile_count: variants.len(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use fabio_core::{BuildOutput, OnBed, Plate, UnitExt, cuboid, hole};

    #[test]
    fn renders_deterministic_4view_sheet_png() {
        let out = BuildOutput::eval(vec![], || {
            let b = cuboid(30.mm(), 20.mm(), 10.mm()).subtract(hole(4.mm().rad(), 14.mm()));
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
