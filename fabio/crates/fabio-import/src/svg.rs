//! Full-spec SVG ingestion via `usvg` → `fabio_core::CrossSection`, [`Solid`], and [`Void`].

use crate::{ImportError, contours_to_cross_section, flatten_cubic, flatten_quad};
use fabio_core::{CrossSection, Length, Solid, Void, extrude, extrude_void};
use std::path::Path;
use usvg::tiny_skia_path::PathSegment;

/// Options controlling how an SVG document is converted into CAD millimeter coordinates.
#[derive(Clone, Debug)]
pub struct SvgOptions {
    /// Uniform scale factor from SVG user units (px) to mm (default `1.0`; overridden if `fit_width` or `fit_height` is set).
    pub scale: f64,
    /// Optional target width in mm (preserves aspect ratio).
    pub fit_width: Option<Length>,
    /// Optional target height in mm (preserves aspect ratio).
    pub fit_height: Option<Length>,
    /// Center the resulting 2D cross-section on the XY origin `(0, 0)` (default `true`).
    pub center: bool,
    /// Curve flattening chord tolerance in mm (default `0.05 mm`).
    pub tolerance_mm: f64,
}

impl Default for SvgOptions {
    fn default() -> Self {
        Self {
            scale: 1.0,
            fit_width: None,
            fit_height: None,
            center: true,
            tolerance_mm: 0.05,
        }
    }
}

impl SvgOptions {
    /// Scales the imported SVG proportionally so its bounding width equals `width`.
    pub fn fit_width(width: Length) -> Self {
        Self {
            fit_width: Some(width),
            ..Self::default()
        }
    }

    /// Scales the imported SVG proportionally so its bounding height equals `height`.
    pub fn fit_height(height: Length) -> Self {
        Self {
            fit_height: Some(height),
            ..Self::default()
        }
    }
}

/// Result of ingesting an SVG document into a watertight 2D [`CrossSection`].
#[derive(Clone)]
pub struct ImportedSvg {
    pub section: CrossSection,
    pub size_mm: [f64; 2],
    pub path_count: usize,
}

impl ImportedSvg {
    /// Extrudes the imported SVG into a positive [`Solid`] of thickness `height`.
    #[track_caller]
    pub fn extrude(&self, height: Length) -> Solid {
        extrude(&self.section, height)
    }

    /// Extrudes the imported SVG into a negative [`Void`] cutout of depth `depth` (for engraving/debossing).
    #[track_caller]
    pub fn extrude_void(&self, depth: Length) -> Void {
        extrude_void(&self.section, depth)
    }
}

/// Parses an SVG string into a normalized CAD [`ImportedSvg`] cross-section.
pub fn import_svg_str(svg_data: &str, opts: &SvgOptions) -> Result<ImportedSvg, ImportError> {
    let usvg_opts = usvg::Options::default();
    let resolvers = usvg::Resolvers::default();
    let tree = usvg::Tree::from_str(svg_data, &usvg_opts, &resolvers)
        .map_err(|e| ImportError::Svg(e.to_string()))?;

    let mut raw_paths: Vec<(Vec<Vec<[f64; 2]>>, bool)> = Vec::new();
    let mut min_x = f64::INFINITY;
    let mut max_x = f64::NEG_INFINITY;
    let mut min_y = f64::INFINITY;
    let mut max_y = f64::NEG_INFINITY;

    let tree_size = tree.size();
    let est_scale = if let Some(w) = opts.fit_width {
        w.as_mm_f64() / (tree_size.width() as f64).max(1e-3)
    } else if let Some(h) = opts.fit_height {
        h.as_mm_f64() / (tree_size.height() as f64).max(1e-3)
    } else {
        opts.scale
    };
    let tol_px = (opts.tolerance_mm / est_scale.max(1e-6)).clamp(1e-4, 5.0);
    collect_group(tree.root(), tol_px, &mut raw_paths);

    for (contours, _) in &raw_paths {
        for c in contours {
            for &[x, y] in c {
                min_x = min_x.min(x);
                max_x = max_x.max(x);
                min_y = min_y.min(y);
                max_y = max_y.max(y);
            }
        }
    }

    if !min_x.is_finite() || raw_paths.is_empty() {
        return Err(ImportError::Svg(
            "SVG contains no visible filled vector paths".to_string(),
        ));
    }

    let raw_w = (max_x - min_x).max(1e-6);
    let raw_h = (max_y - min_y).max(1e-6);
    let scale = if let Some(w) = opts.fit_width {
        w.as_mm_f64() / raw_w
    } else if let Some(h) = opts.fit_height {
        h.as_mm_f64() / raw_h
    } else {
        opts.scale
    };

    let cx = if opts.center {
        0.5 * (min_x + max_x)
    } else {
        min_x
    };
    let cy = if opts.center {
        0.5 * (min_y + max_y)
    } else {
        max_y
    };

    let mut combined: Option<CrossSection> = None;
    let path_count = raw_paths.len();
    for (contours, even_odd) in raw_paths {
        let flipped: Vec<Vec<[f64; 2]>> = contours
            .into_iter()
            .filter(|c| c.len() >= 3)
            .map(|c| {
                c.into_iter()
                    // Flip SVG Y-down into CAD Y-up!
                    .map(|[x, y]| [(x - cx) * scale, (cy - y) * scale])
                    .collect()
            })
            .collect();
        let cs = contours_to_cross_section(flipped, even_odd);
        if cs.is_empty() {
            continue;
        }
        combined = Some(match combined {
            Some(acc) => acc.union(&cs),
            None => cs,
        });
    }

    let section = combined
        .ok_or_else(|| ImportError::Svg("SVG paths produced empty 2D cross-section".to_string()))?;

    Ok(ImportedSvg {
        section,
        size_mm: [raw_w * scale, raw_h * scale],
        path_count,
    })
}

/// Reads and parses an SVG file from disk into an [`ImportedSvg`].
pub fn import_svg_file(
    path: impl AsRef<Path>,
    opts: &SvgOptions,
) -> Result<ImportedSvg, ImportError> {
    let path = path.as_ref();
    let text = std::fs::read_to_string(path).map_err(|source| ImportError::Io {
        path: path.display().to_string(),
        source,
    })?;
    import_svg_str(&text, opts)
}

fn collect_group(group: &usvg::Group, tol_px: f64, out: &mut Vec<(Vec<Vec<[f64; 2]>>, bool)>) {
    for node in group.children() {
        match node {
            usvg::Node::Group(g) => collect_group(g, tol_px, out),
            usvg::Node::Path(p) => {
                if !p.is_visible() {
                    continue;
                }
                let Some(fill) = p.fill() else {
                    continue;
                };
                let even_odd = matches!(fill.rule(), usvg::FillRule::EvenOdd);
                let tf = p.abs_transform();
                let contours = flatten_usvg_path(p.data(), &tf, tol_px);
                if !contours.is_empty() {
                    out.push((contours, even_odd));
                }
            }
            _ => {}
        }
    }
}

fn transform_pt(tf: &usvg::Transform, x: f32, y: f32) -> [f64; 2] {
    let px = tf.sx as f64 * x as f64 + tf.kx as f64 * y as f64 + tf.tx as f64;
    let py = tf.ky as f64 * x as f64 + tf.sy as f64 * y as f64 + tf.ty as f64;
    [px, py]
}

fn flatten_usvg_path(
    path: &usvg::tiny_skia_path::Path,
    tf: &usvg::Transform,
    tol: f64,
) -> Vec<Vec<[f64; 2]>> {
    let mut contours = Vec::new();
    let mut cur: Vec<[f64; 2]> = Vec::new();
    let mut pen = [0.0, 0.0];
    let mut start = [0.0, 0.0];

    for seg in path.segments() {
        match seg {
            PathSegment::MoveTo(p) => {
                if cur.len() >= 3 {
                    contours.push(std::mem::take(&mut cur));
                } else {
                    cur.clear();
                }
                let pt = transform_pt(tf, p.x, p.y);
                pen = pt;
                start = pt;
                cur.push(pt);
            }
            PathSegment::LineTo(p) => {
                let pt = transform_pt(tf, p.x, p.y);
                cur.push(pt);
                pen = pt;
            }
            PathSegment::QuadTo(p1, p2) => {
                let c1 = transform_pt(tf, p1.x, p1.y);
                let c2 = transform_pt(tf, p2.x, p2.y);
                flatten_quad(pen, c1, c2, tol, 0, &mut cur);
                pen = c2;
            }
            PathSegment::CubicTo(p1, p2, p3) => {
                let c1 = transform_pt(tf, p1.x, p1.y);
                let c2 = transform_pt(tf, p2.x, p2.y);
                let c3 = transform_pt(tf, p3.x, p3.y);
                flatten_cubic(pen, c1, c2, c3, tol, 0, &mut cur);
                pen = c3;
            }
            PathSegment::Close => {
                if cur.len() >= 3 {
                    contours.push(std::mem::take(&mut cur));
                } else {
                    cur.clear();
                }
                pen = start;
            }
        }
    }
    if cur.len() >= 3 {
        contours.push(cur);
    }
    contours
}
