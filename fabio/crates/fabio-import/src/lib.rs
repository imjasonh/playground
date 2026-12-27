//! Pure-Rust external asset ingestion for Fabio:
//! - **SVG** (`svg`): full SVG path/shape/transform/viewBox ingestion via `usvg` → [`CrossSection`] / [`Solid`] / [`Void`]
//! - **Custom-font Text** (`text`): `.ttf` / `.otf` / `.ttc` glyph outline + kerning + multi-line layout via `ttf-parser`
//! - **3D Meshes** (`mesh`): binary & ASCII **STL**, Wavefront **OBJ**, and **3MF** (via `lib3mf-core`) with vertex welding & watertight manifold assembly
//! - **Grayscale Heightmaps & Lithophanes** (`heightmap`): PNG or 2D grid → watertight relief/lithophane [`Solid`]

pub mod heightmap;
pub mod mesh;
pub mod svg;
pub mod text;

pub use heightmap::{
    HeightmapOptions, ImportedHeightmap, import_heightmap_file, import_heightmap_grid,
    import_heightmap_png_bytes,
};
pub use mesh::{
    ImportedMesh, MeshImportOptions, import_3mf_bytes, import_3mf_file, import_mesh_file,
    import_obj_file, import_obj_str, import_stl_bytes, import_stl_file,
};
pub use svg::{ImportedSvg, SvgOptions, import_svg_file, import_svg_str};
pub use text::{Font, TextAlign, TextOptions, TextVAlign, text_section, text_solid, text_void};

use thiserror::Error;

/// Errors returned while ingesting external 2D/3D assets.
#[derive(Debug, Error)]
pub enum ImportError {
    #[error("I/O error reading '{path}': {source}")]
    Io {
        path: String,
        #[source]
        source: std::io::Error,
    },
    #[error("SVG parse error: {0}")]
    Svg(String),
    #[error("Font error: {0}")]
    Font(String),
    #[error("Mesh parse error: {0}")]
    Mesh(String),
    #[error("Image/heightmap error: {0}")]
    Heightmap(String),
    #[error("Unsupported file extension '{0}' (expected .stl, .obj, .3mf, .svg, or .png)")]
    UnsupportedFormat(String),
}

/// Recursively flattens a quadratic Bezier curve `(p0, p1, p2)` into `out` within flatness `tol`.
pub(crate) fn flatten_quad(
    p0: [f64; 2],
    p1: [f64; 2],
    p2: [f64; 2],
    tol: f64,
    depth: u8,
    out: &mut Vec<[f64; 2]>,
) {
    // Distance of control point p1 from chord midpoint (p0 + p2) / 2.
    let mx = 0.5 * (p0[0] + p2[0]);
    let my = 0.5 * (p0[1] + p2[1]);
    let err = ((p1[0] - mx).powi(2) + (p1[1] - my).powi(2)).sqrt();
    if err <= tol || depth >= 10 {
        out.push(p2);
        return;
    }
    let q0 = [0.5 * (p0[0] + p1[0]), 0.5 * (p0[1] + p1[1])];
    let q1 = [0.5 * (p1[0] + p2[0]), 0.5 * (p1[1] + p2[1])];
    let mid = [0.5 * (q0[0] + q1[0]), 0.5 * (q0[1] + q1[1])];
    flatten_quad(p0, q0, mid, tol, depth + 1, out);
    flatten_quad(mid, q1, p2, tol, depth + 1, out);
}

/// Recursively flattens a cubic Bezier curve `(p0, p1, p2, p3)` into `out` within flatness `tol`.
pub(crate) fn flatten_cubic(
    p0: [f64; 2],
    p1: [f64; 2],
    p2: [f64; 2],
    p3: [f64; 2],
    tol: f64,
    depth: u8,
    out: &mut Vec<[f64; 2]>,
) {
    let d1 = point_line_dist(p1, p0, p3);
    let d2 = point_line_dist(p2, p0, p3);
    if d1.max(d2) <= tol || depth >= 10 {
        out.push(p3);
        return;
    }
    let p01 = mid2(p0, p1);
    let p12 = mid2(p1, p2);
    let p23 = mid2(p2, p3);
    let p012 = mid2(p01, p12);
    let p123 = mid2(p12, p23);
    let mid = mid2(p012, p123);
    flatten_cubic(p0, p01, p012, mid, tol, depth + 1, out);
    flatten_cubic(mid, p123, p23, p3, tol, depth + 1, out);
}

fn mid2(a: [f64; 2], b: [f64; 2]) -> [f64; 2] {
    [0.5 * (a[0] + b[0]), 0.5 * (a[1] + b[1])]
}

fn point_line_dist(p: [f64; 2], a: [f64; 2], b: [f64; 2]) -> f64 {
    let dx = b[0] - a[0];
    let dy = b[1] - a[1];
    let len = (dx * dx + dy * dy).sqrt();
    if len < 1e-12 {
        return ((p[0] - a[0]).powi(2) + (p[1] - a[1]).powi(2)).sqrt();
    }
    ((p[0] - a[0]) * dy - (p[1] - a[1]) * dx).abs() / len
}

/// Converts 2D closed contours (in CAD Y-up mm) into a watertight `CrossSection`,
/// resolving inner holes via either `EvenOdd` nesting parity or `NonZero` opposite-winding rules.
pub(crate) fn contours_to_cross_section(
    contours: Vec<Vec<[f64; 2]>>,
    even_odd: bool,
) -> fabio_core::CrossSection {
    use fabio_core::CrossSection;
    use manifold_rust::linalg::Vec2;

    let mut items: Vec<(f64, Vec<[f64; 2]>)> = contours
        .into_iter()
        .filter(|c| c.len() >= 3)
        .filter_map(|c| {
            let area = signed_area_2d(&c);
            (area.abs() > 1e-8).then_some((area, c))
        })
        .collect();

    if items.is_empty() {
        return CrossSection::new(Vec::new());
    }

    // Outer contours always have larger |area| than any hole inside them.
    items.sort_by(|a, b| b.0.abs().total_cmp(&a.0.abs()));

    let mut acc = CrossSection::new(Vec::new());
    for i in 0..items.len() {
        let (area_i, ref pts_i) = items[i];
        let sample = pts_i[0];

        let mut is_hole = false;
        if even_odd {
            let mut depth = 0usize;
            for (_, parent) in &items[..i] {
                if point_in_poly_2d(sample, parent) {
                    depth += 1;
                }
            }
            is_hole = depth % 2 == 1;
        } else {
            // Find innermost containing contour; opposite winding sign indicates a hole
            // (handles both CW-outer TrueType and CCW-outer OpenType/SVG seamlessly!).
            let mut parent_sign: Option<f64> = None;
            for (parent_area, parent) in &items[..i] {
                if point_in_poly_2d(sample, parent) {
                    parent_sign = Some(parent_area.signum());
                }
            }
            if let Some(ps) = parent_sign
                && ps * area_i.signum() < 0.0
            {
                is_hole = true;
            }
        }

        // CrossSection::new uses FillRule::Positive, so supply each contour CCW (positive area).
        let ccw: Vec<Vec2> = if area_i >= 0.0 {
            pts_i.iter().map(|&[x, y]| Vec2::new(x, y)).collect()
        } else {
            pts_i.iter().rev().map(|&[x, y]| Vec2::new(x, y)).collect()
        };
        let cs = CrossSection::new(vec![ccw]);
        if cs.is_empty() {
            continue;
        }
        acc = if is_hole {
            acc.difference(&cs)
        } else if acc.is_empty() {
            cs
        } else {
            acc.union(&cs)
        };
    }
    acc
}

fn signed_area_2d(pts: &[[f64; 2]]) -> f64 {
    let mut a = 0.0;
    for i in 0..pts.len() {
        let p0 = pts[i];
        let p1 = pts[(i + 1) % pts.len()];
        a += p0[0] * p1[1] - p1[0] * p0[1];
    }
    0.5 * a
}

fn point_in_poly_2d(p: [f64; 2], poly: &[[f64; 2]]) -> bool {
    let mut inside = false;
    let n = poly.len();
    let mut j = n - 1;
    for i in 0..n {
        let (xi, yi) = (poly[i][0], poly[i][1]);
        let (xj, yj) = (poly[j][0], poly[j][1]);
        if ((yi > p[1]) != (yj > p[1]))
            && (p[0] < (xj - xi) * (p[1] - yi) / ((yj - yi) + 1e-18) + xi)
        {
            inside = !inside;
        }
        j = i;
    }
    inside
}

#[cfg(test)]
mod tests {
    use super::*;
    use fabio_core::{BuildOutput, OnBed, Plate, Shape, UnitExt};

    #[test]
    fn ingests_svg_shapes_with_holes_and_transforms() {
        let svg = r#"
            <svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 100">
                <g transform="translate(50,50)">
                    <path fill-rule="evenodd" d="M -40 -40 H 40 V 40 H -40 Z M -15 -15 H 15 V 15 H -15 Z"/>
                </g>
            </svg>
        "#;
        let out = BuildOutput::eval(vec![], || {
            let imp = import_svg_str(svg, &SvgOptions::fit_width(40.mm())).expect("SVG parse");
            assert!((imp.size_mm[0] - 40.0).abs() < 0.2);
            let s = imp.extrude(4.mm());
            // Outer 40x40 (1600) minus inner 15x15 (225) = 1375 mm² * 4 mm = 5500 mm³
            assert!(
                (s.volume().as_mm3() - 5500.0).abs() < 150.0,
                "expected ~5500 mm³, got {}",
                s.volume().as_mm3()
            );
            BuildOutput::from_plate(Plate::new().place(s, OnBed))
        });
        assert!(out.plate.combined_manifold().volume() > 5000.0);
    }

    #[test]
    fn ingests_ascii_stl_and_obj_into_watertight_solids() {
        // Unit tetrahedron in ASCII STL
        let ascii_stl = r#"
solid tet
  facet normal 0 0 -1
    outer loop
      vertex 0 0 0
      vertex 0 10 0
      vertex 10 0 0
    endloop
  endfacet
  facet normal 0 -1 0
    outer loop
      vertex 0 0 0
      vertex 10 0 0
      vertex 0 0 10
    endloop
  endfacet
  facet normal -1 0 0
    outer loop
      vertex 0 0 0
      vertex 0 0 10
      vertex 0 10 0
    endloop
  endfacet
  facet normal 1 1 1
    outer loop
      vertex 10 0 0
      vertex 0 10 0
      vertex 0 0 10
    endloop
  endfacet
endsolid tet
"#;
        // 10x10x10 cube in Wavefront OBJ (quad faces -> fan-triangulated!)
        let obj = r#"
v 0 0 0
v 10 0 0
v 10 10 0
v 0 10 0
v 0 0 10
v 10 0 10
v 10 10 10
v 0 10 10
f 1 4 3 2
f 5 6 7 8
f 1 2 6 5
f 2 3 7 6
f 3 4 8 7
f 4 1 5 8
"#;
        let _ = BuildOutput::eval(vec![], || {
            let stl_mesh = import_stl_bytes(ascii_stl.as_bytes(), &MeshImportOptions::default())
                .expect("ASCII STL");
            // Volume of right tetrahedron (10*10*10)/6 = 166.67 mm³
            assert!(
                (stl_mesh.solid.volume().as_mm3() - 166.667).abs() < 1.0,
                "tet vol={}",
                stl_mesh.solid.volume().as_mm3()
            );

            let obj_mesh = import_obj_str(obj, &MeshImportOptions::default()).expect("OBJ cube");
            assert!(
                (obj_mesh.solid.volume().as_mm3() - 1000.0).abs() < 1.0,
                "cube vol={}",
                obj_mesh.solid.volume().as_mm3()
            );

            BuildOutput::from_plate(Plate::new().place(stl_mesh.solid, OnBed).place(
                obj_mesh.solid,
                fabio_core::Placement::RightOf { gap: 4.mm() },
            ))
        });
    }

    #[test]
    fn ingests_heightmap_grid_and_system_font_text() {
        let _ = BuildOutput::eval(vec![], || {
            let grid = vec![0.0, 0.5, 1.0, 0.5, 1.0, 0.5, 0.0, 0.5, 0.0];
            let hm = import_heightmap_grid(3, 3, &grid, &HeightmapOptions::default())
                .expect("heightmap");
            assert!(hm.solid.volume().as_mm3() > 1000.0);

            if let Ok(font) = Font::system_default() {
                let txt = text_solid(
                    &font,
                    "FABIO\n3D",
                    2.mm(),
                    &TextOptions {
                        size: 12.mm(),
                        bold_offset: 0.1.mm(),
                        ..TextOptions::default()
                    },
                )
                .expect("text solid");
                assert!(txt.volume().as_mm3() > 20.0);
            }
            BuildOutput::from_plate(Plate::new().place(hm.solid, OnBed))
        });
    }

    #[test]
    fn svg_skips_fill_none_artboard_and_malformed_meshes_error_cleanly() {
        // Icon SVG with an invisible fill="none" 100x100 artboard rect + small 20x20 filled square.
        let svg = r##"
            <svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 100">
                <rect width="100" height="100" fill="none"/>
                <rect x="40" y="40" width="20" height="20" fill="#000"/>
            </svg>
        "##;
        let _ = BuildOutput::eval(vec![], || {
            let imp = import_svg_str(svg, &SvgOptions::default()).expect("SVG parse");
            assert_eq!(imp.path_count, 1, "fill=none artboard rect must be skipped");
            assert!((imp.size_mm[0] - 20.0).abs() < 0.2);

            // Truncated binary STL and out-of-bounds OBJ index must return Err, not panic!
            let bad_stl = vec![0u8; 85];
            assert!(import_stl_bytes(&bad_stl, &MeshImportOptions::default()).is_err());
            assert!(import_obj_str("v 0 0 0\nf 1 2 99\n", &MeshImportOptions::default()).is_err());

            BuildOutput::from_plate(Plate::new().place(imp.extrude(2.mm()), OnBed))
        });
    }
}
