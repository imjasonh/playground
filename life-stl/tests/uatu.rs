//! Properties of the voxel mesher, over volumes that uatu draws.
//!
//! Run under uatu, which tries many volumes and shrinks a failing one:
//!
//! ```sh
//! CARGO_TARGET_WASM32_WASIP1_RUNNER="$PWD/../uatu/target/release/uatu exec" \
//!   cargo test --target wasm32-wasip1 --test uatu
//! ```
//!
//! Plain `cargo test` runs each property once on a random volume.

use std::collections::HashMap;

use life_stl::mesh::triangles_from_volume;
use life_stl::volume::{CellKind, Volume};

/// Draws a volume of up to 4×4×4 cells.
fn draw_volume() -> Volume {
    let mut v = Volume::new(uatu::range(1..=4), uatu::range(1..=4), uatu::range(1..=4));
    for z in 0..v.depth {
        for y in 0..v.height {
            for x in 0..v.width {
                let kind = *uatu::pick(&[CellKind::Empty, CellKind::Life, CellKind::Base]);
                v.set(x, y, z, kind);
            }
        }
    }
    v
}

fn solid_count(v: &Volume) -> usize {
    let mut n = 0;
    for z in 0..v.depth {
        for y in 0..v.height {
            for x in 0..v.width {
                n += usize::from(v.is_solid(x, y, z));
            }
        }
    }
    n
}

/// Reports whether two solid cells touch along an edge but share no face,
/// which makes an edge that four faces meet at.
fn has_edge_only_contact(v: &Volume) -> bool {
    let solid = |x: usize, y: usize, z: usize| v.is_solid(x, y, z);
    for z in 0..v.depth {
        for y in 0..v.height {
            for x in 0..v.width {
                if x + 1 < v.width && y + 1 < v.height {
                    let (a, b, c, d) = (
                        solid(x, y, z),
                        solid(x + 1, y + 1, z),
                        solid(x + 1, y, z),
                        solid(x, y + 1, z),
                    );
                    if (a && b && !c && !d) || (c && d && !a && !b) {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// A vertex with each coordinate in units of 1/1024 mm, so that equal
/// corners compare equal.
fn key(v: &stl_io::Vertex) -> [i64; 3] {
    [0, 1, 2].map(|i| (f64::from(v[i]) * 1024.0).round() as i64)
}

#[test]
fn mesh_is_closed_and_consistently_wound() {
    let v = draw_volume();
    let cell_mm = *uatu::pick(&[1.0f32, 0.5, 2.0]);
    let tris = triangles_from_volume(&v, cell_mm);

    // In a closed, consistently wound mesh, each edge a→b is matched by an
    // edge b→a in a neighboring triangle.
    let mut edges: HashMap<([i64; 3], [i64; 3]), i64> = HashMap::new();
    for t in &tris {
        for i in 0..3 {
            let (a, b) = (key(&t.vertices[i]), key(&t.vertices[(i + 1) % 3]));
            *edges.entry((a.min(b), a.max(b))).or_default() += if a < b { 1 } else { -1 };
        }
    }
    let open = edges.iter().find(|(_, &n)| n != 0);
    uatu::always!(
        "edges_pair_up",
        open.is_none(),
        "edge {:?} is unmatched in a {}x{}x{} volume",
        open,
        v.width,
        v.height,
        v.depth
    );
    uatu::sometimes("edge_only_contact", has_edge_only_contact(&v));
}

#[test]
fn mesh_encloses_the_solid_cells() {
    let v = draw_volume();
    let cell_mm = *uatu::pick(&[1.0f32, 0.5, 2.0]);
    let tris = triangles_from_volume(&v, cell_mm);

    // The divergence theorem: the signed volumes of the tetrahedra from the
    // origin to each triangle sum to the enclosed volume.
    let volume: f64 = tris
        .iter()
        .map(|t| {
            let [a, b, c] = t.vertices.map(|p| [0, 1, 2].map(|i| f64::from(p[i])));
            let cross = [
                b[1] * c[2] - b[2] * c[1],
                b[2] * c[0] - b[0] * c[2],
                b[0] * c[1] - b[1] * c[0],
            ];
            (a[0] * cross[0] + a[1] * cross[1] + a[2] * cross[2]) / 6.0
        })
        .sum();
    let want = solid_count(&v) as f64 * f64::from(cell_mm).powi(3);
    uatu::always!(
        "volume_matches_cells",
        (volume - want).abs() < 1e-6,
        "mesh volume {volume}, want {want}"
    );

    for t in &tris {
        let [a, b, c] = t.vertices.map(|p| [0, 1, 2].map(|i| f64::from(p[i])));
        let (u, w) = (
            [0, 1, 2].map(|i| b[i] - a[i]),
            [0, 1, 2].map(|i| c[i] - a[i]),
        );
        let cross = [
            u[1] * w[2] - u[2] * w[1],
            u[2] * w[0] - u[0] * w[2],
            u[0] * w[1] - u[1] * w[0],
        ];
        let dot: f64 = (0..3).map(|i| cross[i] * f64::from(t.normal[i])).sum();
        uatu::always!(
            "normal_follows_winding",
            dot > 0.0,
            "triangle {:?} winds against its normal {:?}",
            t.vertices,
            t.normal
        );
    }
    uatu::sometimes("empty_volume", tris.is_empty());
}
