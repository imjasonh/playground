//! Globetrotter 3D Strategy Game — migrated & upgraded from `imjasonh/globetrotter` (`board.scad`).
//!
//! Preserves 100% of `board.scad`'s geometry and dimensions (1" side hollow snub dodecahedron,
//! 15/16" inner hollow, 1/8" × 1/16" magnet pockets on all 76 playable faces, 1" bottom bearing
//! socket, `slop = 0.15 mm`) while eliminating BOSL2 and all 16 hardcoded `$faceindex` magic
//! numbers and adding:
//!
//! 1. **Exact analytical Snub Dodecahedron** in pure Rust (60 chiral vertices, 12 regular
//!    pentagons, 80 equilateral triangles via $\xi^3 + 2\xi^2 - \phi^2 = 0$ and `Solid::hull_points`).
//! 2. **Topological playable-face selection**: rotates pentagon #0 flat onto `-Z` for the bearing
//!    socket and automatically excludes all 15 vertex-adjacent triangles around it.
//! 3. **Engraved HQ Pentagon rings**: subtle recessed pentagonal frames on all 11 HQ spaces so
//!    HQ pentagons read unmistakably in monochrome filament.
//! 4. **Printable split-hemisphere build plate**: splits the hollow globe at the equator with an
//!    integrated self-aligning rabbet collar, paired with a chamfered **Spinning Pedestal Stand**
//!    and all **6 magnetic game pieces** from `README.md` (`Rover`, `Factory`, `Space Port`,
//!    `Drill Cannon`, `Treasury`, `Fortification`).

use fabio::export::{ValidationLevel, export_3mf};
use fabio::prelude::*;
use fabio::rand;
use fabio::render::{ViewKind, render_assembly_single, render_sheet};
use fabio::verify::{DstMode, inspect_build, verify_procedural};
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::time::Instant;

const INCH: f64 = 25.4;

#[derive(Clone, Debug)]
struct GlobetrotterConfig {
    /// Edge length of the snub dodecahedron (default `25.4 mm` = 1 inch, matching `board.scad`).
    side_mm: f64,
    /// Inner hollow scale relative to `side_mm` (default `15.0 / 16.0`, ~3.4 mm wall).
    inner_ratio: f64,
    /// Fit clearance / slop in mm (default `0.15 mm`, matching `$slop = 0.15`).
    slop_mm: f64,
    /// Magnet diameter in mm (default `1/8" = 3.175 mm`).
    magnet_dia_mm: f64,
    /// Magnet pocket depth in mm (default `1/16" = 1.5875 mm`).
    magnet_depth_mm: f64,
    /// Bottom bearing socket diameter in mm (default `1" = 25.4 mm`).
    bearing_dia_mm: f64,
    /// Engrave recessed pentagonal border frames on all 11 playable HQ pentagons.
    engrave_hq_rings: bool,
    /// Split globe at the equator into printable Northern & Southern hemispheres on `Plate`.
    split_for_printing: bool,
}

impl Default for GlobetrotterConfig {
    fn default() -> Self {
        Self {
            side_mm: INCH,
            inner_ratio: 15.0 / 16.0,
            slop_mm: 0.15,
            magnet_dia_mm: INCH / 8.0,
            magnet_depth_mm: INCH / 16.0,
            bearing_dia_mm: INCH,
            engrave_hq_rings: true,
            split_for_printing: true,
        }
    }
}

// ---------------------------------------------------------------------------
// 1. Exact Analytical Snub Dodecahedron (60 vertices, 12 pentagons, 80 tris)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct PolyFace {
    verts: Vec<usize>,
    centroid: [f64; 3],
    normal: [f64; 3],
}

#[derive(Clone, Debug)]
struct SnubDodecahedron {
    verts: Vec<[f64; 3]>,
    faces: Vec<PolyFace>,
    bottom_pentagon_idx: usize,
    playable_face_indices: Vec<usize>,
    circumradius: f64,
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

fn norm3(v: [f64; 3]) -> f64 {
    dot3(v, v).sqrt()
}

fn unit3(v: [f64; 3]) -> [f64; 3] {
    let l = norm3(v).max(1e-12);
    [v[0] / l, v[1] / l, v[2] / l]
}

fn dist3(a: [f64; 3], b: [f64; 3]) -> f64 {
    norm3([a[0] - b[0], a[1] - b[1], a[2] - b[2]])
}

/// Computes an exact 3×3 rotation matrix mapping unit vector `from` to unit vector `to`.
fn rotation_matrix_from_to(from: [f64; 3], to: [f64; 3]) -> [[f64; 3]; 3] {
    let f = unit3(from);
    let t = unit3(to);
    let c = dot3(f, t).clamp(-1.0, 1.0);
    if c > 1.0 - 1e-12 {
        return [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]];
    }
    if c < -1.0 + 1e-12 {
        // 180° rotation around an orthogonal axis
        let ortho = if f[0].abs() < 0.9 {
            unit3(cross3(f, [1.0, 0.0, 0.0]))
        } else {
            unit3(cross3(f, [0.0, 1.0, 0.0]))
        };
        let [x, y, z] = ortho;
        return [
            [2.0 * x * x - 1.0, 2.0 * x * y, 2.0 * x * z],
            [2.0 * y * x, 2.0 * y * y - 1.0, 2.0 * y * z],
            [2.0 * z * x, 2.0 * z * y, 2.0 * z * z - 1.0],
        ];
    }
    let v = cross3(f, t);
    let s = norm3(v);
    let k = (1.0 - c) / (s * s);
    let [vx, vy, vz] = v;
    [
        [
            1.0 + k * (-vy * vy - vz * vz),
            -vz + k * vx * vy,
            vy + k * vx * vz,
        ],
        [
            vz + k * vx * vy,
            1.0 + k * (-vx * vx - vz * vz),
            -vx + k * vy * vz,
        ],
        [
            -vy + k * vx * vz,
            vx + k * vy * vz,
            1.0 + k * (-vx * vx - vy * vy),
        ],
    ]
}

fn mat3_mul(m: &[[f64; 3]; 3], v: [f64; 3]) -> [f64; 3] {
    [
        m[0][0] * v[0] + m[0][1] * v[1] + m[0][2] * v[2],
        m[1][0] * v[0] + m[1][1] * v[1] + m[1][2] * v[2],
        m[2][0] * v[0] + m[2][1] * v[1] + m[2][2] * v[2],
    ]
}

/// Converts a unit target direction `n` (where we want local `+Z` to point) into
/// intrinsic XYZ Euler degrees `[rx, ry, rz]` matching `Shape::rotate(rx, ry, rz)`.
fn euler_deg_for_z_axis(n: [f64; 3]) -> [f64; 3] {
    let u = unit3(n);
    // Applying Rz(rz) * Ry(ry) * Rx(rx) to [0, 0, 1]:
    // With rx = 0: Ry(ry) * [0,0,1] = [sin(ry), 0, cos(ry)],
    // then Rz(rz) gives [sin(ry)*cos(rz), sin(ry)*sin(rz), cos(ry)].
    let ry = u[2].clamp(-1.0, 1.0).acos();
    let rz = if ry.sin().abs() > 1e-9 {
        u[1].atan2(u[0])
    } else {
        0.0
    };
    [0.0, ry.to_degrees(), rz.to_degrees()]
}

fn build_snub_dodecahedron(side_mm: f64) -> SnubDodecahedron {
    let phi = 0.5 * (1.0 + 5.0_f64.sqrt());
    // Solve xi^3 - 2*xi - phi = 0 via Newton-Raphson (xi ≈ 1.7155614996973676).
    let mut xi = 1.7155614996973676_f64;
    for _ in 0..12 {
        let f = xi * xi * xi - 2.0 * xi - phi;
        let df = 3.0 * xi * xi - 2.0;
        xi -= f / df;
    }

    let alpha = xi - 1.0 / xi;
    let beta = xi * phi + phi * phi + phi / xi;

    let seeds: [[f64; 3]; 5] = [
        [2.0 * alpha, 2.0, 2.0 * beta],
        [
            alpha + beta / phi + phi,
            -alpha * phi + beta + 1.0 / phi,
            alpha / phi + beta * phi - 1.0,
        ],
        [
            -alpha / phi + beta * phi + 1.0,
            -alpha + beta / phi - phi,
            alpha * phi + beta - 1.0 / phi,
        ],
        [
            -alpha / phi + beta * phi - 1.0,
            alpha - beta / phi - phi,
            alpha * phi + beta + 1.0 / phi,
        ],
        [
            alpha + beta / phi - phi,
            alpha * phi - beta + 1.0 / phi,
            alpha / phi + beta * phi + 1.0,
        ],
    ];

    // 3 cyclic (even) permutations × 4 even-minus-sign combos × 5 families = 60 exact chiral vertices.
    let even_signs: [[f64; 3]; 4] = [
        [1.0, 1.0, 1.0],
        [1.0, -1.0, -1.0],
        [-1.0, 1.0, -1.0],
        [-1.0, -1.0, 1.0],
    ];
    let mut raw_verts = Vec::with_capacity(60);
    for s in seeds {
        let perms = [[s[0], s[1], s[2]], [s[1], s[2], s[0]], [s[2], s[0], s[1]]];
        for p in perms {
            for sg in even_signs {
                raw_verts.push([p[0] * sg[0], p[1] * sg[1], p[2] * sg[2]]);
            }
        }
    }
    assert_eq!(
        raw_verts.len(),
        60,
        "snub dodecahedron must have 60 vertices"
    );

    // Normalize edge length to `side_mm`.
    let mut min_edge = f64::INFINITY;
    for i in 0..raw_verts.len() {
        for j in (i + 1)..raw_verts.len() {
            let d = dist3(raw_verts[i], raw_verts[j]);
            if d < min_edge {
                min_edge = d;
            }
        }
    }
    let scale = side_mm / min_edge;
    let mut verts: Vec<[f64; 3]> = raw_verts
        .into_iter()
        .map(|v| [v[0] * scale, v[1] * scale, v[2] * scale])
        .collect();

    // Build exact adjacency graph (each vertex has degree 5).
    let edge_tol = side_mm * 0.02;
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); 60];
    for i in 0..60 {
        for j in (i + 1)..60 {
            if (dist3(verts[i], verts[j]) - side_mm).abs() < edge_tol {
                adj[i].push(j);
                adj[j].push(i);
            }
        }
    }
    for (i, nbrs) in adj.iter().enumerate() {
        assert_eq!(nbrs.len(), 5, "vertex {i} should have degree 5");
    }

    // Extract all 80 triangular faces (3-cycles) and all 12 pentagonal faces (chordless planar 5-cycles).
    let mut tri_keys: BTreeSet<[usize; 3]> = BTreeSet::new();
    for i in 0..60 {
        for &j in &adj[i] {
            if j <= i {
                continue;
            }
            for &k in &adj[j] {
                if k <= j {
                    continue;
                }
                if adj[i].contains(&k) {
                    tri_keys.insert([i, j, k]);
                }
            }
        }
    }
    assert_eq!(
        tri_keys.len(),
        80,
        "snub dodecahedron must have 80 triangles"
    );

    // Extract the 12 regular pentagons: for each directed edge (u -> v), find the unique
    // face-walk turning maximally around the outward normal where the next neighbor is NOT
    // adjacent to u (skipping the triangle side).
    let mut pent_keys: BTreeSet<Vec<usize>> = BTreeSet::new();
    let mut pent_loops: Vec<Vec<usize>> = Vec::new();
    for u in 0..60 {
        for &v in &adj[u] {
            // Count how many common neighbors u and v share:
            // In a snub dodecahedron, an edge between two triangles has 2 common neighbors;
            // an edge bordering a pentagon has ONLY 1 common neighbor!
            let common = adj[u].iter().filter(|x| adj[v].contains(x)).count();
            if common != 1 {
                continue;
            }
            // Walk the unique pentagon boundary starting from u -> v!
            let mut cycle = vec![u, v];
            let mut prev = u;
            let mut curr = v;
            while cycle.len() < 5 {
                let next_opt = adj[curr].iter().copied().find(|&w| {
                    w != prev
                        && !adj[prev].contains(&w)
                        && adj[curr].iter().filter(|x| adj[w].contains(x)).count() == 1
                });
                let Some(next) = next_opt else {
                    break;
                };
                cycle.push(next);
                prev = curr;
                curr = next;
            }
            if cycle.len() == 5 && adj[curr].contains(&u) {
                let mut sorted = cycle.clone();
                sorted.sort_unstable();
                if pent_keys.insert(sorted) {
                    pent_loops.push(cycle);
                }
            }
        }
    }
    assert_eq!(
        pent_loops.len(),
        12,
        "snub dodecahedron must have 12 pentagons"
    );

    // Rotate the polyhedron so pentagon #0 sits perfectly flat on -Z (normal = [0, 0, -1])!
    let p0_centroid = {
        let mut c = [0.0; 3];
        for &vi in &pent_loops[0] {
            c[0] += verts[vi][0];
            c[1] += verts[vi][1];
            c[2] += verts[vi][2];
        }
        [c[0] / 5.0, c[1] / 5.0, c[2] / 5.0]
    };
    let rot_m = rotation_matrix_from_to(unit3(p0_centroid), [0.0, 0.0, -1.0]);
    for v in &mut verts {
        *v = mat3_mul(&rot_m, *v);
    }

    let make_face = |idxs: Vec<usize>, vs: &[[f64; 3]]| -> PolyFace {
        let n = idxs.len() as f64;
        let mut c = [0.0; 3];
        for &i in &idxs {
            c[0] += vs[i][0];
            c[1] += vs[i][1];
            c[2] += vs[i][2];
        }
        let centroid = [c[0] / n, c[1] / n, c[2] / n];
        let normal = unit3(centroid);
        PolyFace {
            verts: idxs,
            centroid,
            normal,
        }
    };

    let mut faces = Vec::with_capacity(92);
    for p in pent_loops {
        faces.push(make_face(p, &verts));
    }
    for t in tri_keys {
        faces.push(make_face(t.to_vec(), &verts));
    }

    // Bottom pentagon is index 0 (outward normal [0, 0, -1]).
    let bottom_pentagon_idx = 0usize;
    let bottom_verts: BTreeSet<usize> = faces[bottom_pentagon_idx].verts.iter().copied().collect();

    // Exclude the bottom pentagon + all 15 triangles sharing at least 1 vertex with it
    // (16 non-playable faces total, matching board.scad's 16 excluded $faceindex entries!).
    let mut playable_face_indices = Vec::new();
    for (idx, f) in faces.iter().enumerate() {
        let touches_bottom = f.verts.iter().any(|v| bottom_verts.contains(v));
        if !touches_bottom {
            playable_face_indices.push(idx);
        }
    }
    assert_eq!(
        playable_face_indices.len(),
        76,
        "expected 76 playable faces (11 HQ pentagons + 65 triangles)"
    );

    let circumradius = norm3(verts[0]);
    SnubDodecahedron {
        verts,
        faces,
        bottom_pentagon_idx,
        playable_face_indices,
        circumradius,
    }
}

// ---------------------------------------------------------------------------
// 2. Hollow Magnetic Planet Board + Engraved HQ Pentagon Rings
// ---------------------------------------------------------------------------

fn build_globetrotter_planet(cfg: &GlobetrotterConfig, sd: &SnubDodecahedron) -> Solid {
    let outer = Solid::hull_points(&sd.verts).named("snub_dodecahedron_outer");
    let inner_verts: Vec<[f64; 3]> = sd
        .verts
        .iter()
        .map(|&v| {
            [
                v[0] * cfg.inner_ratio,
                v[1] * cfg.inner_ratio,
                v[2] * cfg.inner_ratio,
            ]
        })
        .collect();
    let inner = Solid::hull_points(&inner_verts)
        .as_void()
        .named("snub_dodecahedron_hollow");

    let mut cutouts = vec![inner];

    // 1. Magnet pockets on all 76 playable faces (normal-aligned, exact centroid placement).
    let mag_dia = cfg.magnet_dia_mm + cfg.slop_mm;
    let mag_depth = cfg.magnet_depth_mm + cfg.slop_mm;
    let mag_h = mag_depth + 1.2; // overshoot outward cleanly
    let base_mag = hole_segments(mag_dia.mm().dia(), mag_h.mm(), 24);

    // Subtle recessed HQ pentagon ring cutter (for the 11 playable HQ pentagons).
    let hq_outer_r = cfg.side_mm * 0.52;
    let hq_inner_r = hq_outer_r - 0.75;
    let hq_ring_sec = section_difference(
        &regular_polygon_section(5, hq_outer_r.mm(), 0.deg()),
        &[regular_polygon_section(5, hq_inner_r.mm(), 0.deg())],
    );
    let hq_groove_d = 0.55;
    let base_hq_ring = extrude_void(&hq_ring_sec, (hq_groove_d + 1.0).mm()).translate(
        0.mm(),
        0.mm(),
        (-hq_groove_d).mm(),
    );

    for &fidx in &sd.playable_face_indices {
        let face = &sd.faces[fidx];
        let [rx, ry, rz] = euler_deg_for_z_axis(face.normal);
        // Center of magnet cylinder offset outward by `(mag_h/2 - mag_depth)` along face.normal
        // so the pocket floor sits at exact `mag_depth` below the face plane.
        let shift = 0.5 * mag_h - mag_depth;
        let px = face.centroid[0] + face.normal[0] * shift;
        let py = face.centroid[1] + face.normal[1] * shift;
        let pz = face.centroid[2] + face.normal[2] * shift;
        cutouts.push(
            base_mag
                .rotate(rx.deg(), ry.deg(), rz.deg())
                .translate(px.mm(), py.mm(), pz.mm())
                .named("magnet_pocket"),
        );

        if cfg.engrave_hq_rings && face.verts.len() == 5 {
            cutouts.push(
                base_hq_ring
                    .rotate(rx.deg(), ry.deg(), rz.deg())
                    .translate(
                        face.centroid[0].mm(),
                        face.centroid[1].mm(),
                        face.centroid[2].mm(),
                    )
                    .named("hq_pentagon_ring"),
            );
        }
    }

    // 2. Bottom bearing socket centered on the bottom pentagon (normal = [0, 0, -1]).
    let bottom = &sd.faces[sd.bottom_pentagon_idx];
    let bearing_dia = cfg.bearing_dia_mm + cfg.slop_mm;
    let bearing_cut = hole_segments(bearing_dia.mm().dia(), (cfg.side_mm * 0.9).mm(), 48)
        .translate(
            bottom.centroid[0].mm(),
            bottom.centroid[1].mm(),
            bottom.centroid[2].mm(),
        )
        .named("bearing_socket");
    cutouts.push(bearing_cut);

    outer.subtract_all(&cutouts).named("globetrotter_planet")
}

/// Splits the hollow planet at `Z = 0` into printable Northern and Southern hemispheres,
/// adding a self-aligning internal rabbet step collar on the Northern hemisphere so the two
/// halves press-fit cleanly together.
fn split_planet_hemispheres(
    planet: Solid,
    sd: &SnubDodecahedron,
    cfg: &GlobetrotterConfig,
) -> (Solid, Solid) {
    let span = sd.circumradius * 2.4;
    let north_box =
        cuboid(span.mm(), span.mm(), span.mm()).translate(0.mm(), 0.mm(), (0.5 * span).mm());
    let south_box =
        cuboid(span.mm(), span.mm(), span.mm()).translate(0.mm(), 0.mm(), (-0.5 * span).mm());

    let mut north = planet.intersect(north_box).named("planet_north_hemisphere");
    let south = planet.intersect(south_box).named("planet_south_hemisphere");

    // Self-aligning internal rabbet collar on the Northern hemisphere (`0.30 mm` clearance)
    // anchored cleanly into the Northern inner wall and protruding 2.0 mm downward into South!
    let r_lip = sd.circumradius * cfg.inner_ratio * 0.91 - 0.30;
    if r_lip > 15.0 {
        let anchor_sec = section_difference(
            &circle_section((sd.circumradius * 1.02).mm().rad(), 48),
            &[circle_section((r_lip - 2.2).mm().rad(), 48)],
        );
        // Clip the solid anchor ring to `outer` (convex hull of `sd.verts`) so it
        // spans from the inner wall seamlessly to `r_lip` without poking outside the shell.
        let outer_hull = Solid::hull_points(&sd.verts);
        let anchor_ring = extrude(&anchor_sec, 2.6.mm())
            .intersect(outer_hull)
            .named("equator_collar_web");
        let lip_sec = section_difference(
            &circle_section(r_lip.mm().rad(), 48),
            &[circle_section((r_lip - 2.2).mm().rad(), 48)],
        );
        let lip = extrude(&lip_sec, 4.2.mm())
            .translate(0.mm(), 0.mm(), (-2.0).mm())
            .named("equator_alignment_lip");
        north = Solid::union_all(&[north, anchor_ring, lip]).named("planet_north_hemisphere");
    }

    (north, south)
}

// ---------------------------------------------------------------------------
// 3. Spinning Pedestal Stand + 6 Magnetic Game Pieces (from README.md)
// ---------------------------------------------------------------------------

fn build_spinning_stand(cfg: &GlobetrotterConfig) -> Solid {
    let base_r = (cfg.bearing_dia_mm * 1.45).max(32.0);
    let base = elephants_foot_extrude(
        &regular_polygon_section(8, base_r.mm(), 22.5.deg()),
        6.0.mm(),
        0.4.mm(),
    )
    .named("stand_base");
    let riser = cylinder_tapered(
        (base_r * 0.65).mm().rad(),
        (cfg.bearing_dia_mm * 0.45).mm().rad(),
        16.mm(),
        24,
    )
    .translate(0.mm(), 0.mm(), 13.5.mm())
    .named("stand_riser");
    // Bearing hub post sized for the bottom 1" bearing socket (`diameter = bearing_dia - clearance`).
    let hub_dia = cfg.bearing_dia_mm - cfg.slop_mm * 2.0 - 0.4;
    let hub = cylinder_segments(hub_dia.mm().dia(), 10.mm(), 36)
        .translate(0.mm(), 0.mm(), 26.0.mm())
        .named("stand_bearing_hub");
    Solid::union_all(&[base, riser, hub])
        .align(Align::Bottom, Bed::z0())
        .named("globetrotter_stand")
}

/// Builds a magnetic base puck (with a `1/8"` magnet pocket in its bottom) for any game piece.
fn magnetic_piece_base(radius_mm: f64, height_mm: f64, cfg: &GlobetrotterConfig) -> Solid {
    let base = elephants_foot_extrude(
        &circle_section(radius_mm.mm().rad(), 24),
        height_mm.mm(),
        0.25.mm(),
    );
    let mag_dia = cfg.magnet_dia_mm + cfg.slop_mm;
    let mag_depth = cfg.magnet_depth_mm + cfg.slop_mm;
    let pocket = hole_segments(mag_dia.mm().dia(), (mag_depth + 0.4).mm(), 24).translate(
        0.mm(),
        0.mm(),
        (0.5 * mag_depth - 0.2).mm(),
    );
    base.subtract(pocket)
}

fn build_game_pieces(cfg: &GlobetrotterConfig) -> Vec<Solid> {
    // 1. Rover (low-slung planetary explorer with twin side pods + sensor dome)
    let rover = {
        let base = magnetic_piece_base(6.5, 3.0, cfg);
        let hull = cuboid(7.0.mm(), 10.0.mm(), 4.2.mm()).translate(0.mm(), 0.mm(), 4.8.mm());
        let dome = cylinder_tapered(2.8.mm().rad(), 1.2.mm().rad(), 3.6.mm(), 16).translate(
            0.mm(),
            (-1.0).mm(),
            8.4.mm(),
        );
        let dish = cylinder_tapered(1.0.mm().rad(), 2.2.mm().rad(), 2.2.mm(), 12).translate(
            0.mm(),
            2.4.mm(),
            7.8.mm(),
        );
        Solid::union_all(&[base, hull, dome, dish]).named("piece_rover")
    };

    // 2. Factory (industrial foundry with twin tall smokestacks)
    let factory = {
        let base = magnetic_piece_base(8.5, 3.2, cfg);
        let hall = cuboid(11.0.mm(), 9.0.mm(), 7.0.mm()).translate(0.mm(), 0.mm(), 6.4.mm());
        let stack1 = cylinder_segments(1.5.mm().rad(), 9.0.mm(), 16).translate(
            (-3.2).mm(),
            (-2.2).mm(),
            13.5.mm(),
        );
        let stack2 = cylinder_segments(1.5.mm().rad(), 7.0.mm(), 16).translate(
            3.2.mm(),
            (-2.2).mm(),
            12.5.mm(),
        );
        Solid::union_all(&[base, hall, stack1, stack2]).named("piece_factory")
    };

    // 3. Space Port (octagonal launch pad + slender launch spire)
    let spaceport =
        {
            let base = magnetic_piece_base(8.5, 3.2, cfg);
            let pad = extrude(&regular_polygon_section(8, 7.2.mm(), 22.5.deg()), 3.0.mm())
                .translate(0.mm(), 0.mm(), 3.0.mm());
            let rocket = cylinder_tapered(3.2.mm().rad(), 0.7.mm().rad(), 14.0.mm(), 16).translate(
                0.mm(),
                0.mm(),
                12.5.mm(),
            );
            Solid::union_all(&[base, pad, rocket]).named("piece_spaceport")
        };

    // 4. Drill Cannon (armored octagonal turret + heavy orbital bore)
    let cannon = {
        let base = magnetic_piece_base(8.5, 3.2, cfg);
        let turret = cylinder_tapered(6.8.mm().rad(), 4.6.mm().rad(), 6.5.mm(), 8).translate(
            0.mm(),
            0.mm(),
            6.2.mm(),
        );
        let barrel = cylinder_tapered(2.8.mm().rad(), 1.9.mm().rad(), 12.0.mm(), 16).translate(
            0.mm(),
            0.mm(),
            15.0.mm(),
        );
        Solid::union_all(&[base, turret, barrel]).named("piece_drill_cannon")
    };

    // 5. Treasury (stepped ziggurat vault)
    let treasury = {
        let base = magnetic_piece_base(8.5, 3.2, cfg);
        let tier1 = cuboid(11.5.mm(), 11.5.mm(), 4.5.mm()).translate(0.mm(), 0.mm(), 5.2.mm());
        let tier2 = cuboid(8.2.mm(), 8.2.mm(), 4.2.mm()).translate(0.mm(), 0.mm(), 9.3.mm());
        let crown = cylinder_tapered(4.2.mm().rad(), 1.2.mm().rad(), 3.6.mm(), 4)
            .rotate(0.deg(), 0.deg(), 45.deg())
            .translate(0.mm(), 0.mm(), 13.0.mm());
        Solid::union_all(&[base, tier1, tier2, crown]).named("piece_treasury")
    };

    // 6. Fortification (low sloped hexagonal bastion bunker)
    let fortification = {
        let base = magnetic_piece_base(6.5, 2.8, cfg);
        let bunker = cylinder_tapered(6.2.mm().rad(), 4.4.mm().rad(), 5.2.mm(), 6).translate(
            0.mm(),
            0.mm(),
            5.2.mm(),
        );
        Solid::union_all(&[base, bunker]).named("piece_fortification")
    };

    vec![rover, factory, spaceport, cannon, treasury, fortification]
}

// ---------------------------------------------------------------------------
// 4. Procedural DST Entrypoint & Side-by-Side Hero Renders
// ---------------------------------------------------------------------------

fn build_globetrotter_dst() -> BuildOutput {
    random_part("globetrotter_dst", || {
        let side_mm = [20.0, 25.4][rand::int("side", 0..=1) as usize];
        let engrave_hq = rand::bool("engrave_hq_rings");
        let split = rand::bool("split_for_printing");

        let cfg = GlobetrotterConfig {
            side_mm,
            bearing_dia_mm: side_mm,
            engrave_hq_rings: engrave_hq,
            split_for_printing: split,
            ..GlobetrotterConfig::default()
        };
        let sd = build_snub_dodecahedron(cfg.side_mm);
        let planet = build_globetrotter_planet(&cfg, &sd);
        let stand = build_spinning_stand(&cfg);

        let asm = Assembly::new()
            .add_solid(stand, RigidTransform::IDENTITY)
            .add_solid(
                planet,
                RigidTransform::translation(0.mm(), 0.mm(), (sd.circumradius + 20.0).mm()),
            );

        let plate = if cfg.split_for_printing {
            let (north, south) = split_planet_hemispheres(planet, &sd, &cfg);
            let north_bed = north.rotate(180.deg(), 0.deg(), 0.deg());
            let p = Plate::new()
                .place(north_bed, OnBed)
                .place(south, Placement::RightOf { gap: 8.mm() });
            check!(
                north_bed,
                [
                    watertight(),
                    single_shell(),
                    no_floating_shells(),
                    fits_bed()
                ]
            );
            check!(
                south,
                [
                    watertight(),
                    single_shell(),
                    no_floating_shells(),
                    fits_bed()
                ]
            );
            p
        } else {
            let p = Plate::new().place(planet, OnBed);
            check!(
                planet,
                [
                    watertight(),
                    single_shell(),
                    no_floating_shells(),
                    tip_stability(4.mm()),
                    fits_bed(),
                ]
            );
            p
        };

        BuildOutput::new(asm, plate)
    })
}

fn main() {
    let mut printer = fdm::default_04mm();
    printer.bed_size = [256.mm(), 256.mm(), 256.mm()];

    // 1. Exhaustive 8-state DST across scales, HQ ring engraving, and split/whole modes!
    let t0 = Instant::now();
    let p_clone = printer.clone();
    let dst = verify_procedural(
        move || with_printer(p_clone.clone(), build_globetrotter_dst),
        &printer,
        64,
        false,
    );
    println!(
        "globetrotter DST: {:?} passed={} states_verified={}/{} in {:.2}s",
        dst.mode,
        dst.passed,
        dst.states_verified,
        dst.estimated_cardinality,
        t0.elapsed().as_secs_f64()
    );
    if !dst.passed {
        if let Some(fail) = &dst.first_failure {
            eprintln!("FIRST FAILURE choices={:?}:", fail.choices);
            for out in &fail.report.outcomes {
                if out.is_fail() {
                    eprintln!("  FAIL {}: {}", out.check_name, out.message);
                }
            }
        }
        std::process::exit(1);
    }
    assert_eq!(dst.mode, DstMode::Exhaustive);
    assert_eq!(dst.states_verified, 8);

    // 2. Render flagship 1"-side assembled planet (top + bottom) & printable split plate + pieces!
    let docs_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/examples");
    let out_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/examples");

    let cfg = GlobetrotterConfig::default();
    let tv = Instant::now();
    let full = with_printer(printer.clone(), || {
        BuildOutput::eval(vec![], || {
            let sd = build_snub_dodecahedron(cfg.side_mm);
            let planet = build_globetrotter_planet(&cfg, &sd);
            let (north, south) = split_planet_hemispheres(planet, &sd, &cfg);
            let stand = build_spinning_stand(&cfg);
            let pieces = build_game_pieces(&cfg);

            // Assembled globe alone (for direct 1:1 visual comparison with board.stl)
            let asm = Assembly::new().add_solid(planet, RigidTransform::IDENTITY);

            // Printable build plate: Northern & Southern hemispheres flat equator-down + Stand + 6 pieces!
            let mut plate = Plate::new()
                .place(north.rotate(180.deg(), 0.deg(), 0.deg()), OnBed)
                .place(south, Placement::RightOf { gap: 8.mm() })
                .place(
                    stand,
                    Placement::Exact(RigidTransform::translation(0.mm(), 82.mm(), 0.mm())),
                );
            for (idx, piece) in pieces.into_iter().enumerate() {
                let px = 56.0 + (idx as f64) * 24.0;
                plate = plate.place(
                    piece,
                    Placement::Exact(RigidTransform::translation(px.mm(), 82.mm(), 0.mm())),
                );
            }
            BuildOutput::new(asm, plate)
        })
    });
    let info = inspect_build(&full, Some(10.0));
    println!(
        "globetrotter full kit: parts={} plate={:.1}x{:.1}x{:.1}mm vol={:.0}mm3 tris={} ({:.0}ms)",
        info.part_count,
        info.size_mm[0],
        info.size_mm[1],
        info.size_mm[2],
        info.volume_mm3,
        info.triangle_count,
        tv.elapsed().as_secs_f64() * 1000.0
    );

    // Top-iso and bottom-iso (flipped 180° around X) hero views of the planet!
    render_assembly_single(
        &full,
        ViewKind::Iso,
        None,
        960,
        docs_dir.join("globetrotter_hero_planet_iso.png"),
    )
    .expect("planet top iso should succeed");

    let mut bottom_asm = full.assembly.clone();
    for inst in &mut bottom_asm.solids {
        inst.manifold = std::sync::Arc::new(inst.manifold.rotate(180.0, 0.0, 0.0));
    }
    let bottom_out = BuildOutput::new(bottom_asm, full.plate.clone());
    render_assembly_single(
        &bottom_out,
        ViewKind::Iso,
        None,
        960,
        docs_dir.join("globetrotter_hero_planet_bottom.png"),
    )
    .expect("planet bottom iso should succeed");

    // 4-view sheet of the printable split-hemisphere plate + stand + 6 magnetic game pieces!
    render_sheet(
        &full,
        None,
        None,
        1024,
        docs_dir.join("globetrotter_plate_kit.png"),
    )
    .expect("kit plate sheet should succeed");

    let threemf = out_dir.join("globetrotter_kit.3mf");
    let exp = export_3mf(&full.plate, &threemf, ValidationLevel::Paranoid)
        .expect("Paranoid 3MF export should succeed");
    println!(
        "wrote {} ({} bytes, {} objects, {} tris)",
        threemf.display(),
        exp.bytes,
        exp.object_count,
        exp.triangle_count
    );
}
