//! Physics-driven Voronoi fracturing, artillery blast impulse, gravity settling,
//! and FDM print-ready rubble fusion for `fabio` solids using `rapier3d-f64`.
//!
//! Pipeline:
//! 1. Split an intact [`Solid`] into a static standing structure and a blast-fracture
//!    zone around one or more artillery impact epicenters.
//! 2. Partition the fracture zone into watertight 3D Voronoi masonry cells (biased
//!    along horizontal stone courses) via exact convex half-space clipping + Manifold CSG.
//! 3. Simulate the blast impulse, tumbling collisions, and gravity settling in
//!    deterministic `rapier3d-f64` rigid-body physics (in SI meters, concrete density).
//! 4. Filter out out-of-footprint or unsupported floating debris, fuse settled rubble
//!    solidly onto the standing ruin / build plate with `<= 45°` scree skirts where
//!    needed, and trim cleanly at `Z = 0` so the resulting ruin is watertight and
//!    ready for FDM 3D printing.

use std::panic::Location;

use fabio_core::{Aabb3, ShapeRole, Solid, with_active_ctx, with_active_ctx_mut};
use manifold_rust::linalg::{Mat3x4, Vec3};
use manifold_rust::manifold::Manifold;
use manifold_rust::types::MeshGLP;
use rapier3d_f64::prelude::*;
use serde::{Deserialize, Serialize};

/// Configuration for a single artillery blast & physics collapse pass.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct BlastConfig {
    /// Artillery impact epicenter `[x, y, z]` in mm.
    pub epicenter: [f64; 3],
    /// Inner crater radius (mm) where masonry is vaporized / blown completely clear.
    pub vaporize_radius_mm: f64,
    /// Outer fracture radius (mm) around `epicenter`; masonry outside this sphere
    /// stays anchored as the intact standing structure.
    pub fracture_radius_mm: f64,
    /// Minimum Z height (mm) below which walls remain anchored as the foundation.
    pub anchor_z_mm: f64,
    /// Number of 3D Voronoi fracture cells generated inside the fracture zone.
    pub cell_count: usize,
    /// Vertical anisotropy multiplier (`> 1.0` flattens Voronoi cells horizontally
    /// so stone breaks along ashlar courses rather than isotropic pebbles).
    pub course_bias_z: f64,
    /// Peak outward blast velocity in mm/s at `vaporize_radius_mm`.
    pub blast_speed_mms: f64,
    /// Upward velocity bias factor (`0.0..1.0`) to loft debris slightly before falling.
    pub upward_lift: f64,
    /// Maximum physics simulation duration in seconds (`60 Hz` fixed timestep).
    pub sim_seconds: f64,
    /// Minimum shard volume (mm³) kept for simulation & printing (culls dust splinters).
    pub min_shard_volume_mm3: f64,
    /// Downward embed (mm) applied to settled rubble so pieces fuse cleanly into the
    /// floor / standing ruin without point-contact gaps.
    pub embed_mm: f64,
    /// Extra XY margin (mm) beyond the original solid's XY bounding box where settled
    /// rubble is retained (ignored if `footprint_polygon_mm` is provided).
    pub footprint_margin_mm: f64,
    /// Optional explicit CCW convex 2D footprint polygon (mm); settled shards landing
    /// outside this polygon are discarded (useful for tabletop terrain bases).
    pub footprint_polygon_mm: Option<Vec<[f64; 2]>>,
    /// Axis-aligned `[min, max]` boxes (mm) exempted from fracturing so functional
    /// structural interfaces (e.g. 40k `FLOOR_Z = 82 mm` deck ledgers & locking
    /// pockets) remain 100% intact.
    #[serde(default)]
    pub protected_boxes: Vec<([f64; 3], [f64; 3])>,
    /// Axis-aligned `[min, max]` boxes (mm) kept clear of settled rubble (e.g. flat-pack
    /// deck print zones or miniature-base clearance envelopes).
    #[serde(default)]
    pub keepout_boxes: Vec<([f64; 3], [f64; 3])>,
    /// When `true`, adds a `<= 45°` scree/rubble mound beneath settled shards that sit
    /// above `Z = 0` so there are zero floating shells or steep unsupported overhangs.
    pub support_scree_mounds: bool,
    /// Deterministic PRNG seed.
    pub seed: u64,
}

impl Default for BlastConfig {
    fn default() -> Self {
        Self {
            epicenter: [0.0, 0.0, 60.0],
            vaporize_radius_mm: 20.0,
            fracture_radius_mm: 68.0,
            anchor_z_mm: 12.0,
            cell_count: 48,
            course_bias_z: 1.55,
            blast_speed_mms: 480.0,
            upward_lift: 0.25,
            sim_seconds: 3.0,
            min_shard_volume_mm3: 35.0,
            embed_mm: 0.45,
            footprint_margin_mm: 18.0,
            footprint_polygon_mm: None,
            protected_boxes: Vec::new(),
            keepout_boxes: Vec::new(),
            support_scree_mounds: true,
            seed: 40_000,
        }
    }
}

/// Telemetry from a physics blast-and-settle run.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BlastStats {
    pub voronoi_cells: usize,
    pub shards_spawned: usize,
    pub shards_vaporized: usize,
    pub shards_kept: usize,
    pub shards_culled_footprint: usize,
    pub sim_steps: usize,
    pub all_asleep: bool,
}

/// Output of [`blast_and_settle`].
#[derive(Clone, Debug)]
pub struct BlastResult {
    /// Final fused, print-ready ruined solid resting flat on `Z = 0`.
    pub ruined_solid: Solid,
    /// The intact standing portion before settled rubble is unioned back in.
    pub standing_ruin: Solid,
    /// Individual settled rubble shards (for inspection or multi-color export).
    pub settled_shards: Vec<Solid>,
    /// Simulation statistics.
    pub stats: BlastStats,
}

/// Deterministic SplitMix64 PRNG so every fracture & blast is 100% reproducible.
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed ^ 0x9E37_79B9_7F4A_7C15)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) / ((1u64 << 53) as f64)
    }

    fn range(&mut self, lo: f64, hi: f64) -> f64 {
        lo + (hi - lo) * self.next_f64()
    }
}

/// A convex polyhedron represented as a list of outward-oriented polygonal faces.
#[derive(Clone)]
struct ConvexPoly {
    faces: Vec<Vec<[f64; 3]>>,
}

impl ConvexPoly {
    fn from_aabb(min: [f64; 3], max: [f64; 3]) -> Self {
        let [x0, y0, z0] = min;
        let [x1, y1, z1] = max;
        let faces = vec![
            // -Z
            vec![[x0, y0, z0], [x0, y1, z0], [x1, y1, z0], [x1, y0, z0]],
            // +Z
            vec![[x0, y0, z1], [x1, y0, z1], [x1, y1, z1], [x0, y1, z1]],
            // -Y
            vec![[x0, y0, z0], [x1, y0, z0], [x1, y0, z1], [x0, y0, z1]],
            // +Y
            vec![[x0, y1, z0], [x0, y1, z1], [x1, y1, z1], [x1, y1, z0]],
            // -X
            vec![[x0, y0, z0], [x0, y0, z1], [x0, y1, z1], [x0, y1, z0]],
            // +X
            vec![[x1, y0, z0], [x1, y1, z0], [x1, y1, z1], [x1, y0, z1]],
        ];
        Self { faces }
    }

    /// Clips the convex polyhedron to the half-space `dot(p, normal) <= offset`.
    fn clip_halfspace(&mut self, normal: [f64; 3], offset: f64) {
        let eps = 1e-7;
        let dot = |p: [f64; 3]| p[0] * normal[0] + p[1] * normal[1] + p[2] * normal[2] - offset;

        let mut new_faces: Vec<Vec<[f64; 3]>> = Vec::with_capacity(self.faces.len() + 1);
        let mut cap_pts: Vec<[f64; 3]> = Vec::new();

        for face in &self.faces {
            if face.len() < 3 {
                continue;
            }
            let mut clipped: Vec<[f64; 3]> = Vec::with_capacity(face.len() + 1);
            let n = face.len();
            for i in 0..n {
                let a = face[i];
                let b = face[(i + 1) % n];
                let da = dot(a);
                let db = dot(b);
                let a_in = da <= eps;
                if a_in {
                    clipped.push(a);
                }
                if (da < -eps && db > eps) || (da > eps && db < -eps) {
                    let t = da / (da - db);
                    let hit = [
                        a[0] + t * (b[0] - a[0]),
                        a[1] + t * (b[1] - a[1]),
                        a[2] + t * (b[2] - a[2]),
                    ];
                    clipped.push(hit);
                    cap_pts.push(hit);
                } else if a_in && da.abs() <= eps {
                    cap_pts.push(a);
                }
            }
            // Deduplicate consecutive near-identical vertices.
            dedup_ring(&mut clipped);
            if clipped.len() >= 3 {
                new_faces.push(clipped);
            }
        }

        // Deduplicate & sort cap points CCW around `normal` to close the cut plane.
        let mut uniq: Vec<[f64; 3]> = Vec::new();
        for p in cap_pts {
            if !uniq.iter().any(|q| dist2(p, *q) < 1e-8) {
                uniq.push(p);
            }
        }
        if uniq.len() >= 3 {
            let mut c = [0.0; 3];
            for p in &uniq {
                c[0] += p[0];
                c[1] += p[1];
                c[2] += p[2];
            }
            let inv = 1.0 / (uniq.len() as f64);
            c[0] *= inv;
            c[1] *= inv;
            c[2] *= inv;

            // Build orthonormal basis (u, v) on the cut plane so u × v = normal.
            let ref_axis = if normal[2].abs() < 0.9 {
                [0.0, 0.0, 1.0]
            } else {
                [1.0, 0.0, 0.0]
            };
            let u = normalize3(cross3(ref_axis, normal));
            let v = cross3(normal, u);
            uniq.sort_by(|a, b| {
                let da = [a[0] - c[0], a[1] - c[1], a[2] - c[2]];
                let db = [b[0] - c[0], b[1] - c[1], b[2] - c[2]];
                let aa = dot3(da, v).atan2(dot3(da, u));
                let ab = dot3(db, v).atan2(dot3(db, u));
                aa.partial_cmp(&ab).unwrap_or(std::cmp::Ordering::Equal)
            });
            new_faces.push(uniq);
        }

        self.faces = new_faces;
    }

    fn to_manifold(&self) -> Option<Manifold> {
        if self.faces.len() < 4 {
            return None;
        }
        let mut verts: Vec<[f64; 3]> = Vec::new();
        let mut tris: Vec<[u32; 3]> = Vec::new();
        let mut find_or_add = |p: [f64; 3]| -> u32 {
            for (i, q) in verts.iter().enumerate() {
                if dist2(p, *q) < 1e-7 {
                    return i as u32;
                }
            }
            let id = verts.len() as u32;
            verts.push(p);
            id
        };
        for face in &self.faces {
            if face.len() < 3 {
                continue;
            }
            let i0 = find_or_add(face[0]);
            for k in 1..(face.len() - 1) {
                let i1 = find_or_add(face[k]);
                let i2 = find_or_add(face[k + 1]);
                if i0 != i1 && i1 != i2 && i2 != i0 {
                    tris.push([i0, i1, i2]);
                }
            }
        }
        if verts.len() < 4 || tris.len() < 4 {
            return None;
        }
        let mut vert_properties = Vec::with_capacity(verts.len() * 3);
        for v in &verts {
            vert_properties.push(v[0]);
            vert_properties.push(v[1]);
            vert_properties.push(v[2]);
        }
        let mut tri_verts = Vec::with_capacity(tris.len() * 3);
        for t in &tris {
            tri_verts.push(t[0]);
            tri_verts.push(t[1]);
            tri_verts.push(t[2]);
        }
        let mesh_gl = MeshGLP {
            num_prop: 3,
            vert_properties,
            tri_verts,
            ..Default::default()
        };
        let mut m = Manifold::from_mesh_glp(&mesh_gl);
        if m.is_empty() || m.num_tri() == 0 {
            m = Manifold::from_mesh_glp_robust(&mesh_gl);
        }
        if m.is_empty() || m.volume() < 1e-2 {
            None
        } else {
            Some(m)
        }
    }
}

fn dist2(a: [f64; 3], b: [f64; 3]) -> f64 {
    (a[0] - b[0]).powi(2) + (a[1] - b[1]).powi(2) + (a[2] - b[2]).powi(2)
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

fn normalize3(a: [f64; 3]) -> [f64; 3] {
    let l = dot3(a, a).sqrt().max(1e-12);
    [a[0] / l, a[1] / l, a[2] / l]
}

fn dedup_ring(pts: &mut Vec<[f64; 3]>) {
    let mut out: Vec<[f64; 3]> = Vec::with_capacity(pts.len());
    for &p in pts.iter() {
        if out.last().is_none_or(|&q| dist2(p, q) > 1e-8) {
            out.push(p);
        }
    }
    if out.len() > 1 && dist2(out[0], *out.last().unwrap()) <= 1e-8 {
        out.pop();
    }
    *pts = out;
}

fn point_in_convex_polygon_2d(p: [f64; 2], poly: &[[f64; 2]]) -> bool {
    if poly.len() < 3 {
        return true;
    }
    let n = poly.len();
    for i in 0..n {
        let a = poly[i];
        let b = poly[(i + 1) % n];
        let cross = (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0]);
        if cross < -1e-4 {
            return false;
        }
    }
    true
}

fn insert_manifold_solid(
    m: Manifold,
    name: impl Into<String>,
    loc: &'static Location<'static>,
) -> Solid {
    let name_s = name.into();
    let id = with_active_ctx_mut(|ctx| {
        let site = ctx.provenance.intern(loc, Some(name_s.clone()));
        ctx.insert_node(m, ShapeRole::Solid, Some(name_s), site, true)
    });
    Solid(id)
}

/// Applies an anisotropic 3D Voronoi fracture, detonates an artillery impulse at
/// `cfg.epicenter`, simulates rigid-body collapse & settling in `rapier3d-f64`,
/// and fuses the settled rubble into a print-ready [`Solid`] resting on `Z = 0`.
#[track_caller]
pub fn blast_and_settle(intact: Solid, cfg: &BlastConfig) -> BlastResult {
    let loc = Location::caller();
    let intact_m = with_active_ctx(|ctx| (*ctx.node(intact.0).manifold).clone());
    let intact_bounds = Aabb3::from_manifold(&intact_m);

    // 1. Generate anisotropic 3D Voronoi masonry cells across the blast zone so the
    //    crater edge on the standing wall follows jagged faceted stone-course planes
    //    (never a smooth spherical scoop!).
    let r_frac = cfg.fracture_radius_mm.max(5.0);
    let r_vap = cfg.vaporize_radius_mm.clamp(0.0, r_frac * 0.85);
    let mut rng = Rng::new(cfg.seed);
    let n_cells = cfg.cell_count.clamp(8, 120);

    let box_min = [
        (cfg.epicenter[0] - r_frac * 1.15).max(intact_bounds.min[0] - 2.0),
        (cfg.epicenter[1] - r_frac * 1.15).max(intact_bounds.min[1] - 2.0),
        cfg.anchor_z_mm.max(intact_bounds.min[2]),
    ];
    let box_max = [
        (cfg.epicenter[0] + r_frac * 1.15).min(intact_bounds.max[0] + 2.0),
        (cfg.epicenter[1] + r_frac * 1.15).min(intact_bounds.max[1] + 2.0),
        (cfg.epicenter[2] + r_frac * 1.15).min(intact_bounds.max[2] + 2.0),
    ];

    let mut seeds: Vec<[f64; 3]> = Vec::with_capacity(n_cells);
    if box_max[0] > box_min[0] && box_max[1] > box_min[1] && box_max[2] > box_min[2] {
        for _ in 0..n_cells {
            seeds.push([
                rng.range(box_min[0], box_max[0]),
                rng.range(box_min[1], box_max[1]),
                rng.range(box_min[2], box_max[2]),
            ]);
        }
    }

    let bias_z = cfg.course_bias_z.clamp(0.5, 4.0);
    let mut active_cells: Vec<(usize, Manifold)> = Vec::new();
    for i in 0..seeds.len() {
        let si = seeds[i];
        if dist2(si, cfg.epicenter).sqrt() > r_frac {
            continue;
        }
        let mut cell = ConvexPoly::from_aabb(box_min, box_max);
        for (j, &sj) in seeds.iter().enumerate() {
            if i == j {
                continue;
            }
            // Anisotropic masonry distance metric: stretch Z by `bias_z` so bisectors
            // favor horizontal stone-course planes.
            let raw_n = [
                sj[0] - si[0],
                sj[1] - si[1],
                (sj[2] - si[2]) * bias_z * bias_z,
            ];
            let n = normalize3(raw_n);
            let mid = [
                0.5 * (si[0] + sj[0]),
                0.5 * (si[1] + sj[1]),
                0.5 * (si[2] + sj[2]),
            ];
            let off = dot3(n, mid);
            cell.clip_halfspace(n, off);
            if cell.faces.len() < 4 {
                break;
            }
        }
        if let Some(cell_m) = cell.to_manifold() {
            active_cells.push((i, cell_m));
        }
    }

    let mut fracture_mask = if active_cells.is_empty() {
        Manifold::empty()
    } else {
        let cell_list: Vec<Manifold> = active_cells.iter().map(|(_, m)| m.clone()).collect();
        Manifold::batch_boolean(&cell_list, manifold_rust::types::OpType::Add)
    };
    for &(bmin, bmax) in &cfg.protected_boxes {
        let sx = (bmax[0] - bmin[0]).max(0.0);
        let sy = (bmax[1] - bmin[1]).max(0.0);
        let sz = (bmax[2] - bmin[2]).max(0.0);
        if sx > 1e-3 && sy > 1e-3 && sz > 1e-3 {
            let pbox = Manifold::cube(Vec3::new(sx, sy, sz), false)
                .translate(Vec3::new(bmin[0], bmin[1], bmin[2]));
            fracture_mask = fracture_mask.difference(&pbox);
        }
    }

    let raw_standing_m = intact_m.difference(&fracture_mask);
    let blast_zone_m = intact_m.intersection(&fracture_mask);

    // Structural detachment check: if the blast crater severed an upper lintel or
    // parapet from the foundation (z_min > 0.5 mm), move it out of the static
    // standing ruin and into the dynamic physics simulation so gravity collapses it!
    let mut grounded_standing: Vec<Manifold> = Vec::new();
    let mut severed_falling: Vec<Manifold> = Vec::new();
    for shell in raw_standing_m.decompose() {
        let sb = Aabb3::from_manifold(&shell);
        if sb.min[2] <= 0.5 {
            grounded_standing.push(shell);
        } else if shell.volume() >= cfg.min_shard_volume_mm3 {
            severed_falling.push(shell);
        }
    }
    let standing_m = if grounded_standing.is_empty() {
        Manifold::empty()
    } else {
        Manifold::batch_boolean(&grounded_standing, manifold_rust::types::OpType::Add)
    };

    // 2. Intersect blast_zone with each active Voronoi cell (skipping vaporized core seeds).
    struct ShardInput {
        local_manifold: Manifold,
        centroid_mm: [f64; 3],
        local_pts_m: Vec<Vector>,
    }

    let mut shard_inputs: Vec<ShardInput> = Vec::new();
    let mut shards_vaporized = 0usize;

    for (i, cell_m) in &active_cells {
        let si = seeds[*i];
        let d_epi = dist2(si, cfg.epicenter).sqrt();
        if d_epi < r_vap {
            shards_vaporized += 1;
            continue;
        }
        let piece = blast_zone_m.intersection(cell_m);
        if piece.is_empty() {
            continue;
        }
        for shell in piece.decompose() {
            if shell.volume() < cfg.min_shard_volume_mm3 {
                continue;
            }
            let b = Aabb3::from_manifold(&shell);
            let c = [
                0.5 * (b.min[0] + b.max[0]),
                0.5 * (b.min[1] + b.max[1]),
                0.5 * (b.min[2] + b.max[2]),
            ];
            // Also discard if shell centroid is inside vaporize core.
            if dist2(c, cfg.epicenter).sqrt() < r_vap * 0.9 {
                shards_vaporized += 1;
                continue;
            }
            let local = shell.translate(Vec3::new(-c[0], -c[1], -c[2]));
            let gl = local.get_mesh_gl64(0);
            let nv = gl.vert_properties.len() / 3;
            let mut pts_m = Vec::with_capacity(nv);
            for k in 0..nv {
                pts_m.push(Vector::new(
                    gl.vert_properties[3 * k] * 1e-3,
                    gl.vert_properties[3 * k + 1] * 1e-3,
                    gl.vert_properties[3 * k + 2] * 1e-3,
                ));
            }
            shard_inputs.push(ShardInput {
                local_manifold: local,
                centroid_mm: c,
                local_pts_m: pts_m,
            });
        }
    }

    // Also spawn any upper masonry chunks severed from the foundation by the blast
    // so they tumble down under gravity instead of floating in mid-air.
    for shell in severed_falling {
        let b = Aabb3::from_manifold(&shell);
        let c = [
            0.5 * (b.min[0] + b.max[0]),
            0.5 * (b.min[1] + b.max[1]),
            0.5 * (b.min[2] + b.max[2]),
        ];
        let local = shell.translate(Vec3::new(-c[0], -c[1], -c[2]));
        let gl = local.get_mesh_gl64(0);
        let nv = gl.vert_properties.len() / 3;
        let mut pts_m = Vec::with_capacity(nv);
        for k in 0..nv {
            pts_m.push(Vector::new(
                gl.vert_properties[3 * k] * 1e-3,
                gl.vert_properties[3 * k + 1] * 1e-3,
                gl.vert_properties[3 * k + 2] * 1e-3,
            ));
        }
        shard_inputs.push(ShardInput {
            local_manifold: local,
            centroid_mm: c,
            local_pts_m: pts_m,
        });
    }

    // 4. Deterministic Rapier3D physics simulation (SI meters, Z-up, g = -9.81 m/s²).
    let gravity = Vector::new(0.0, 0.0, -9.81);
    let integration_parameters = IntegrationParameters {
        dt: 1.0 / 60.0,
        ..IntegrationParameters::default()
    };
    let mut physics_pipeline = PhysicsPipeline::new();
    let mut island_manager = IslandManager::new();
    let mut broad_phase = DefaultBroadPhase::new();
    let mut narrow_phase = NarrowPhase::new();
    let mut rigid_body_set = RigidBodySet::new();
    let mut collider_set = ColliderSet::new();
    let mut impulse_joint_set = ImpulseJointSet::new();
    let mut multibody_joint_set = MultibodyJointSet::new();
    let mut soft_body_set = SoftBodySet::new();
    let mut ccd_solver = CCDSolver::new();

    // Ground plane at Z = 0 (thick static slab Z ∈ [-0.1m, 0.0m]).
    let ground = ColliderBuilder::cuboid(2.0, 2.0, 0.05)
        .translation(Vector::new(0.0, 0.0, -0.05))
        .friction(0.85)
        .restitution(0.05)
        .build();
    collider_set.insert(ground);

    // Static collider for the standing ruin.
    if !standing_m.is_empty() {
        let sgl = standing_m.get_mesh_gl64(0);
        let snv = sgl.vert_properties.len() / 3;
        let snt = sgl.tri_verts.len() / 3;
        let mut s_verts = Vec::with_capacity(snv);
        for k in 0..snv {
            s_verts.push(Vector::new(
                sgl.vert_properties[3 * k] * 1e-3,
                sgl.vert_properties[3 * k + 1] * 1e-3,
                sgl.vert_properties[3 * k + 2] * 1e-3,
            ));
        }
        let mut s_idx = Vec::with_capacity(snt);
        for t in 0..snt {
            s_idx.push([
                sgl.tri_verts[3 * t] as u32,
                sgl.tri_verts[3 * t + 1] as u32,
                sgl.tri_verts[3 * t + 2] as u32,
            ]);
        }
        if let Ok(trimesh) = ColliderBuilder::trimesh(s_verts, s_idx) {
            collider_set.insert(trimesh.friction(0.78).restitution(0.05).build());
        }
    }

    // Spawn dynamic shard rigid bodies with radial blast velocity + spin.
    let mut handles: Vec<(usize, RigidBodyHandle)> = Vec::with_capacity(shard_inputs.len());
    for (idx, sh) in shard_inputs.iter().enumerate() {
        let Some(col_builder) = ColliderBuilder::convex_hull(&sh.local_pts_m) else {
            continue;
        };
        let d_vec = [
            sh.centroid_mm[0] - cfg.epicenter[0],
            sh.centroid_mm[1] - cfg.epicenter[1],
            sh.centroid_mm[2] - cfg.epicenter[2],
        ];
        let dist = dot3(d_vec, d_vec).sqrt().max(1.0);
        let dir = [d_vec[0] / dist, d_vec[1] / dist, d_vec[2] / dist];
        // Inverse-square attenuation from epicenter.
        let atten = 1.0 / (1.0 + (dist / (r_frac * 0.45)).powi(2));
        let speed_m = (cfg.blast_speed_mms * 1e-3) * atten * rng.range(0.65, 1.25);
        let linvel = Vector::new(
            dir[0] * speed_m,
            dir[1] * speed_m,
            (dir[2] + cfg.upward_lift) * speed_m,
        );
        let angvel = Vector::new(
            rng.range(-8.0, 8.0) * atten,
            rng.range(-8.0, 8.0) * atten,
            rng.range(-8.0, 8.0) * atten,
        );

        let rb = RigidBodyBuilder::dynamic()
            .translation(Vector::new(
                sh.centroid_mm[0] * 1e-3,
                sh.centroid_mm[1] * 1e-3,
                sh.centroid_mm[2] * 1e-3,
            ))
            .linvel(linvel)
            .angvel(angvel)
            .linear_damping(0.35)
            .angular_damping(0.50)
            .build();
        let h = rigid_body_set.insert(rb);
        let col = col_builder
            .density(2400.0)
            .friction(0.78)
            .restitution(0.06)
            .build();
        collider_set.insert_with_parent(col, h, &mut rigid_body_set);
        handles.push((idx, h));
    }

    let max_steps = (cfg.sim_seconds * 60.0).ceil().clamp(30.0, 600.0) as usize;
    let mut sim_steps = 0usize;
    let mut all_asleep = false;
    for step in 0..max_steps {
        physics_pipeline.step(
            gravity,
            &integration_parameters,
            &mut island_manager,
            &mut broad_phase,
            &mut narrow_phase,
            &mut rigid_body_set,
            &mut collider_set,
            &mut impulse_joint_set,
            &mut multibody_joint_set,
            &mut soft_body_set,
            &mut ccd_solver,
            &(),
            &(),
        );
        sim_steps = step + 1;
        if step >= 45
            && handles
                .iter()
                .all(|(_, h)| rigid_body_set[*h].is_sleeping())
        {
            all_asleep = true;
            break;
        }
    }

    // 5. Collect settled shards, filter by footprint, sort bottom-up, and fuse printably.
    let mut settled_raw: Vec<(f64, Manifold)> = Vec::new();
    let mut shards_culled_footprint = 0usize;

    for &(idx, h) in &handles {
        let rb = &rigid_body_set[h];
        let pos = rb.position();
        let t_mm = [
            pos.translation.x * 1e3,
            pos.translation.y * 1e3,
            pos.translation.z * 1e3,
        ];

        // Check footprint containment.
        let in_fp = if let Some(poly) = &cfg.footprint_polygon_mm {
            point_in_convex_polygon_2d([t_mm[0], t_mm[1]], poly)
        } else {
            let m = cfg.footprint_margin_mm;
            t_mm[0] >= intact_bounds.min[0] - m
                && t_mm[0] <= intact_bounds.max[0] + m
                && t_mm[1] >= intact_bounds.min[1] - m
                && t_mm[1] <= intact_bounds.max[1] + m
        };
        if !in_fp || t_mm[2] < -2.0 {
            shards_culled_footprint += 1;
            continue;
        }

        // Apply settled rigid-body rotation + translation to the detailed shard manifold.
        let q = pos.rotation;
        let rx = q * Vector::X;
        let ry = q * Vector::Y;
        let rz = q * Vector::Z;
        let mat = Mat3x4::from_cols(
            Vec3::new(rx.x, rx.y, rx.z),
            Vec3::new(ry.x, ry.y, ry.z),
            Vec3::new(rz.x, rz.y, rz.z),
            Vec3::new(t_mm[0], t_mm[1], t_mm[2] - cfg.embed_mm),
        );
        let placed = shard_inputs[idx].local_manifold.transform(&mat);
        let b = Aabb3::from_manifold(&placed);

        // Strict footprint check on all 4 XY corners so settled rubble never breaches
        // official tabletop footprints (e.g. 40k 11th Ed 0.5" edge margin).
        if let Some(poly) = &cfg.footprint_polygon_mm {
            let corners = [
                [b.min[0], b.min[1]],
                [b.max[0], b.min[1]],
                [b.max[0], b.max[1]],
                [b.min[0], b.max[1]],
            ];
            if !corners.iter().all(|&c| point_in_convex_polygon_2d(c, poly)) {
                shards_culled_footprint += 1;
                continue;
            }
        }
        // Cull shards overlapping any protected keepout box (e.g. flat-pack deck print zone).
        let hits_keepout = cfg.keepout_boxes.iter().any(|&(kmin, kmax)| {
            b.max[0] > kmin[0]
                && b.min[0] < kmax[0]
                && b.max[1] > kmin[1]
                && b.min[1] < kmax[1]
                && b.max[2] > kmin[2]
                && b.min[2] < kmax[2]
        });
        if hits_keepout {
            shards_culled_footprint += 1;
            continue;
        }
        settled_raw.push((b.min[2], placed));
    }

    // Sort bottom-up so lower rubble anchors upper rubble in a gravity-supported stack.
    settled_raw.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(std::cmp::Ordering::Equal));

    let mut combined = standing_m.clone();
    let mut settled_solids = Vec::new();
    for (idx, (z_min, shard_m)) in settled_raw.into_iter().enumerate() {
        let b = Aabb3::from_manifold(&shard_m);
        // Optional low-profile <= 45° scree/dust skirt only for shards resting near
        // the bed (z_min <= 4.5 mm); shards perched higher fuse directly into the
        // standing ruin/rubble stack or are dropped cleanly by the grounded filter.
        let anchored = if cfg.support_scree_mounds && z_min > 0.01 && z_min <= 4.5 {
            let cx = 0.5 * (b.min[0] + b.max[0]);
            let cy = 0.5 * (b.min[1] + b.max[1]);
            let rx = (0.5 * (b.max[0] - b.min[0])).max(1.5);
            let ry = (0.5 * (b.max[1] - b.min[1])).max(1.5);
            let r_top = rx.min(ry) * 0.68;
            let h_cone = (z_min + 1.8).max(1.8);
            let r_bot = r_top + h_cone * 0.90;
            let skirt = Manifold::from_impl(manifold_rust::constructors::cylinder(
                h_cone, r_bot, r_top, 10, false,
            ))
            .translate(Vec3::new(cx, cy, -0.5));
            shard_m.union(&skirt)
        } else {
            shard_m
        };
        combined = combined.union(&anchored);
        settled_solids.push(insert_manifold_solid(
            anchored,
            format!("settled_shard_{}", idx + 1),
            loc,
        ));
    }

    // Trim cleanly at Z = 0 so embedded rubble / scree skirts sit razor-flat on the bed,
    // and discard any detached micro-splinter that hovers above Z = 0.05 mm.
    let cb = Aabb3::from_manifold(&combined);
    let clip_w = (cb.max[0] - cb.min[0]).max(10.0) + 40.0;
    let clip_d = (cb.max[1] - cb.min[1]).max(10.0) + 40.0;
    let clip_h = (cb.max[2]).max(10.0) + 40.0;
    let bed_clip = Manifold::cube(Vec3::new(clip_w, clip_d, clip_h), false).translate(Vec3::new(
        cb.min[0] - 20.0,
        cb.min[1] - 20.0,
        0.0,
    ));
    let clipped = combined.intersection(&bed_clip);
    let grounded_final: Vec<Manifold> = clipped
        .decompose()
        .into_iter()
        .filter(|s| Aabb3::from_manifold(s).min[2] <= 0.05)
        .collect();
    let final_m = if grounded_final.is_empty() {
        clipped
    } else {
        Manifold::batch_boolean(&grounded_final, manifold_rust::types::OpType::Add)
    };

    let standing_solid = insert_manifold_solid(standing_m, "standing_ruin", loc);
    let ruined_solid = insert_manifold_solid(final_m, "physics_ruined_terrain", loc);
    let shards_kept = settled_solids.len();

    BlastResult {
        ruined_solid,
        standing_ruin: standing_solid,
        settled_shards: settled_solids,
        stats: BlastStats {
            voronoi_cells: seeds.len(),
            shards_spawned: handles.len(),
            shards_vaporized,
            shards_kept,
            shards_culled_footprint,
            sim_steps,
            all_asleep,
        },
    }
}
