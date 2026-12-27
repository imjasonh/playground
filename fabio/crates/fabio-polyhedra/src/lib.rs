//! Pure-Rust BOSL2-inspired polyhedra library for Fabio.
//!
//! Includes all **5 Platonic**, **13 Archimedean**, and **13 Catalan** solids (via exact
//! polar duality), plus parameterized [`trapezohedron`], [`antiprism`], [`bipyramid`],
//! [`geodesic_sphere`], [`Polyhedron::dual`], [`Polyhedron::stellate`], and
//! [`Polyhedron::orient_face_down`].

use fabio_core::{
    Circumradius, Diameter, EdgeLength, Inradius, Length, Midradius, Radius, Shape, Solid,
};
use manifold_rust::linalg::Vec3;
use manifold_rust::manifold::Manifold;
use std::collections::{BTreeMap, BTreeSet};

/// Mathematical family of a polyhedron.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PolyhedronFamily {
    Platonic,
    Archimedean,
    Catalan,
    Trapezohedron,
    Antiprism,
    Bipyramid,
    Geodesic,
    Stellated,
}

/// Complete catalog of named Platonic, Archimedean, and Catalan polyhedra (BOSL2 `polyhedra.scad`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PolyhedronKind {
    Tetrahedron,
    Cube,
    Octahedron,
    Dodecahedron,
    Icosahedron,
    TruncatedTetrahedron,
    Cuboctahedron,
    TruncatedCube,
    TruncatedOctahedron,
    Rhombicuboctahedron,
    TruncatedCuboctahedron,
    SnubCube,
    Icosidodecahedron,
    TruncatedDodecahedron,
    TruncatedIcosahedron,
    Rhombicosidodecahedron,
    TruncatedIcosidodecahedron,
    SnubDodecahedron,
    TriakisTetrahedron,
    RhombicDodecahedron,
    TriakisOctahedron,
    TetrakisHexahedron,
    DeltoidalIcositetrahedron,
    DisdyakisDodecahedron,
    PentagonalIcositetrahedron,
    RhombicTriacontahedron,
    TriakisIcosahedron,
    PentakisDodecahedron,
    DeltoidalHexecontahedron,
    DisdyakisTriacontahedron,
    PentagonalHexecontahedron,
}

impl PolyhedronKind {
    pub const ALL: &'static [PolyhedronKind] = &[
        Self::Tetrahedron,
        Self::Cube,
        Self::Octahedron,
        Self::Dodecahedron,
        Self::Icosahedron,
        Self::TruncatedTetrahedron,
        Self::Cuboctahedron,
        Self::TruncatedCube,
        Self::TruncatedOctahedron,
        Self::Rhombicuboctahedron,
        Self::TruncatedCuboctahedron,
        Self::SnubCube,
        Self::Icosidodecahedron,
        Self::TruncatedDodecahedron,
        Self::TruncatedIcosahedron,
        Self::Rhombicosidodecahedron,
        Self::TruncatedIcosidodecahedron,
        Self::SnubDodecahedron,
        Self::TriakisTetrahedron,
        Self::RhombicDodecahedron,
        Self::TriakisOctahedron,
        Self::TetrakisHexahedron,
        Self::DeltoidalIcositetrahedron,
        Self::DisdyakisDodecahedron,
        Self::PentagonalIcositetrahedron,
        Self::RhombicTriacontahedron,
        Self::TriakisIcosahedron,
        Self::PentakisDodecahedron,
        Self::DeltoidalHexecontahedron,
        Self::DisdyakisTriacontahedron,
        Self::PentagonalHexecontahedron,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            Self::Tetrahedron => "tetrahedron",
            Self::Cube => "cube",
            Self::Octahedron => "octahedron",
            Self::Dodecahedron => "dodecahedron",
            Self::Icosahedron => "icosahedron",
            Self::TruncatedTetrahedron => "truncated tetrahedron",
            Self::Cuboctahedron => "cuboctahedron",
            Self::TruncatedCube => "truncated cube",
            Self::TruncatedOctahedron => "truncated octahedron",
            Self::Rhombicuboctahedron => "rhombicuboctahedron",
            Self::TruncatedCuboctahedron => "truncated cuboctahedron",
            Self::SnubCube => "snub cube",
            Self::Icosidodecahedron => "icosidodecahedron",
            Self::TruncatedDodecahedron => "truncated dodecahedron",
            Self::TruncatedIcosahedron => "truncated icosahedron",
            Self::Rhombicosidodecahedron => "rhombicosidodecahedron",
            Self::TruncatedIcosidodecahedron => "truncated icosidodecahedron",
            Self::SnubDodecahedron => "snub dodecahedron",
            Self::TriakisTetrahedron => "triakis tetrahedron",
            Self::RhombicDodecahedron => "rhombic dodecahedron",
            Self::TriakisOctahedron => "triakis octahedron",
            Self::TetrakisHexahedron => "tetrakis hexahedron",
            Self::DeltoidalIcositetrahedron => "deltoidal icositetrahedron",
            Self::DisdyakisDodecahedron => "disdyakis dodecahedron",
            Self::PentagonalIcositetrahedron => "pentagonal icositetrahedron",
            Self::RhombicTriacontahedron => "rhombic triacontahedron",
            Self::TriakisIcosahedron => "triakis icosahedron",
            Self::PentakisDodecahedron => "pentakis dodecahedron",
            Self::DeltoidalHexecontahedron => "deltoidal hexecontahedron",
            Self::DisdyakisTriacontahedron => "disdyakis triacontahedron",
            Self::PentagonalHexecontahedron => "pentagonal hexecontahedron",
        }
    }

    pub const fn family(self) -> PolyhedronFamily {
        match self {
            Self::Tetrahedron
            | Self::Cube
            | Self::Octahedron
            | Self::Dodecahedron
            | Self::Icosahedron => PolyhedronFamily::Platonic,
            Self::TruncatedTetrahedron
            | Self::Cuboctahedron
            | Self::TruncatedCube
            | Self::TruncatedOctahedron
            | Self::Rhombicuboctahedron
            | Self::TruncatedCuboctahedron
            | Self::SnubCube
            | Self::Icosidodecahedron
            | Self::TruncatedDodecahedron
            | Self::TruncatedIcosahedron
            | Self::Rhombicosidodecahedron
            | Self::TruncatedIcosidodecahedron
            | Self::SnubDodecahedron => PolyhedronFamily::Archimedean,
            _ => PolyhedronFamily::Catalan,
        }
    }

    pub fn by_family(family: PolyhedronFamily) -> Vec<PolyhedronKind> {
        Self::ALL
            .iter()
            .copied()
            .filter(|k| k.family() == family)
            .collect()
    }
}

/// Strongly-typed polyhedron sizing mode (mirroring BOSL2 `side`, `or`/`od`, `ir`/`id`, `mr`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolyhedronSize {
    Edge(EdgeLength),
    Circumradius(Circumradius),
    Inradius(Inradius),
    Midradius(Midradius),
    Circumdiameter(Diameter),
    Indiameter(Diameter),
}

impl From<EdgeLength> for PolyhedronSize {
    fn from(e: EdgeLength) -> Self {
        Self::Edge(e)
    }
}
impl From<Circumradius> for PolyhedronSize {
    fn from(r: Circumradius) -> Self {
        Self::Circumradius(r)
    }
}
impl From<Inradius> for PolyhedronSize {
    fn from(r: Inradius) -> Self {
        Self::Inradius(r)
    }
}
impl From<Midradius> for PolyhedronSize {
    fn from(r: Midradius) -> Self {
        Self::Midradius(r)
    }
}

/// How to orient a polyhedron relative to the build plate (`-Z`), mirroring BOSL2 `facedown=`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FaceDown {
    Native,
    Largest,
    Smallest,
    Sides(usize),
    Index(usize),
}

/// A single planar polygonal face of a [`Polyhedron`], wound CCW from outside.
#[derive(Clone, Debug)]
pub struct PolyFace {
    pub verts: Vec<usize>,
    pub centroid: [f64; 3],
    pub normal: [f64; 3],
    pub area: f64,
}

/// A convex polyhedron with exact vertex/face topology, metrics, and Fabio [`Solid`] builders.
#[derive(Clone, Debug)]
pub struct Polyhedron {
    pub name: String,
    pub family: PolyhedronFamily,
    pub vertices: Vec<[f64; 3]>,
    pub faces: Vec<PolyFace>,
    pub circumradius: f64,
    pub inradius: f64,
    pub midradius: f64,
    pub edge_length: f64,
}

impl Polyhedron {
    pub fn from_convex_vertices(
        name: impl Into<String>,
        family: PolyhedronFamily,
        raw_verts: &[[f64; 3]],
    ) -> Self {
        let deduped = dedup_points(raw_verts, 1e-6);
        let hull_pts: Vec<Vec3> = deduped
            .iter()
            .map(|&[x, y, z]| Vec3::new(x, y, z))
            .collect();
        let hull = Manifold::hull(&hull_pts);
        let mesh = hull.get_mesh_gl(-1);
        let num_prop = mesh.num_prop.max(3) as usize;
        let num_vert = mesh.vert_properties.len() / num_prop;
        let num_tri = mesh.tri_verts.len() / 3;

        let mut vertices = Vec::new();
        let mut idx_map = Vec::with_capacity(num_vert);
        for vi in 0..num_vert {
            let base = vi * num_prop;
            let pt = [
                mesh.vert_properties[base] as f64,
                mesh.vert_properties[base + 1] as f64,
                mesh.vert_properties[base + 2] as f64,
            ];
            if let Some(existing) = vertices
                .iter()
                .position(|&q: &[f64; 3]| dist3(q, pt) < 1e-4)
            {
                idx_map.push(existing);
            } else {
                idx_map.push(vertices.len());
                vertices.push(pt);
            }
        }

        struct PlaneGroup {
            normal: [f64; 3],
            offset: f64,
            vert_set: BTreeSet<usize>,
        }
        let mut groups: Vec<PlaneGroup> = Vec::new();
        for ti in 0..num_tri {
            let a = idx_map[mesh.tri_verts[ti * 3] as usize];
            let b = idx_map[mesh.tri_verts[ti * 3 + 1] as usize];
            let c = idx_map[mesh.tri_verts[ti * 3 + 2] as usize];
            if a == b || b == c || c == a {
                continue;
            }
            let va = vertices[a];
            let vb = vertices[b];
            let vc = vertices[c];
            let cross = cross3(sub3(vb, va), sub3(vc, va));
            let len = norm3(cross);
            if len < 1e-10 {
                continue;
            }
            let n = scale3(cross, 1.0 / len);
            let d = dot3(n, va);

            if let Some(g) = groups
                .iter_mut()
                .find(|g| dot3(g.normal, n) > 1.0 - 1e-4 && (g.offset - d).abs() < 1e-3)
            {
                g.vert_set.insert(a);
                g.vert_set.insert(b);
                g.vert_set.insert(c);
            } else {
                let mut vert_set = BTreeSet::new();
                vert_set.insert(a);
                vert_set.insert(b);
                vert_set.insert(c);
                groups.push(PlaneGroup {
                    normal: n,
                    offset: d,
                    vert_set,
                });
            }
        }

        let mut faces = Vec::with_capacity(groups.len());
        for g in groups {
            let vs: Vec<usize> = g.vert_set.into_iter().collect();
            if vs.len() < 3 {
                continue;
            }
            let mut centroid = [0.0; 3];
            for &vi in &vs {
                centroid = add3(centroid, vertices[vi]);
            }
            centroid = scale3(centroid, 1.0 / vs.len() as f64);

            let mut n = g.normal;
            if dot3(n, centroid) < 0.0 {
                n = scale3(n, -1.0);
            }

            let u = normalize3(sub3(vertices[vs[0]], centroid));
            let v = cross3(n, u);
            let mut ordered: Vec<(usize, f64)> = vs
                .into_iter()
                .map(|vi| {
                    let d = sub3(vertices[vi], centroid);
                    (vi, dot3(d, v).atan2(dot3(d, u)))
                })
                .collect();
            ordered.sort_by(|a, b| a.1.total_cmp(&b.1));
            let verts: Vec<usize> = ordered.into_iter().map(|(vi, _)| vi).collect();

            let mut area = 0.0;
            for i in 0..verts.len() {
                let p0 = sub3(vertices[verts[i]], centroid);
                let p1 = sub3(vertices[verts[(i + 1) % verts.len()]], centroid);
                area += 0.5 * norm3(cross3(p0, p1));
            }

            faces.push(PolyFace {
                verts,
                centroid,
                normal: n,
                area,
            });
        }

        faces.sort_by(|a, b| {
            b.verts
                .len()
                .cmp(&a.verts.len())
                .then_with(|| b.centroid[2].total_cmp(&a.centroid[2]))
                .then_with(|| b.centroid[0].total_cmp(&a.centroid[0]))
                .then_with(|| b.centroid[1].total_cmp(&a.centroid[1]))
        });

        let mut poly = Self {
            name: name.into(),
            family,
            vertices,
            faces,
            circumradius: 0.0,
            inradius: 0.0,
            midradius: 0.0,
            edge_length: 0.0,
        };
        poly.recompute_metrics();
        poly
    }

    fn recompute_metrics(&mut self) {
        self.circumradius = self
            .vertices
            .iter()
            .map(|&v| norm3(v))
            .fold(0.0_f64, f64::max);
        self.inradius = self
            .faces
            .iter()
            .map(|f| dot3(f.normal, self.vertices[f.verts[0]]).abs())
            .fold(f64::INFINITY, f64::min);

        let mut min_edge = f64::INFINITY;
        let mut min_mid = f64::INFINITY;
        for f in &self.faces {
            for i in 0..f.verts.len() {
                let a = self.vertices[f.verts[i]];
                let b = self.vertices[f.verts[(i + 1) % f.verts.len()]];
                let e = dist3(a, b);
                if e > 1e-9 && e < min_edge {
                    min_edge = e;
                }
                let mid = scale3(add3(a, b), 0.5);
                let m = norm3(mid);
                if m < min_mid {
                    min_mid = m;
                }
            }
        }
        self.edge_length = if min_edge.is_finite() { min_edge } else { 0.0 };
        self.midradius = if min_mid.is_finite() { min_mid } else { 0.0 };
    }

    pub fn dual(&self, name: impl Into<String>, family: PolyhedronFamily) -> Self {
        let dual_verts: Vec<[f64; 3]> = self
            .faces
            .iter()
            .map(|f| {
                let d = dot3(f.normal, self.vertices[f.verts[0]]).abs().max(1e-9);
                scale3(f.normal, 1.0 / d)
            })
            .collect();
        Self::from_convex_vertices(name, family, &dual_verts)
    }

    pub fn scale_to(mut self, size: impl Into<PolyhedronSize>) -> Self {
        let factor = match size.into() {
            PolyhedronSize::Edge(e) => e.as_mm_f64() / self.edge_length.max(1e-9),
            PolyhedronSize::Circumradius(r) => r.as_mm_f64() / self.circumradius.max(1e-9),
            PolyhedronSize::Inradius(r) => r.as_mm_f64() / self.inradius.max(1e-9),
            PolyhedronSize::Midradius(r) => r.as_mm_f64() / self.midradius.max(1e-9),
            PolyhedronSize::Circumdiameter(d) => {
                (0.5 * d.as_mm_f64()) / self.circumradius.max(1e-9)
            }
            PolyhedronSize::Indiameter(d) => (0.5 * d.as_mm_f64()) / self.inradius.max(1e-9),
        };
        for v in &mut self.vertices {
            *v = scale3(*v, factor);
        }
        for f in &mut self.faces {
            f.centroid = scale3(f.centroid, factor);
            f.area *= factor * factor;
        }
        self.circumradius *= factor;
        self.inradius *= factor;
        self.midradius *= factor;
        self.edge_length *= factor;
        self
    }

    pub fn orient_face_down(mut self, mode: FaceDown) -> Self {
        let target_idx = match mode {
            FaceDown::Native => return self,
            FaceDown::Largest => self
                .faces
                .iter()
                .enumerate()
                .max_by(|(_, a), (_, b)| a.area.total_cmp(&b.area))
                .map(|(i, _)| i),
            FaceDown::Smallest => self
                .faces
                .iter()
                .enumerate()
                .min_by(|(_, a), (_, b)| a.area.total_cmp(&b.area))
                .map(|(i, _)| i),
            FaceDown::Sides(n) => self.faces.iter().position(|f| f.verts.len() == n),
            FaceDown::Index(i) => (i < self.faces.len()).then_some(i),
        };
        let Some(idx) = target_idx else {
            return self;
        };
        let n = self.faces[idx].normal;
        let rot = rotation_between(n, [0.0, 0.0, -1.0]);
        for v in &mut self.vertices {
            *v = mat3_mul(rot, *v);
        }
        for f in &mut self.faces {
            f.centroid = mat3_mul(rot, f.centroid);
            f.normal = normalize3(mat3_mul(rot, f.normal));
        }
        self
    }

    pub fn mirror_chiral(self) -> Self {
        let mirrored: Vec<[f64; 3]> = self.vertices.iter().map(|&[x, y, z]| [-x, y, z]).collect();
        Self::from_convex_vertices(self.name, self.family, &mirrored)
    }

    pub fn bottom_face_index(&self) -> usize {
        self.faces
            .iter()
            .enumerate()
            .min_by(|(_, a), (_, b)| a.normal[2].total_cmp(&b.normal[2]))
            .map(|(i, _)| i)
            .unwrap_or(0)
    }

    pub fn edge_count(&self) -> usize {
        let mut edges = BTreeSet::new();
        for f in &self.faces {
            for i in 0..f.verts.len() {
                let a = f.verts[i];
                let b = f.verts[(i + 1) % f.verts.len()];
                edges.insert((a.min(b), a.max(b)));
            }
        }
        edges.len()
    }

    pub fn adjacent_faces(&self, face_idx: usize) -> Vec<usize> {
        let Some(target) = self.faces.get(face_idx) else {
            return Vec::new();
        };
        let mut target_edges = BTreeSet::new();
        for i in 0..target.verts.len() {
            let a = target.verts[i];
            let b = target.verts[(i + 1) % target.verts.len()];
            target_edges.insert((a.min(b), a.max(b)));
        }
        let mut out = Vec::new();
        for (i, f) in self.faces.iter().enumerate() {
            if i == face_idx {
                continue;
            }
            let shares = (0..f.verts.len()).any(|k| {
                let a = f.verts[k];
                let b = f.verts[(k + 1) % f.verts.len()];
                target_edges.contains(&(a.min(b), a.max(b)))
            });
            if shares {
                out.push(i);
            }
        }
        out
    }

    pub fn vertex_adjacent_faces(&self, face_idx: usize) -> Vec<usize> {
        let Some(target) = self.faces.get(face_idx) else {
            return Vec::new();
        };
        let vset: BTreeSet<usize> = target.verts.iter().copied().collect();
        self.faces
            .iter()
            .enumerate()
            .filter(|&(i, f)| i != face_idx && f.verts.iter().any(|v| vset.contains(v)))
            .map(|(i, _)| i)
            .collect()
    }

    pub fn euler_deg_for_face(&self, face_idx: usize) -> [f64; 3] {
        euler_deg_for_z_axis(self.faces[face_idx].normal)
    }

    pub fn solid(&self) -> Solid {
        Solid::hull_points(&self.vertices).named(&self.name)
    }

    pub fn hollow(&self, inner_ratio: f64) -> Solid {
        let outer = self.solid();
        let inner_verts: Vec<[f64; 3]> = self
            .vertices
            .iter()
            .map(|&v| scale3(v, inner_ratio))
            .collect();
        let inner = Solid::hull_points(&inner_verts).as_void();
        outer.subtract(inner).named(&self.name)
    }

    pub fn stellate(&self, height_ratio: f64) -> Solid {
        let mut parts = vec![self.solid()];
        let h = height_ratio * self.edge_length;
        for f in &self.faces {
            let apex = add3(f.centroid, scale3(f.normal, h));
            let mut pts: Vec<[f64; 3]> = f.verts.iter().map(|&vi| self.vertices[vi]).collect();
            pts.push(apex);
            parts.push(Solid::hull_points(&pts));
        }
        Solid::union_all(&parts).named(format!("{}_stellated", self.name))
    }
}

pub fn polyhedron(
    kind: PolyhedronKind,
    size: impl Into<PolyhedronSize>,
    facedown: FaceDown,
) -> Polyhedron {
    let base = match kind {
        PolyhedronKind::Tetrahedron => Polyhedron::from_convex_vertices(
            kind.name(),
            PolyhedronFamily::Platonic,
            &[
                [1.0, 1.0, 1.0],
                [1.0, -1.0, -1.0],
                [-1.0, 1.0, -1.0],
                [-1.0, -1.0, 1.0],
            ],
        ),
        PolyhedronKind::Cube => Polyhedron::from_convex_vertices(
            kind.name(),
            PolyhedronFamily::Platonic,
            &all_signs([1.0, 1.0, 1.0]),
        ),
        PolyhedronKind::Octahedron => Polyhedron::from_convex_vertices(
            kind.name(),
            PolyhedronFamily::Platonic,
            &all_perms_and_signs([1.0, 0.0, 0.0]),
        ),
        PolyhedronKind::Icosahedron => {
            let phi = golden();
            Polyhedron::from_convex_vertices(
                kind.name(),
                PolyhedronFamily::Platonic,
                &cyclic_perms_and_signs([0.0, 1.0, phi]),
            )
        }
        PolyhedronKind::Dodecahedron => {
            let ico = polyhedron(
                PolyhedronKind::Icosahedron,
                EdgeLength(Length::from_mm(1)),
                FaceDown::Native,
            );
            ico.dual(kind.name(), PolyhedronFamily::Platonic)
        }
        PolyhedronKind::TruncatedTetrahedron => {
            let verts = all_perms_even_minus([1.0, 1.0, 3.0]);
            Polyhedron::from_convex_vertices(kind.name(), PolyhedronFamily::Archimedean, &verts)
        }
        PolyhedronKind::Cuboctahedron => {
            let verts = all_perms_and_signs([1.0, 1.0, 0.0]);
            Polyhedron::from_convex_vertices(kind.name(), PolyhedronFamily::Archimedean, &verts)
        }
        PolyhedronKind::TruncatedCube => {
            let xi = 2.0_f64.sqrt() - 1.0;
            let verts = all_perms_and_signs([xi, 1.0, 1.0]);
            Polyhedron::from_convex_vertices(kind.name(), PolyhedronFamily::Archimedean, &verts)
        }
        PolyhedronKind::TruncatedOctahedron => {
            let verts = all_perms_and_signs([0.0, 1.0, 2.0]);
            Polyhedron::from_convex_vertices(kind.name(), PolyhedronFamily::Archimedean, &verts)
        }
        PolyhedronKind::Rhombicuboctahedron => {
            let a = 1.0 + 2.0_f64.sqrt();
            let verts = all_perms_and_signs([a, 1.0, 1.0]);
            Polyhedron::from_convex_vertices(kind.name(), PolyhedronFamily::Archimedean, &verts)
        }
        PolyhedronKind::TruncatedCuboctahedron => {
            let s2 = 2.0_f64.sqrt();
            let verts = all_perms_and_signs([1.0, 1.0 + s2, 1.0 + 2.0 * s2]);
            Polyhedron::from_convex_vertices(kind.name(), PolyhedronFamily::Archimedean, &verts)
        }
        PolyhedronKind::SnubCube => {
            let t = (1.0
                + (19.0 + 3.0 * 33.0_f64.sqrt()).cbrt()
                + (19.0 - 3.0 * 33.0_f64.sqrt()).cbrt())
                / 3.0;
            let mut verts = Vec::with_capacity(24);
            let even_perms = [[1.0, 1.0 / t, t], [1.0 / t, t, 1.0], [t, 1.0, 1.0 / t]];
            let odd_perms = [[1.0, t, 1.0 / t], [t, 1.0 / t, 1.0], [1.0 / t, 1.0, t]];
            for p in even_perms {
                verts.extend(even_minus_signs(p));
            }
            for p in odd_perms {
                verts.extend(odd_minus_signs(p));
            }
            Polyhedron::from_convex_vertices(kind.name(), PolyhedronFamily::Archimedean, &verts)
        }
        PolyhedronKind::Icosidodecahedron => {
            let phi = golden();
            let mut verts = cyclic_perms_and_signs([0.0, 0.0, 2.0 * phi]);
            verts.extend(cyclic_perms_and_signs([1.0, phi, phi * phi]));
            Polyhedron::from_convex_vertices(kind.name(), PolyhedronFamily::Archimedean, &verts)
        }
        PolyhedronKind::TruncatedDodecahedron => {
            let phi = golden();
            let mut verts = cyclic_perms_and_signs([0.0, 1.0 / phi, 2.0 + phi]);
            verts.extend(cyclic_perms_and_signs([1.0 / phi, phi, 2.0 * phi]));
            verts.extend(cyclic_perms_and_signs([phi, 2.0, phi + 1.0]));
            Polyhedron::from_convex_vertices(kind.name(), PolyhedronFamily::Archimedean, &verts)
        }
        PolyhedronKind::TruncatedIcosahedron => {
            let phi = golden();
            let mut verts = cyclic_perms_and_signs([0.0, 1.0, 3.0 * phi]);
            verts.extend(cyclic_perms_and_signs([1.0, 2.0 + phi, 2.0 * phi]));
            verts.extend(cyclic_perms_and_signs([phi, 2.0, 2.0 * phi + 1.0]));
            Polyhedron::from_convex_vertices(kind.name(), PolyhedronFamily::Archimedean, &verts)
        }
        PolyhedronKind::Rhombicosidodecahedron => {
            let phi = golden();
            let p2 = phi * phi;
            let p3 = p2 * phi;
            let mut verts = cyclic_perms_and_signs([1.0, 1.0, p3]);
            verts.extend(cyclic_perms_and_signs([p2, phi, 2.0 * phi]));
            verts.extend(cyclic_perms_and_signs([2.0 + phi, 0.0, p2]));
            Polyhedron::from_convex_vertices(kind.name(), PolyhedronFamily::Archimedean, &verts)
        }
        PolyhedronKind::TruncatedIcosidodecahedron => {
            let phi = golden();
            let inv = 1.0 / phi;
            let p2 = phi * phi;
            let mut verts = cyclic_perms_and_signs([inv, inv, 3.0 + phi]);
            verts.extend(cyclic_perms_and_signs([2.0 * inv, phi, 1.0 + 2.0 * phi]));
            verts.extend(cyclic_perms_and_signs([inv, p2, 3.0 * phi - 1.0]));
            verts.extend(cyclic_perms_and_signs([2.0 * phi - 1.0, 2.0, 2.0 + phi]));
            verts.extend(cyclic_perms_and_signs([phi, 3.0, 2.0 * phi]));
            Polyhedron::from_convex_vertices(kind.name(), PolyhedronFamily::Archimedean, &verts)
        }
        PolyhedronKind::SnubDodecahedron => {
            let phi = golden();
            let xi = solve_snub_dodecahedron_xi(phi);
            let alpha = xi - 1.0 / xi;
            let beta = xi * phi + phi * phi + phi / xi;
            let families = [
                [2.0 * alpha, 2.0, 2.0 * beta],
                [
                    alpha + beta / phi + phi,
                    -alpha * phi + beta + 1.0 / phi,
                    alpha / phi + beta * phi - 1.0,
                ],
                [
                    alpha + beta / phi - phi,
                    alpha * phi - beta + 1.0 / phi,
                    alpha / phi + beta * phi + 1.0,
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
            ];
            let mut verts = Vec::with_capacity(60);
            for [a, b, c] in families {
                for perm in [[a, b, c], [b, c, a], [c, a, b]] {
                    verts.extend(even_minus_signs(perm));
                }
            }
            Polyhedron::from_convex_vertices(kind.name(), PolyhedronFamily::Archimedean, &verts)
        }
        PolyhedronKind::TriakisTetrahedron => dual_of(PolyhedronKind::TruncatedTetrahedron, kind),
        PolyhedronKind::RhombicDodecahedron => dual_of(PolyhedronKind::Cuboctahedron, kind),
        PolyhedronKind::TriakisOctahedron => dual_of(PolyhedronKind::TruncatedCube, kind),
        PolyhedronKind::TetrakisHexahedron => dual_of(PolyhedronKind::TruncatedOctahedron, kind),
        PolyhedronKind::DeltoidalIcositetrahedron => {
            dual_of(PolyhedronKind::Rhombicuboctahedron, kind)
        }
        PolyhedronKind::DisdyakisDodecahedron => {
            dual_of(PolyhedronKind::TruncatedCuboctahedron, kind)
        }
        PolyhedronKind::PentagonalIcositetrahedron => dual_of(PolyhedronKind::SnubCube, kind),
        PolyhedronKind::RhombicTriacontahedron => dual_of(PolyhedronKind::Icosidodecahedron, kind),
        PolyhedronKind::TriakisIcosahedron => dual_of(PolyhedronKind::TruncatedDodecahedron, kind),
        PolyhedronKind::PentakisDodecahedron => dual_of(PolyhedronKind::TruncatedIcosahedron, kind),
        PolyhedronKind::DeltoidalHexecontahedron => {
            dual_of(PolyhedronKind::Rhombicosidodecahedron, kind)
        }
        PolyhedronKind::DisdyakisTriacontahedron => {
            dual_of(PolyhedronKind::TruncatedIcosidodecahedron, kind)
        }
        PolyhedronKind::PentagonalHexecontahedron => {
            dual_of(PolyhedronKind::SnubDodecahedron, kind)
        }
    };

    base.scale_to(size).orient_face_down(facedown)
}

fn dual_of(archimedean: PolyhedronKind, catalan: PolyhedronKind) -> Polyhedron {
    let a = polyhedron(
        archimedean,
        EdgeLength(Length::from_mm(1)),
        FaceDown::Native,
    );
    a.dual(catalan.name(), PolyhedronFamily::Catalan)
}

pub fn trapezohedron(
    n: usize,
    equator_radius: impl Into<Radius>,
    apex_height: Length,
) -> Polyhedron {
    let n = n.max(3);
    let r = equator_radius.into().as_mm_f64();
    let h = apex_height.as_mm_f64().max(1e-3);
    let t = (std::f64::consts::PI / (2.0 * n as f64)).tan();
    let z_ring = h * t * t;

    let mut verts = Vec::with_capacity(2 * n + 2);
    verts.push([0.0, 0.0, h]);
    verts.push([0.0, 0.0, -h]);
    for i in 0..n {
        let a_top = 2.0 * std::f64::consts::PI * (i as f64) / (n as f64);
        let a_bot = a_top + std::f64::consts::PI / (n as f64);
        verts.push([r * a_top.cos(), r * a_top.sin(), z_ring]);
        verts.push([r * a_bot.cos(), r * a_bot.sin(), -z_ring]);
    }
    Polyhedron::from_convex_vertices(
        format!("{}-trapezohedron", 2 * n),
        PolyhedronFamily::Trapezohedron,
        &verts,
    )
}

pub fn antiprism(n: usize, edge: EdgeLength) -> Polyhedron {
    let n = n.max(3);
    let s = edge.as_mm_f64();
    let r = s / (2.0 * (std::f64::consts::PI / n as f64).sin());
    let cos_pi_n = (std::f64::consts::PI / n as f64).cos();
    let half_h = 0.5 * s * (1.0 - 1.0 / (2.0 * (1.0 + cos_pi_n))).max(0.01).sqrt();

    let mut verts = Vec::with_capacity(2 * n);
    for i in 0..n {
        let a0 = 2.0 * std::f64::consts::PI * (i as f64) / (n as f64);
        let a1 = a0 + std::f64::consts::PI / (n as f64);
        verts.push([r * a0.cos(), r * a0.sin(), half_h]);
        verts.push([r * a1.cos(), r * a1.sin(), -half_h]);
    }
    Polyhedron::from_convex_vertices(
        format!("{n}-antiprism"),
        PolyhedronFamily::Antiprism,
        &verts,
    )
}

pub fn bipyramid(n: usize, equator_radius: impl Into<Radius>, half_height: Length) -> Polyhedron {
    let n = n.max(3);
    let r = equator_radius.into().as_mm_f64();
    let h = half_height.as_mm_f64().max(1e-3);
    let mut verts = Vec::with_capacity(n + 2);
    verts.push([0.0, 0.0, h]);
    verts.push([0.0, 0.0, -h]);
    for i in 0..n {
        let a = 2.0 * std::f64::consts::PI * (i as f64) / (n as f64);
        verts.push([r * a.cos(), r * a.sin(), 0.0]);
    }
    Polyhedron::from_convex_vertices(
        format!("{n}-bipyramid"),
        PolyhedronFamily::Bipyramid,
        &verts,
    )
}

pub fn geodesic_sphere(frequency: usize, radius: impl Into<Radius>) -> Polyhedron {
    let freq = frequency.clamp(1, 5);
    let r = radius.into().as_mm_f64();
    let ico = polyhedron(
        PolyhedronKind::Icosahedron,
        Circumradius(Length::from_mm_f64(r)),
        FaceDown::Native,
    );
    let mut pts = Vec::new();
    for f in &ico.faces {
        let a = ico.vertices[f.verts[0]];
        let b = ico.vertices[f.verts[1]];
        let c = ico.vertices[f.verts[2]];
        for i in 0..=freq {
            for j in 0..=(freq - i) {
                let k = freq - i - j;
                let u = i as f64 / freq as f64;
                let v = j as f64 / freq as f64;
                let w = k as f64 / freq as f64;
                let p = [
                    u * a[0] + v * b[0] + w * c[0],
                    u * a[1] + v * b[1] + w * c[1],
                    u * a[2] + v * b[2] + w * c[2],
                ];
                pts.push(scale3(normalize3(p), r));
            }
        }
    }
    Polyhedron::from_convex_vertices(
        format!("geodesic_f{freq}"),
        PolyhedronFamily::Geodesic,
        &pts,
    )
}

fn golden() -> f64 {
    0.5 * (1.0 + 5.0_f64.sqrt())
}
fn solve_snub_dodecahedron_xi(phi: f64) -> f64 {
    let mut xi = 1.71556_f64;
    for _ in 0..32 {
        let f = xi * xi * xi - 2.0 * xi - phi;
        let df = 3.0 * xi * xi - 2.0;
        xi -= f / df;
    }
    xi
}
fn all_signs([x, y, z]: [f64; 3]) -> Vec<[f64; 3]> {
    let sx: &[f64] = if x.abs() < 1e-12 { &[0.0] } else { &[-x, x] };
    let sy: &[f64] = if y.abs() < 1e-12 { &[0.0] } else { &[-y, y] };
    let sz: &[f64] = if z.abs() < 1e-12 { &[0.0] } else { &[-z, z] };
    let mut out = Vec::new();
    for &a in sx {
        for &b in sy {
            for &c in sz {
                out.push([a, b, c]);
            }
        }
    }
    out
}
fn even_minus_signs([x, y, z]: [f64; 3]) -> [[f64; 3]; 4] {
    [[x, y, z], [x, -y, -z], [-x, y, -z], [-x, -y, z]]
}
fn odd_minus_signs([x, y, z]: [f64; 3]) -> [[f64; 3]; 4] {
    [[-x, y, z], [x, -y, z], [x, y, -z], [-x, -y, -z]]
}
fn cyclic_perms_and_signs([x, y, z]: [f64; 3]) -> Vec<[f64; 3]> {
    let mut out = Vec::new();
    for p in [[x, y, z], [y, z, x], [z, x, y]] {
        out.extend(all_signs(p));
    }
    out
}
fn all_perms_and_signs([x, y, z]: [f64; 3]) -> Vec<[f64; 3]> {
    let mut out = Vec::new();
    for p in [
        [x, y, z],
        [x, z, y],
        [y, x, z],
        [y, z, x],
        [z, x, y],
        [z, y, x],
    ] {
        out.extend(all_signs(p));
    }
    out
}
fn all_perms_even_minus([x, y, z]: [f64; 3]) -> Vec<[f64; 3]> {
    let mut out = Vec::new();
    for p in [
        [x, y, z],
        [x, z, y],
        [y, x, z],
        [y, z, x],
        [z, x, y],
        [z, y, x],
    ] {
        out.extend(even_minus_signs(p));
    }
    out
}
fn dedup_points(pts: &[[f64; 3]], eps: f64) -> Vec<[f64; 3]> {
    let mut out: Vec<[f64; 3]> = Vec::new();
    for &p in pts {
        if !out.iter().any(|&q| dist3(p, q) < eps) {
            out.push(p);
        }
    }
    out
}
fn add3(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2]]
}
fn sub3(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [a[0] - b[0], a[1] - b[1], a[2] - b[2]]
}
fn scale3(a: [f64; 3], s: f64) -> [f64; 3] {
    [a[0] * s, a[1] * s, a[2] * s]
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
fn norm3(a: [f64; 3]) -> f64 {
    dot3(a, a).sqrt()
}
fn dist3(a: [f64; 3], b: [f64; 3]) -> f64 {
    norm3(sub3(a, b))
}
fn normalize3(a: [f64; 3]) -> [f64; 3] {
    let n = norm3(a);
    if n < 1e-12 {
        [0.0, 0.0, 1.0]
    } else {
        scale3(a, 1.0 / n)
    }
}
fn mat3_mul(m: [[f64; 3]; 3], v: [f64; 3]) -> [f64; 3] {
    [dot3(m[0], v), dot3(m[1], v), dot3(m[2], v)]
}
fn rotation_between(from: [f64; 3], to: [f64; 3]) -> [[f64; 3]; 3] {
    let f = normalize3(from);
    let t = normalize3(to);
    let c = dot3(f, t).clamp(-1.0, 1.0);
    if c > 1.0 - 1e-10 {
        return [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]];
    }
    if c < -1.0 + 1e-10 {
        let axis = if f[0].abs() < 0.9 {
            normalize3(cross3(f, [1.0, 0.0, 0.0]))
        } else {
            normalize3(cross3(f, [0.0, 1.0, 0.0]))
        };
        let [ux, uy, uz] = axis;
        return [
            [2.0 * ux * ux - 1.0, 2.0 * ux * uy, 2.0 * ux * uz],
            [2.0 * uy * ux, 2.0 * uy * uy - 1.0, 2.0 * uy * uz],
            [2.0 * uz * ux, 2.0 * uz * uy, 2.0 * uz * uz - 1.0],
        ];
    }
    let axis = normalize3(cross3(f, t));
    let s = (1.0 - c * c).max(0.0).sqrt();
    let omc = 1.0 - c;
    let [x, y, z] = axis;
    [
        [c + x * x * omc, x * y * omc - z * s, x * z * omc + y * s],
        [y * x * omc + z * s, c + y * y * omc, y * z * omc - x * s],
        [z * x * omc - y * s, z * y * omc + x * s, c + z * z * omc],
    ]
}
pub fn euler_deg_for_z_axis(n: [f64; 3]) -> [f64; 3] {
    let n = normalize3(n);
    let rx = (-n[1]).clamp(-1.0, 1.0).asin();
    let cos_x = rx.cos();
    let ry = if cos_x.abs() < 1e-9 {
        0.0
    } else {
        n[0].atan2(n[2])
    };
    [rx.to_degrees(), ry.to_degrees(), 0.0]
}
pub fn face_histogram(poly: &Polyhedron) -> BTreeMap<usize, usize> {
    let mut map = BTreeMap::new();
    for f in &poly.faces {
        *map.entry(f.verts.len()).or_insert(0) += 1;
    }
    map
}

#[cfg(test)]
mod tests {
    use super::*;
    use fabio_core::{BuildOutput, OnBed, Plate, UnitExt};

    #[test]
    fn all_31_platonic_archimedean_catalan_satisfy_euler_and_expected_counts() {
        let expected: &[(PolyhedronKind, usize, usize, usize)] = &[
            (PolyhedronKind::Tetrahedron, 4, 6, 4),
            (PolyhedronKind::Cube, 8, 12, 6),
            (PolyhedronKind::Octahedron, 6, 12, 8),
            (PolyhedronKind::Dodecahedron, 20, 30, 12),
            (PolyhedronKind::Icosahedron, 12, 30, 20),
            (PolyhedronKind::TruncatedTetrahedron, 12, 18, 8),
            (PolyhedronKind::Cuboctahedron, 12, 24, 14),
            (PolyhedronKind::TruncatedCube, 24, 36, 14),
            (PolyhedronKind::TruncatedOctahedron, 24, 36, 14),
            (PolyhedronKind::Rhombicuboctahedron, 24, 48, 26),
            (PolyhedronKind::TruncatedCuboctahedron, 48, 72, 26),
            (PolyhedronKind::SnubCube, 24, 60, 38),
            (PolyhedronKind::Icosidodecahedron, 30, 60, 32),
            (PolyhedronKind::TruncatedDodecahedron, 60, 90, 32),
            (PolyhedronKind::TruncatedIcosahedron, 60, 90, 32),
            (PolyhedronKind::Rhombicosidodecahedron, 60, 120, 62),
            (PolyhedronKind::TruncatedIcosidodecahedron, 120, 180, 62),
            (PolyhedronKind::SnubDodecahedron, 60, 150, 92),
            (PolyhedronKind::TriakisTetrahedron, 8, 18, 12),
            (PolyhedronKind::RhombicDodecahedron, 14, 24, 12),
            (PolyhedronKind::TriakisOctahedron, 14, 36, 24),
            (PolyhedronKind::TetrakisHexahedron, 14, 36, 24),
            (PolyhedronKind::DeltoidalIcositetrahedron, 26, 48, 24),
            (PolyhedronKind::DisdyakisDodecahedron, 26, 72, 48),
            (PolyhedronKind::PentagonalIcositetrahedron, 38, 60, 24),
            (PolyhedronKind::RhombicTriacontahedron, 32, 60, 30),
            (PolyhedronKind::TriakisIcosahedron, 32, 90, 60),
            (PolyhedronKind::PentakisDodecahedron, 32, 90, 60),
            (PolyhedronKind::DeltoidalHexecontahedron, 62, 120, 60),
            (PolyhedronKind::DisdyakisTriacontahedron, 62, 180, 120),
            (PolyhedronKind::PentagonalHexecontahedron, 92, 150, 60),
        ];

        assert_eq!(expected.len(), PolyhedronKind::ALL.len());
        for &(kind, v, e, f) in expected {
            let p = polyhedron(kind, 10.mm().edge_length(), FaceDown::Largest);
            let actual_v = p.vertices.len();
            let actual_e = p.edge_count();
            let actual_f = p.faces.len();
            assert_eq!((actual_v, actual_e, actual_f), (v, e, f));
            assert_eq!(actual_v + actual_f, actual_e + 2);
            assert!((p.edge_length - 10.0).abs() < 1e-3);
        }
    }

    #[test]
    fn trapezohedron_d10_antiprism_bipyramid_geodesic_and_stellate_build_watertight_solids() {
        let d10 = trapezohedron(5, 10.mm().rad(), 12.mm());
        assert_eq!(d10.faces.len(), 10);
        let ap = antiprism(6, 10.mm().edge_length());
        assert_eq!(ap.faces.len(), 14);
        let bp = bipyramid(5, 10.mm().rad(), 12.mm());
        assert_eq!(bp.faces.len(), 10);
        let geo = geodesic_sphere(2, 20.mm().rad());
        assert_eq!(geo.faces.len(), 80);

        let out = BuildOutput::eval(vec![], || {
            let s1 = d10.solid();
            let s2 = polyhedron(
                PolyhedronKind::Dodecahedron,
                10.mm().edge_length(),
                FaceDown::Largest,
            )
            .stellate(0.8);
            let s3 = geo.hollow(0.85);
            BuildOutput::from_plate(
                Plate::new()
                    .place(s1, OnBed)
                    .place(s2, fabio_core::Placement::RightOf { gap: 4.mm() })
                    .place(s3, fabio_core::Placement::RightOf { gap: 4.mm() }),
            )
        });
        assert!(out.plate.combined_manifold().volume() > 1_000.0);
    }
}
