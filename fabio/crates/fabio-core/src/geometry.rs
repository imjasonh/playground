//! Arena-backed `Copy` handles (`Solid`, `Void`, `KeepOut`), `trait Shape`,
//! `FaceRef`, primitives, booleans, placement helpers, and pure/random part scopes.

use crate::check_spec::CheckRequest;
use crate::printer::Printer;
use crate::provenance::{CallSiteId, ProvenanceTable};
use crate::rand;
use crate::units::{Angle, Area, Length, UnitExt, Volume};
use dashmap::DashMap;
use manifold_rust::cross_section::CrossSection;
use manifold_rust::linalg::{Vec2, Vec3};
use manifold_rust::manifold::Manifold;
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::panic::Location;
use std::sync::{Arc, OnceLock};

/// Axis-aligned 3D bounding box in millimeters.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct Aabb3 {
    pub min: [f64; 3],
    pub max: [f64; 3],
}

impl Aabb3 {
    pub const EMPTY: Self = Self {
        min: [0.0; 3],
        max: [0.0; 3],
    };

    pub fn from_manifold(m: &Manifold) -> Self {
        if m.is_empty() {
            return Self::EMPTY;
        }
        let b = m.bounding_box();
        Self {
            min: [b.min.x, b.min.y, b.min.z],
            max: [b.max.x, b.max.y, b.max.z],
        }
    }

    pub fn size(&self) -> [f64; 3] {
        [
            (self.max[0] - self.min[0]).max(0.0),
            (self.max[1] - self.min[1]).max(0.0),
            (self.max[2] - self.min[2]).max(0.0),
        ]
    }

    pub fn center(&self) -> [f64; 3] {
        [
            0.5 * (self.min[0] + self.max[0]),
            0.5 * (self.min[1] + self.max[1]),
            0.5 * (self.min[2] + self.max[2]),
        ]
    }

    pub fn union(&self, other: &Self) -> Self {
        Self {
            min: [
                self.min[0].min(other.min[0]),
                self.min[1].min(other.min[1]),
                self.min[2].min(other.min[2]),
            ],
            max: [
                self.max[0].max(other.max[0]),
                self.max[1].max(other.max[1]),
                self.max[2].max(other.max[2]),
            ],
        }
    }

    pub fn overlaps(&self, other: &Self) -> bool {
        self.min[0] < other.max[0]
            && self.max[0] > other.min[0]
            && self.min[1] < other.max[1]
            && self.max[1] > other.min[1]
            && self.min[2] < other.max[2]
            && self.max[2] > other.min[2]
    }

    pub fn to_tuple(&self) -> ([f64; 3], [f64; 3]) {
        (self.min, self.max)
    }
}

/// Semantic role of a 3D volume handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ShapeRole {
    Solid,
    Void,
    KeepOut,
}

/// Lightweight `Copy` arena handle referencing a node in the active [`Context`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct NodeId(pub u32);

/// Warning recorded during model evaluation (e.g., `UnusedCutout`).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct EvalWarning {
    pub code: String,
    pub message: String,
    pub call_site: CallSiteId,
}

#[derive(Clone)]
pub struct SceneNode {
    pub manifold: Arc<Manifold>,
    pub role: ShapeRole,
    pub name: Option<String>,
    pub call_site: CallSiteId,
    /// Original ID of a single leaf primitive tracked through rigid/affine transforms.
    /// Zero for composite CSG results whose triangles carry multiple original IDs.
    pub leaf_original_id: i32,
}

/// Thread-local model evaluation arena holding geometry handles, provenance,
/// queued checks, and warnings.
#[derive(Default)]
pub struct Context {
    nodes: Vec<SceneNode>,
    pub provenance: ProvenanceTable,
    pub checks: Vec<CheckRequest>,
    pub warnings: Vec<EvalWarning>,
    active_suppressions: Vec<(String, String)>,
}

impl Context {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert_node(
        &mut self,
        manifold: Manifold,
        role: ShapeRole,
        name: Option<String>,
        call_site: CallSiteId,
        register_original: bool,
    ) -> NodeId {
        let mut m = manifold;
        let leaf_original_id = if register_original {
            m = m.as_original();
            let orig_id = m.original_id();
            let aabb = if m.is_empty() {
                None
            } else {
                Some(Aabb3::from_manifold(&m).to_tuple())
            };
            self.provenance.register_original(orig_id, call_site, aabb);
            orig_id
        } else {
            0
        };
        // Attach any currently active `allow_check` suppressions to this call site.
        for (check_name, reason) in self.active_suppressions.clone() {
            self.provenance
                .record_suppression(&check_name, &reason, call_site);
        }
        let id = NodeId(self.nodes.len() as u32);
        self.nodes.push(SceneNode {
            manifold: Arc::new(m),
            role,
            name,
            call_site,
            leaf_original_id,
        });
        id
    }

    pub fn insert_transformed_node(&mut self, prev: &SceneNode, m: Manifold) -> NodeId {
        if prev.leaf_original_id != 0 && !m.is_empty() {
            self.provenance
                .update_original_aabb(prev.leaf_original_id, Aabb3::from_manifold(&m).to_tuple());
        }
        let id = NodeId(self.nodes.len() as u32);
        self.nodes.push(SceneNode {
            manifold: Arc::new(m),
            role: prev.role,
            name: prev.name.clone(),
            call_site: prev.call_site,
            leaf_original_id: prev.leaf_original_id,
        });
        id
    }

    pub fn node(&self, id: NodeId) -> &SceneNode {
        &self.nodes[id.0 as usize]
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    pub fn set_name(&mut self, id: NodeId, name: impl Into<String>) -> NodeId {
        let name = name.into();
        let prev = self.nodes[id.0 as usize].clone();
        let new_site = self.provenance.with_label(prev.call_site, name.clone());
        // If this node descends from a single leaf original primitive, update its provenance label.
        if prev.leaf_original_id != 0 {
            let aabb = if prev.manifold.is_empty() {
                None
            } else {
                Some(Aabb3::from_manifold(&prev.manifold).to_tuple())
            };
            self.provenance
                .register_original(prev.leaf_original_id, new_site, aabb);
        }
        let new_id = NodeId(self.nodes.len() as u32);
        self.nodes.push(SceneNode {
            manifold: prev.manifold,
            role: prev.role,
            name: Some(name),
            call_site: new_site,
            leaf_original_id: prev.leaf_original_id,
        });
        new_id
    }
}

thread_local! {
    static ACTIVE_CTX: RefCell<Context> = RefCell::new(Context::new());
}

/// Runs `f` inside a fresh isolated [`Context`], returning the result and the
/// populated context.
pub fn with_context<R>(f: impl FnOnce() -> R) -> (R, Context) {
    struct CtxGuard(Option<Context>);
    impl Drop for CtxGuard {
        fn drop(&mut self) {
            if let Some(prev) = self.0.take() {
                ACTIVE_CTX.with(|c| c.replace(prev));
            }
        }
    }

    let prev = ACTIVE_CTX.with(|c| c.replace(Context::new()));
    let mut guard = CtxGuard(Some(prev));
    let val = f();
    let prev = guard.0.take().unwrap_or_default();
    let ctx = ACTIVE_CTX.with(|c| c.replace(prev));
    (val, ctx)
}

/// Borrows the active thread-local context immutably.
pub fn with_active_ctx<R>(f: impl FnOnce(&Context) -> R) -> R {
    ACTIVE_CTX.with(|c| f(&c.borrow()))
}

/// Borrows the active thread-local context mutably.
pub fn with_active_ctx_mut<R>(f: impl FnOnce(&mut Context) -> R) -> R {
    ACTIVE_CTX.with(|c| f(&mut c.borrow_mut()))
}

/// Attaches a scoped check suppression (`allow_check`) to all geometry created
/// within `f`, recording the justification in provenance so `fab verify`
/// always reports it transparently.
#[track_caller]
pub fn allow_check<R>(check_name: &str, reason: &str, f: impl FnOnce() -> R) -> R {
    struct SuppressGuard;
    impl Drop for SuppressGuard {
        fn drop(&mut self) {
            with_active_ctx_mut(|ctx| {
                ctx.active_suppressions.pop();
            });
        }
    }

    let loc = Location::caller();
    with_active_ctx_mut(|ctx| {
        let site = ctx
            .provenance
            .intern(loc, Some(format!("allow_check({check_name})")));
        ctx.provenance.record_suppression(check_name, reason, site);
        ctx.active_suppressions
            .push((check_name.to_string(), reason.to_string()));
    });
    let _guard = SuppressGuard;
    f()
}

type CachedPartEntry = (Arc<Manifold>, Vec<crate::provenance::OriginalEntry>);

/// Global pure-part cache keyed by `(name, args_hash, printer_hash)`.
fn pure_part_cache() -> &'static DashMap<(String, u64, u64), CachedPartEntry> {
    static CACHE: OnceLock<DashMap<(String, u64, u64), CachedPartEntry>> = OnceLock::new();
    CACHE.get_or_init(DashMap::new)
}

/// Clears the global pure-part memoization cache.
pub fn clear_part_cache() {
    pure_part_cache().clear();
}

/// Returns the number of cached pure parts.
pub fn part_cache_len() -> usize {
    pure_part_cache().len()
}

/// Defines a deterministic pure part whose evaluated `Manifold` is memoized
/// across DST replays and repeated calls. Calling `fabio::rand::*` inside `f`
/// fails immediately with a clear diagnostic pointing to `random_part`.
#[track_caller]
pub fn part<K: Hash>(name: &str, args: K, f: impl FnOnce() -> Solid) -> Solid {
    let mut hasher = DefaultHasher::new();
    args.hash(&mut hasher);
    let key = (
        name.to_string(),
        hasher.finish(),
        Printer::current().profile_hash(),
    );
    if let Some(hit) = pure_part_cache().get(&key) {
        let m = Arc::clone(&hit.0);
        let orig_entries = hit.1.clone();
        drop(hit);
        let loc = Location::caller();
        let id = with_active_ctx_mut(|ctx| {
            let site = ctx.provenance.intern(loc, Some(name.to_string()));
            // Restore all leaf `OriginalID -> SourceSpan` entries produced inside
            // this cached part so triangle-level provenance survives cache hits.
            for (orig_id, span, aabb) in orig_entries {
                let restored_site = ctx.provenance.restore_original(orig_id, span, aabb);
                for (check_name, reason) in ctx.active_suppressions.clone() {
                    ctx.provenance
                        .record_suppression(&check_name, &reason, restored_site);
                }
            }
            if m.original_id() != 0 && ctx.provenance.site_for_original(m.original_id()).is_none() {
                let aabb = if m.is_empty() {
                    None
                } else {
                    Some(Aabb3::from_manifold(&m).to_tuple())
                };
                ctx.provenance
                    .register_original(m.original_id(), site, aabb);
            }
            for (check_name, reason) in ctx.active_suppressions.clone() {
                ctx.provenance
                    .record_suppression(&check_name, &reason, site);
            }
            let id = NodeId(ctx.nodes.len() as u32);
            let leaf_original_id = m.original_id();
            ctx.nodes.push(SceneNode {
                manifold: m,
                role: ShapeRole::Solid,
                name: Some(name.to_string()),
                call_site: site,
                leaf_original_id,
            });
            id
        });
        return Solid(id);
    }

    struct ScopeGuard;
    impl Drop for ScopeGuard {
        fn drop(&mut self) {
            rand::pop_scope();
        }
    }

    let before_ids: std::collections::HashSet<i32> = with_active_ctx(|ctx| {
        ctx.provenance
            .snapshot_originals()
            .into_iter()
            .map(|(id, _, _)| id)
            .collect()
    });
    rand::push_pure_scope(name);
    let solid = {
        let _guard = ScopeGuard;
        f()
    };
    let (manifold, new_originals) = with_active_ctx(|ctx| {
        let m = Arc::clone(&ctx.node(solid.0).manifold);
        let new_origs = ctx
            .provenance
            .snapshot_originals()
            .into_iter()
            .filter(|(id, _, _)| !before_ids.contains(id))
            .collect();
        (m, new_origs)
    });
    pure_part_cache().insert(key, (manifold, new_originals));
    solid
}

/// Opens a path-scoped stochastic decision frame managed by `ChoiceTape`.
pub fn random_part<R>(name: &str, f: impl FnOnce() -> R) -> R {
    struct ScopeGuard;
    impl Drop for ScopeGuard {
        fn drop(&mut self) {
            rand::pop_scope();
        }
    }

    rand::push_random_scope(name);
    let _guard = ScopeGuard;
    f()
}

/// Shared spatial trait implemented by [`Solid`], [`Void`], and [`KeepOut`].
pub trait Shape: Copy {
    fn node_id(self) -> NodeId;
    fn role(self) -> ShapeRole;
    fn from_node_id(id: NodeId) -> Self;

    fn name(self) -> Option<String> {
        with_active_ctx(|ctx| ctx.node(self.node_id()).name.clone())
    }

    fn call_site(self) -> CallSiteId {
        with_active_ctx(|ctx| ctx.node(self.node_id()).call_site)
    }

    fn manifold(self) -> Arc<Manifold> {
        with_active_ctx(|ctx| Arc::clone(&ctx.node(self.node_id()).manifold))
    }

    fn bounds(self) -> Aabb3 {
        with_active_ctx(|ctx| Aabb3::from_manifold(&ctx.node(self.node_id()).manifold))
    }

    fn volume(self) -> Volume {
        with_active_ctx(|ctx| Volume(ctx.node(self.node_id()).manifold.volume()))
    }

    fn surface_area(self) -> Area {
        with_active_ctx(|ctx| Area(ctx.node(self.node_id()).manifold.surface_area()))
    }

    fn is_empty(self) -> bool {
        with_active_ctx(|ctx| ctx.node(self.node_id()).manifold.is_empty())
    }

    fn provenance(self) -> Option<crate::provenance::SourceSpan> {
        with_active_ctx(|ctx| ctx.provenance.get(self.call_site()).cloned())
    }

    fn center_of_mass(self) -> [f64; 3] {
        manifold_center_of_mass(&self.manifold())
    }

    fn named(self, name: impl Into<String>) -> Self {
        let id = with_active_ctx_mut(|ctx| ctx.set_name(self.node_id(), name));
        Self::from_node_id(id)
    }

    #[track_caller]
    fn translate(self, dx: Length, dy: Length, dz: Length) -> Self {
        let id = with_active_ctx_mut(|ctx| {
            let prev = ctx.node(self.node_id()).clone();
            let m =
                prev.manifold
                    .translate(Vec3::new(dx.as_mm_f64(), dy.as_mm_f64(), dz.as_mm_f64()));
            ctx.insert_transformed_node(&prev, m)
        });
        Self::from_node_id(id)
    }

    #[track_caller]
    fn rotate(self, rx: Angle, ry: Angle, rz: Angle) -> Self {
        let id = with_active_ctx_mut(|ctx| {
            let prev = ctx.node(self.node_id()).clone();
            let m = prev
                .manifold
                .rotate(rx.as_deg_f64(), ry.as_deg_f64(), rz.as_deg_f64());
            ctx.insert_transformed_node(&prev, m)
        });
        Self::from_node_id(id)
    }

    #[track_caller]
    fn scale(self, sx: f64, sy: f64, sz: f64) -> Self {
        let id = with_active_ctx_mut(|ctx| {
            let prev = ctx.node(self.node_id()).clone();
            let m = prev.manifold.scale(Vec3::new(sx, sy, sz));
            ctx.insert_transformed_node(&prev, m)
        });
        Self::from_node_id(id)
    }

    /// Applies a [`crate::scene::RigidTransform`] (Euler rotation then translation).
    #[track_caller]
    fn transform(self, xform: &crate::scene::RigidTransform) -> Self {
        let id = with_active_ctx_mut(|ctx| {
            let prev = ctx.node(self.node_id()).clone();
            let m = xform.apply(&prev.manifold);
            ctx.insert_transformed_node(&prev, m)
        });
        Self::from_node_id(id)
    }

    /// Aligns one axis face/center of `self` to a target millimeter coordinate.
    #[track_caller]
    fn align(self, which: Align, target: Length) -> Self {
        let b = self.bounds();
        let t = target.as_mm_f64();
        let (dx, dy, dz) = match which {
            Align::Bottom => (0.0, 0.0, t - b.min[2]),
            Align::Top => (0.0, 0.0, t - b.max[2]),
            Align::CenterZ => (0.0, 0.0, t - b.center()[2]),
            Align::Left => (t - b.min[0], 0.0, 0.0),
            Align::Right => (t - b.max[0], 0.0, 0.0),
            Align::CenterX => (t - b.center()[0], 0.0, 0.0),
            Align::Front => (0.0, t - b.min[1], 0.0),
            Align::Back => (0.0, t - b.max[1], 0.0),
            Align::CenterY => (0.0, t - b.center()[1], 0.0),
        };
        self.translate(
            Length::from_mm_f64(dx),
            Length::from_mm_f64(dy),
            Length::from_mm_f64(dz),
        )
    }

    /// Attaches `self` so that its `which` face meets `datum.position`.
    #[track_caller]
    fn attach(self, which: Align, datum: Datum) -> Self {
        let b = self.bounds();
        let [tx, ty, tz] = datum.position;
        let (dx, dy, dz) = match which {
            Align::Front => (tx - b.center()[0], ty - b.min[1], tz - b.center()[2]),
            Align::Back => (tx - b.center()[0], ty - b.max[1], tz - b.center()[2]),
            Align::Left => (tx - b.min[0], ty - b.center()[1], tz - b.center()[2]),
            Align::Right => (tx - b.max[0], ty - b.center()[1], tz - b.center()[2]),
            Align::Bottom => (tx - b.center()[0], ty - b.center()[1], tz - b.min[2]),
            Align::Top => (tx - b.center()[0], ty - b.center()[1], tz - b.max[2]),
            Align::CenterX | Align::CenterY | Align::CenterZ => {
                (tx - b.center()[0], ty - b.center()[1], tz - b.center()[2])
            }
        };
        self.translate(
            Length::from_mm_f64(dx),
            Length::from_mm_f64(dy),
            Length::from_mm_f64(dz),
        )
    }

    /// Returns a [`FaceRef`] for the given axis-aligned bounding-box face.
    fn face(self, dir: FaceDir) -> FaceRef {
        let b = self.bounds();
        let c = b.center();
        let s = b.size();
        match dir {
            FaceDir::Front => FaceRef {
                origin: [c[0], b.min[1], c[2]],
                normal: [0.0, -1.0, 0.0],
                u_axis: [1.0, 0.0, 0.0],
                v_axis: [0.0, 0.0, 1.0],
                width: s[0],
                height: s[2],
            },
            FaceDir::Back => FaceRef {
                origin: [c[0], b.max[1], c[2]],
                normal: [0.0, 1.0, 0.0],
                u_axis: [-1.0, 0.0, 0.0],
                v_axis: [0.0, 0.0, 1.0],
                width: s[0],
                height: s[2],
            },
            FaceDir::Left => FaceRef {
                origin: [b.min[0], c[1], c[2]],
                normal: [-1.0, 0.0, 0.0],
                u_axis: [0.0, -1.0, 0.0],
                v_axis: [0.0, 0.0, 1.0],
                width: s[1],
                height: s[2],
            },
            FaceDir::Right => FaceRef {
                origin: [b.max[0], c[1], c[2]],
                normal: [1.0, 0.0, 0.0],
                u_axis: [0.0, 1.0, 0.0],
                v_axis: [0.0, 0.0, 1.0],
                width: s[1],
                height: s[2],
            },
            FaceDir::Top => FaceRef {
                origin: [c[0], c[1], b.max[2]],
                normal: [0.0, 0.0, 1.0],
                u_axis: [1.0, 0.0, 0.0],
                v_axis: [0.0, 1.0, 0.0],
                width: s[0],
                height: s[1],
            },
            FaceDir::Bottom => FaceRef {
                origin: [c[0], c[1], b.min[2]],
                normal: [0.0, 0.0, -1.0],
                u_axis: [1.0, 0.0, 0.0],
                v_axis: [0.0, -1.0, 0.0],
                width: s[0],
                height: s[1],
            },
        }
    }
}

/// Alignment target selector for [`Shape::align`] and [`Shape::attach`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Align {
    Bottom,
    Top,
    Left,
    Right,
    Front,
    Back,
    CenterX,
    CenterY,
    CenterZ,
}

/// Convenience helper for build-bed planes.
pub struct Bed;

impl Bed {
    pub const fn z0() -> Length {
        Length::ZERO
    }
}

/// Axis-aligned face selector.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FaceDir {
    Front,
    Back,
    Left,
    Right,
    Top,
    Bottom,
}

/// Named 3D attachment datum frame.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Datum {
    pub position: [f64; 3],
    pub normal: [f64; 3],
}

impl Datum {
    pub const fn at(position: [f64; 3], normal: [f64; 3]) -> Self {
        Self { position, normal }
    }
}

/// Reference to a planar face of a shape for layout grids and attachments.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FaceRef {
    pub origin: [f64; 3],
    pub normal: [f64; 3],
    pub u_axis: [f64; 3],
    pub v_axis: [f64; 3],
    pub width: f64,
    pub height: f64,
}

impl FaceRef {
    pub fn center(self) -> Datum {
        Datum {
            position: self.origin,
            normal: self.normal,
        }
    }

    pub fn bottom(self) -> Datum {
        Datum {
            position: [
                self.origin[0] - 0.5 * self.height * self.v_axis[0],
                self.origin[1] - 0.5 * self.height * self.v_axis[1],
                self.origin[2] - 0.5 * self.height * self.v_axis[2],
            ],
            normal: self.normal,
        }
    }

    pub fn top(self) -> Datum {
        Datum {
            position: [
                self.origin[0] + 0.5 * self.height * self.v_axis[0],
                self.origin[1] + 0.5 * self.height * self.v_axis[1],
                self.origin[2] + 0.5 * self.height * self.v_axis[2],
            ],
            normal: self.normal,
        }
    }

    pub fn inset(self, margin: Length) -> Self {
        let m = margin.as_mm_f64();
        Self {
            width: (self.width - 2.0 * m).max(0.0),
            height: (self.height - 2.0 * m).max(0.0),
            ..self
        }
    }

    /// Subdivides this face into `cols × rows` rectangular [`FaceCell`]s separated by `gap`.
    pub fn grid(self, cols: i64, rows: i64, gap: Length) -> Vec<FaceCell> {
        let cols = cols.max(1) as usize;
        let rows = rows.max(1) as usize;
        let g = gap.as_mm_f64();
        let cw = ((self.width - g * (cols.saturating_sub(1) as f64)) / cols as f64).max(0.0);
        let ch = ((self.height - g * (rows.saturating_sub(1) as f64)) / rows as f64).max(0.0);
        let mut cells = Vec::with_capacity(cols * rows);
        for r in 0..rows {
            let v_off = -0.5 * self.height + 0.5 * ch + (r as f64) * (ch + g);
            for c in 0..cols {
                let u_off = -0.5 * self.width + 0.5 * cw + (c as f64) * (cw + g);
                let center = [
                    self.origin[0] + u_off * self.u_axis[0] + v_off * self.v_axis[0],
                    self.origin[1] + u_off * self.u_axis[1] + v_off * self.v_axis[1],
                    self.origin[2] + u_off * self.u_axis[2] + v_off * self.v_axis[2],
                ];
                cells.push(FaceCell {
                    center,
                    normal: self.normal,
                    u_axis: self.u_axis,
                    v_axis: self.v_axis,
                    width: cw,
                    height: ch,
                });
            }
        }
        cells
    }
}

/// One cell produced by [`FaceRef::grid`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FaceCell {
    pub center: [f64; 3],
    pub normal: [f64; 3],
    pub u_axis: [f64; 3],
    pub v_axis: [f64; 3],
    pub width: f64,
    pub height: f64,
}

impl FaceCell {
    pub fn size(&self) -> (Length, Length) {
        (
            Length::from_mm_f64(self.width),
            Length::from_mm_f64(self.height),
        )
    }

    /// Creates a box cutout extending completely through `target` along this cell's normal.
    #[track_caller]
    pub fn slot_through(self, target: Solid) -> Void {
        let tb = target.bounds();
        let pad = 2.0;
        let ts = tb.size();
        let depth = (self.normal[0].abs() * ts[0]
            + self.normal[1].abs() * ts[1]
            + self.normal[2].abs() * ts[2])
            + 2.0 * pad;
        let size_x = if self.normal[0].abs() > 0.5 {
            depth
        } else if self.u_axis[0].abs() > 0.5 {
            self.width
        } else {
            self.height
        };
        let size_y = if self.normal[1].abs() > 0.5 {
            depth
        } else if self.u_axis[1].abs() > 0.5 {
            self.width
        } else {
            self.height
        };
        let size_z = if self.normal[2].abs() > 0.5 {
            depth
        } else if self.u_axis[2].abs() > 0.5 {
            self.width
        } else {
            self.height
        };
        let offset_along_n = -0.5 * (depth - 2.0 * pad);
        let cx = self.center[0] + offset_along_n * self.normal[0];
        let cy = self.center[1] + offset_along_n * self.normal[1];
        let cz = self.center[2] + offset_along_n * self.normal[2];
        cuboid_void(
            Length::from_mm_f64(size_x.max(0.1)),
            Length::from_mm_f64(size_y.max(0.1)),
            Length::from_mm_f64(size_z.max(0.1)),
        )
        .translate(
            Length::from_mm_f64(cx),
            Length::from_mm_f64(cy),
            Length::from_mm_f64(cz),
        )
    }
}

/// Printed material volume handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Solid(pub NodeId);

/// Negative cutout volume handle. Subtracting a `Void` with zero overlap emits
/// an `UnusedCutout` warning.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Void(pub NodeId);

/// Protected clearance envelope omitted from 3MF export and checked for
/// disjointness in `Assembly` space.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct KeepOut(pub NodeId);

impl Shape for Solid {
    fn node_id(self) -> NodeId {
        self.0
    }
    fn role(self) -> ShapeRole {
        ShapeRole::Solid
    }
    fn from_node_id(id: NodeId) -> Self {
        Self(id)
    }
}

impl Shape for Void {
    fn node_id(self) -> NodeId {
        self.0
    }
    fn role(self) -> ShapeRole {
        ShapeRole::Void
    }
    fn from_node_id(id: NodeId) -> Self {
        Self(id)
    }
}

impl Shape for KeepOut {
    fn node_id(self) -> NodeId {
        self.0
    }
    fn role(self) -> ShapeRole {
        ShapeRole::KeepOut
    }
    fn from_node_id(id: NodeId) -> Self {
        Self(id)
    }
}

impl Solid {
    /// Converts this solid into a [`Void`] cutout handle sharing the same geometry.
    pub fn as_void(self) -> Void {
        let id = with_active_ctx_mut(|ctx| {
            let prev = ctx.node(self.0).clone();
            let id = NodeId(ctx.nodes.len() as u32);
            ctx.nodes.push(SceneNode {
                manifold: prev.manifold,
                role: ShapeRole::Void,
                name: prev.name,
                call_site: prev.call_site,
                leaf_original_id: prev.leaf_original_id,
            });
            id
        });
        Void(id)
    }

    /// Converts this solid into a [`KeepOut`] clearance envelope handle.
    pub fn as_keepout(self) -> KeepOut {
        let id = with_active_ctx_mut(|ctx| {
            let prev = ctx.node(self.0).clone();
            let id = NodeId(ctx.nodes.len() as u32);
            ctx.nodes.push(SceneNode {
                manifold: prev.manifold,
                role: ShapeRole::KeepOut,
                name: prev.name,
                call_site: prev.call_site,
                leaf_original_id: prev.leaf_original_id,
            });
            id
        });
        KeepOut(id)
    }

    /// Boolean union (`self ∪ other`).
    #[track_caller]
    pub fn union(self, other: Solid) -> Solid {
        let id = with_active_ctx_mut(|ctx| {
            let a = ctx.node(self.0).clone();
            let b = ctx.node(other.0).clone();
            let m = a.manifold.union(&b.manifold);
            ctx.insert_node(m, ShapeRole::Solid, a.name, a.call_site, false)
        });
        Solid(id)
    }

    /// Boolean subtraction (`self \ cutout`). Emits an `UnusedCutout` warning if
    /// the cutout does not overlap `self`.
    #[track_caller]
    pub fn subtract(self, cutout: impl Shape) -> Solid {
        let loc = Location::caller();
        let id = with_active_ctx_mut(|ctx| {
            let a = ctx.node(self.0).clone();
            let b = ctx.node(cutout.node_id()).clone();
            let vol_before = a.manifold.volume();
            let m = a.manifold.difference(&b.manifold);
            let vol_after = m.volume();
            if b.role == ShapeRole::Void
                && (vol_before - vol_after).abs() < 1e-6
                && !b.manifold.is_empty()
            {
                let site = ctx.provenance.intern(
                    loc,
                    b.name.clone().or_else(|| Some("unused_cutout".to_string())),
                );
                let label = b.name.as_deref().unwrap_or("cutout");
                ctx.warnings.push(EvalWarning {
                    code: "UnusedCutout".to_string(),
                    message: format!("subtracting Void `{label}` removed 0.000 mm³ (no overlap)"),
                    call_site: site,
                });
            }
            ctx.insert_node(m, ShapeRole::Solid, a.name, a.call_site, false)
        });
        Solid(id)
    }

    /// Boolean intersection (`self ∩ other`).
    #[track_caller]
    pub fn intersect(self, other: impl Shape) -> Solid {
        let id = with_active_ctx_mut(|ctx| {
            let a = ctx.node(self.0).clone();
            let b = ctx.node(other.node_id()).clone();
            let m = a.manifold.intersection(&b.manifold);
            ctx.insert_node(m, ShapeRole::Solid, a.name, a.call_site, false)
        });
        Solid(id)
    }

    /// Computes the convex hull of a slice of solids.
    #[track_caller]
    pub fn hull(solids: &[Solid]) -> Solid {
        let loc = Location::caller();
        let id = with_active_ctx_mut(|ctx| {
            let site = ctx.provenance.intern(loc, Some("hull".to_string()));
            let ms: Vec<Manifold> = solids
                .iter()
                .map(|s| (*ctx.node(s.0).manifold).clone())
                .collect();
            let m = Manifold::hull_manifolds(&ms);
            ctx.insert_node(m, ShapeRole::Solid, None, site, false)
        });
        Solid(id)
    }

    /// Unions a slice of `Solid`s into one solid handle.
    #[track_caller]
    pub fn union_all(solids: &[Solid]) -> Solid {
        let loc = Location::caller();
        if solids.is_empty() {
            let id = with_active_ctx_mut(|ctx| {
                let site = ctx.provenance.intern(loc, Some("empty_solid".to_string()));
                ctx.insert_node(Manifold::empty(), ShapeRole::Solid, None, site, false)
            });
            return Solid(id);
        }
        let mut acc = solids[0];
        for &s in &solids[1..] {
            acc = acc.union(s);
        }
        acc
    }

    /// Mirrors this solid across the plane through the origin with normal `normal`.
    #[track_caller]
    pub fn mirror(self, normal: [f64; 3]) -> Solid {
        let id = with_active_ctx_mut(|ctx| {
            let prev = ctx.node(self.0).clone();
            let m = prev
                .manifold
                .mirror(Vec3::new(normal[0], normal[1], normal[2]));
            ctx.insert_transformed_node(&prev, m)
        });
        Solid(id)
    }
}

/// Computes the exact volumetric center of mass of a closed manifold mesh in mm,
/// falling back to AABB center for empty or degenerate geometry.
pub fn manifold_center_of_mass(m: &Manifold) -> [f64; 3] {
    let mesh = m.get_mesh_gl64(0);
    let num_prop = mesh.num_prop as usize;
    let num_tris = mesh.tri_verts.len() / 3;
    if num_tris == 0 || num_prop < 3 {
        return Aabb3::from_manifold(m).center();
    }
    let mut total_vol = 0.0f64;
    let mut com = [0.0f64; 3];
    for t in 0..num_tris {
        let b = t * 3;
        let p = |k: usize| -> [f64; 3] {
            let i = mesh.tri_verts[b + k] as usize * num_prop;
            [
                mesh.vert_properties[i],
                mesh.vert_properties[i + 1],
                mesh.vert_properties[i + 2],
            ]
        };
        let a = p(0);
        let b_pt = p(1);
        let c = p(2);
        let cross = [
            b_pt[1] * c[2] - b_pt[2] * c[1],
            b_pt[2] * c[0] - b_pt[0] * c[2],
            b_pt[0] * c[1] - b_pt[1] * c[0],
        ];
        let v6 = a[0] * cross[0] + a[1] * cross[1] + a[2] * cross[2];
        total_vol += v6;
        com[0] += v6 * (a[0] + b_pt[0] + c[0]);
        com[1] += v6 * (a[1] + b_pt[1] + c[1]);
        com[2] += v6 * (a[2] + b_pt[2] + c[2]);
    }
    if total_vol.abs() < 1e-12 {
        Aabb3::from_manifold(m).center()
    } else {
        let s = 1.0 / (4.0 * total_vol);
        [com[0] * s, com[1] * s, com[2] * s]
    }
}

impl Void {
    /// Combines two cutouts into a single `Void`.
    #[track_caller]
    pub fn union(self, other: Void) -> Void {
        let id = with_active_ctx_mut(|ctx| {
            let a = ctx.node(self.0).clone();
            let b = ctx.node(other.0).clone();
            let m = a.manifold.union(&b.manifold);
            ctx.insert_node(m, ShapeRole::Void, a.name, a.call_site, false)
        });
        Void(id)
    }

    /// Unions a slice of `Void`s into one cutout handle.
    #[track_caller]
    pub fn union_all(voids: &[Void]) -> Void {
        let loc = Location::caller();
        if voids.is_empty() {
            let id = with_active_ctx_mut(|ctx| {
                let site = ctx.provenance.intern(loc, Some("empty_void".to_string()));
                ctx.insert_node(Manifold::empty(), ShapeRole::Void, None, site, false)
            });
            return Void(id);
        }
        let mut acc = voids[0];
        for &v in &voids[1..] {
            acc = acc.union(v);
        }
        acc
    }
}

// ---------------------------------------------------------------------------
// Leaf primitive constructors (every leaf calls `as_original()` for provenance)
// ---------------------------------------------------------------------------

/// Creates a centered axis-aligned solid box.
#[track_caller]
pub fn cuboid(x: Length, y: Length, z: Length) -> Solid {
    let loc = Location::caller();
    let id = with_active_ctx_mut(|ctx| {
        let site = ctx.provenance.intern(loc, Some("cuboid".to_string()));
        let m = Manifold::cube(Vec3::new(x.as_mm_f64(), y.as_mm_f64(), z.as_mm_f64()), true);
        ctx.insert_node(m, ShapeRole::Solid, None, site, true)
    });
    Solid(id)
}

/// Creates a centered axis-aligned [`Void`] box.
#[track_caller]
pub fn cuboid_void(x: Length, y: Length, z: Length) -> Void {
    let loc = Location::caller();
    let id = with_active_ctx_mut(|ctx| {
        let site = ctx.provenance.intern(loc, Some("cuboid_void".to_string()));
        let m = Manifold::cube(Vec3::new(x.as_mm_f64(), y.as_mm_f64(), z.as_mm_f64()), true);
        ctx.insert_node(m, ShapeRole::Void, None, site, true)
    });
    Void(id)
}

/// Creates a centered axis-aligned [`KeepOut`] clearance envelope.
#[track_caller]
pub fn keepout_box(x: Length, y: Length, z: Length) -> KeepOut {
    let loc = Location::caller();
    let id = with_active_ctx_mut(|ctx| {
        let site = ctx.provenance.intern(loc, Some("keepout_box".to_string()));
        let m = Manifold::cube(Vec3::new(x.as_mm_f64(), y.as_mm_f64(), z.as_mm_f64()), true);
        ctx.insert_node(m, ShapeRole::KeepOut, None, site, true)
    });
    KeepOut(id)
}

/// Creates a centered cube of side `s`.
#[track_caller]
pub fn cube(s: Length) -> Solid {
    cuboid(s, s, s)
}

/// Creates a centered cylinder along Z.
#[track_caller]
pub fn cylinder(radius: Length, height: Length) -> Solid {
    cylinder_tapered(radius, radius, height, 32)
}

/// Creates a centered tapered cylinder/cone along Z.
#[track_caller]
pub fn cylinder_tapered(
    radius_low: Length,
    radius_high: Length,
    height: Length,
    segments: i32,
) -> Solid {
    let loc = Location::caller();
    let id = with_active_ctx_mut(|ctx| {
        let site = ctx.provenance.intern(loc, Some("cylinder".to_string()));
        let imp = manifold_rust::constructors::cylinder(
            height.as_mm_f64(),
            radius_low.as_mm_f64(),
            radius_high.as_mm_f64(),
            segments,
            true,
        );
        let m = Manifold::from_impl(imp);
        ctx.insert_node(m, ShapeRole::Solid, None, site, true)
    });
    Solid(id)
}

/// Creates a cylinder [`Void`] hole along Z.
#[track_caller]
pub fn hole(radius: Length, height: Length) -> Void {
    cylinder(radius, height).as_void()
}

/// Creates a sphere centered at the origin.
#[track_caller]
pub fn sphere(radius: Length) -> Solid {
    let loc = Location::caller();
    let id = with_active_ctx_mut(|ctx| {
        let site = ctx.provenance.intern(loc, Some("sphere".to_string()));
        let m = Manifold::sphere(radius.as_mm_f64(), 32);
        ctx.insert_node(m, ShapeRole::Solid, None, site, true)
    });
    Solid(id)
}

/// Extrudes a 2D [`CrossSection`] vertically along `+Z` by `height`.
#[track_caller]
pub fn extrude(section: &CrossSection, height: Length) -> Solid {
    extrude_options(section, height, 0, Angle::ZERO, [1.0, 1.0])
}

/// Extrudes a 2D [`CrossSection`] along `+Z` with optional Z divisions, twist angle,
/// and top XY scale factor (for drafts, bevels, and twisted flutes).
#[track_caller]
pub fn extrude_options(
    section: &CrossSection,
    height: Length,
    divisions: i32,
    twist: Angle,
    scale_top: [f64; 2],
) -> Solid {
    let loc = Location::caller();
    let id = with_active_ctx_mut(|ctx| {
        let site = ctx.provenance.intern(loc, Some("extrude".to_string()));
        let polys = section.to_polygons();
        let imp = manifold_rust::constructors::extrude(
            &polys,
            height.as_mm_f64(),
            divisions,
            twist.as_deg_f64(),
            Vec2::new(scale_top[0], scale_top[1]),
        );
        let m = Manifold::from_impl(imp);
        ctx.insert_node(m, ShapeRole::Solid, None, site, true)
    });
    Solid(id)
}

/// Revolves a 2D [`CrossSection`] around the Z axis by `angle`.
#[track_caller]
pub fn revolve(section: &CrossSection, angle: Angle, segments: i32) -> Solid {
    let loc = Location::caller();
    let id = with_active_ctx_mut(|ctx| {
        let site = ctx.provenance.intern(loc, Some("revolve".to_string()));
        let polys = section.to_polygons();
        let imp = manifold_rust::constructors::revolve(&polys, segments, angle.as_deg_f64());
        let m = Manifold::from_impl(imp);
        ctx.insert_node(m, ShapeRole::Solid, None, site, true)
    });
    Solid(id)
}

/// Helper converting millimeter literals conveniently when constructing raw 2D sections.
pub fn rect_section(width: Length, height: Length) -> CrossSection {
    CrossSection::square_vec2(Vec2::new(width.as_mm_f64(), height.as_mm_f64()), true)
}

/// Creates a circular 2D cross section centered at the origin.
pub fn circle_section(radius: Length, segments: i32) -> CrossSection {
    CrossSection::circle(radius.as_mm_f64(), segments)
}

/// Creates a centered rounded-rectangle 2D cross section with corner radius `radius`.
pub fn rounded_rect_section(
    width: Length,
    height: Length,
    radius: Length,
    corner_segments: i32,
) -> CrossSection {
    let w = width.as_mm_f64().max(0.1);
    let h = height.as_mm_f64().max(0.1);
    let r = radius.as_mm_f64().clamp(0.0, 0.5 * w.min(h) - 1e-4);
    if r <= 1e-4 {
        return rect_section(width, height);
    }
    let segs = corner_segments.max(2) as usize;
    let hx = 0.5 * w - r;
    let hy = 0.5 * h - r;
    let corners = [
        (hx, hy, 0.0, std::f64::consts::FRAC_PI_2),
        (-hx, hy, std::f64::consts::FRAC_PI_2, std::f64::consts::PI),
        (
            -hx,
            -hy,
            std::f64::consts::PI,
            3.0 * std::f64::consts::FRAC_PI_2,
        ),
        (
            hx,
            -hy,
            3.0 * std::f64::consts::FRAC_PI_2,
            std::f64::consts::TAU,
        ),
    ];
    let mut pts = Vec::with_capacity(corners.len() * (segs + 1));
    for (cx, cy, a0, a1) in corners {
        for i in 0..=segs {
            let t = i as f64 / segs as f64;
            let a = a0 + (a1 - a0) * t;
            pts.push(Vec2::new(cx + r * a.cos(), cy + r * a.sin()));
        }
    }
    CrossSection::new(vec![pts])
}

/// Creates a 2D [`CrossSection`] from millimeter XY polygon vertices, normalizing
/// winding to CCW so extrusions always produce positive outward-wound solids.
pub fn polygon_section(points_mm: &[[f64; 2]]) -> CrossSection {
    if points_mm.len() < 3 {
        return CrossSection::new(vec![]);
    }
    let mut signed_area2 = 0.0f64;
    for i in 0..points_mm.len() {
        let a = points_mm[i];
        let b = points_mm[(i + 1) % points_mm.len()];
        signed_area2 += a[0] * b[1] - b[0] * a[1];
    }
    let mut pts: Vec<Vec2> = points_mm.iter().map(|p| Vec2::new(p[0], p[1])).collect();
    if signed_area2 < 0.0 {
        pts.reverse();
    }
    CrossSection::new(vec![pts])
}

/// Ensures `UnitExt` stays convenient for callers constructing default gaps.
pub fn default_clearance() -> Length {
    Printer::current().default_clearance
}

/// Helper to create a small reference spacer block (used in tests and templates).
#[track_caller]
pub fn spacer(size: Length) -> Solid {
    cuboid(size, size, 1.mm())
}
