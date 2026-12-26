//! Provenance pipeline mapping `#[track_caller]` source locations and Manifold
//! `OriginalID` values to per-triangle `CallSiteId`s, plus scoped check suppressions.

use manifold_rust::types::MeshGL64;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fmt;
use std::panic::Location;

/// Interned identifier for a model source call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct CallSiteId(pub u32);

impl fmt::Display for CallSiteId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "cs#{}", self.0)
    }
}

/// Captured source location and optional semantic label for a primitive or op.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SourceSpan {
    pub file: String,
    pub line: u32,
    pub column: u32,
    pub label: Option<String>,
}

impl SourceSpan {
    pub fn from_location(loc: &'static Location<'static>, label: Option<String>) -> Self {
        Self {
            file: loc.file().to_string(),
            line: loc.line(),
            column: loc.column(),
            label,
        }
    }

    pub fn display_loc(&self) -> String {
        format!("{}:{}:{}", self.file, self.line, self.column)
    }
}

impl fmt::Display for SourceSpan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(label) = &self.label {
            write!(f, "{} ({}:{}:{})", label, self.file, self.line, self.column)
        } else {
            write!(f, "{}:{}:{}", self.file, self.line, self.column)
        }
    }
}

/// A recorded `allow_check(...)` suppression attached to a scope.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Suppression {
    pub check_name: String,
    pub reason: String,
    pub call_site: CallSiteId,
}

/// Stores interned call sites, Manifold `OriginalID -> CallSiteId` links, and
/// active check suppressions.
#[derive(Clone, Debug, Default)]
pub struct ProvenanceTable {
    spans: Vec<SourceSpan>,
    by_loc: HashMap<(String, u32, u32, Option<String>), CallSiteId>,
    original_to_site: HashMap<i32, CallSiteId>,
    original_aabbs: HashMap<i32, ([f64; 3], [f64; 3])>,
    suppressions: Vec<Suppression>,
    suppressed_sites: HashMap<(String, CallSiteId), String>,
}

/// Snapshotted `OriginalID` provenance entry (`original_id`, `span`, optional `aabb`).
pub type OriginalEntry = (i32, SourceSpan, Option<([f64; 3], [f64; 3])>);

impl ProvenanceTable {
    pub fn new() -> Self {
        Self::default()
    }

    /// Interns an explicit `file:line:column` location with an optional label.
    pub fn intern_raw(
        &mut self,
        file: String,
        line: u32,
        column: u32,
        label: Option<String>,
    ) -> CallSiteId {
        let key = (file, line, column, label.clone());
        if let Some(&id) = self.by_loc.get(&key) {
            return id;
        }
        let id = CallSiteId(self.spans.len() as u32);
        self.spans.push(SourceSpan {
            file: key.0.clone(),
            line: key.1,
            column: key.2,
            label,
        });
        self.by_loc.insert(key, id);
        id
    }

    /// Interns a `std::panic::Location` with an optional human label.
    pub fn intern(&mut self, loc: &'static Location<'static>, label: Option<String>) -> CallSiteId {
        self.intern_raw(loc.file().to_string(), loc.line(), loc.column(), label)
    }

    /// Updates or attaches a semantic label on a call site, returning a new ID
    /// when a label is added so existing unlabeled sites remain intact.
    pub fn with_label(&mut self, id: CallSiteId, label: impl Into<String>) -> CallSiteId {
        let label = label.into();
        if let Some(span) = self.spans.get(id.0 as usize).cloned() {
            self.intern_raw(span.file, span.line, span.column, Some(label))
        } else {
            id
        }
    }

    /// Registers a Manifold `OriginalID` against a `CallSiteId` and optional AABB
    /// for nearest-primitive fallback attribution.
    pub fn register_original(
        &mut self,
        original_id: i32,
        call_site: CallSiteId,
        aabb: Option<([f64; 3], [f64; 3])>,
    ) {
        self.original_to_site.insert(original_id, call_site);
        if let Some(b) = aabb {
            self.original_aabbs.insert(original_id, b);
        }
    }

    /// Updates the stored AABB for an existing `OriginalID` after rigid transforms.
    pub fn update_original_aabb(&mut self, original_id: i32, aabb: ([f64; 3], [f64; 3])) {
        if self.original_to_site.contains_key(&original_id) {
            self.original_aabbs.insert(original_id, aabb);
        }
    }

    /// Snapshots all registered `OriginalID` entries (used by pure-part memoization
    /// so cache hits restore full leaf provenance in new evaluation contexts).
    pub fn snapshot_originals(&self) -> Vec<OriginalEntry> {
        let mut out = Vec::with_capacity(self.original_to_site.len());
        for (&orig_id, &site_id) in &self.original_to_site {
            if let Some(span) = self.get(site_id).cloned() {
                let aabb = self.original_aabbs.get(&orig_id).copied();
                out.push((orig_id, span, aabb));
            }
        }
        out
    }

    /// Re-registers a snapshotted `OriginalID -> SourceSpan` mapping into this table.
    pub fn restore_original(
        &mut self,
        original_id: i32,
        span: SourceSpan,
        aabb: Option<([f64; 3], [f64; 3])>,
    ) -> CallSiteId {
        let site = self.intern_raw(span.file, span.line, span.column, span.label);
        self.register_original(original_id, site, aabb);
        site
    }

    pub fn get(&self, id: CallSiteId) -> Option<&SourceSpan> {
        self.spans.get(id.0 as usize)
    }

    pub fn site_for_original(&self, original_id: i32) -> Option<CallSiteId> {
        self.original_to_site.get(&original_id).copied()
    }

    pub fn record_suppression(&mut self, check_name: &str, reason: &str, call_site: CallSiteId) {
        self.suppressions.push(Suppression {
            check_name: check_name.to_string(),
            reason: reason.to_string(),
            call_site,
        });
        self.suppressed_sites
            .insert((check_name.to_string(), call_site), reason.to_string());
    }

    pub fn suppression_reason(&self, check_name: &str, site: CallSiteId) -> Option<&str> {
        self.suppressed_sites
            .get(&(check_name.to_string(), site))
            .map(String::as_str)
    }

    pub fn suppressions(&self) -> &[Suppression] {
        &self.suppressions
    }

    /// Maps every triangle in `mesh` to its owning `CallSiteId` in O(1) using
    /// `run_index` and `run_original_id`, with nearest-primitive AABB fallback
    /// for unattributed synthesized faces (e.g., `hull()`).
    pub fn map_mesh_triangles(&self, mesh: &MeshGL64, fallback: CallSiteId) -> Vec<CallSiteId> {
        let num_tris = mesh.tri_verts.len() / 3;
        let mut out = vec![fallback; num_tris];
        let num_prop = mesh.num_prop as usize;

        if !mesh.run_index.is_empty() && !mesh.run_original_id.is_empty() && num_prop >= 3 {
            let runs = mesh.run_original_id.len();
            for r in 0..runs {
                let start_tri = (mesh.run_index[r] as usize) / 3;
                let end_tri = mesh
                    .run_index
                    .get(r + 1)
                    .map(|&v| (v as usize) / 3)
                    .unwrap_or(num_tris)
                    .min(num_tris);
                let orig_id = mesh.run_original_id[r] as i32;
                let mapped = self.site_for_original(orig_id);
                for (t, slot) in out.iter_mut().enumerate().take(end_tri).skip(start_tri) {
                    if let Some(site) = mapped {
                        *slot = site;
                    } else if let Some(site) = self.nearest_aabb_site(mesh, t) {
                        *slot = site;
                    }
                }
            }
        }

        out
    }

    fn nearest_aabb_site(&self, mesh: &MeshGL64, tri_idx: usize) -> Option<CallSiteId> {
        let num_prop = mesh.num_prop as usize;
        if num_prop < 3 || self.original_aabbs.is_empty() {
            return None;
        }
        let base = tri_idx * 3;
        let mut c = [0.0f64; 3];
        for k in 0..3 {
            let v = mesh.tri_verts[base + k] as usize * num_prop;
            c[0] += mesh.vert_properties[v];
            c[1] += mesh.vert_properties[v + 1];
            c[2] += mesh.vert_properties[v + 2];
        }
        c[0] /= 3.0;
        c[1] /= 3.0;
        c[2] /= 3.0;

        let mut best: Option<(f64, CallSiteId)> = None;
        for (&orig_id, &(mn, mx)) in &self.original_aabbs {
            let Some(&site) = self.original_to_site.get(&orig_id) else {
                continue;
            };
            let dx = (mn[0] - c[0]).max(0.0).max(c[0] - mx[0]);
            let dy = (mn[1] - c[1]).max(0.0).max(c[1] - mx[1]);
            let dz = (mn[2] - c[2]).max(0.0).max(c[2] - mx[2]);
            let d2 = dx * dx + dy * dy + dz * dz;
            if best.is_none_or(|(bd, _)| d2 < bd) {
                best = Some((d2, site));
            }
        }
        best.map(|(_, s)| s)
    }
}

/// Renders a concise compiler-style source snippet (`file:line:col` + line + `^`)
/// when `file` exists on disk, falling back to a single-line location header.
pub fn format_span_excerpt(file: &str, line: u32, col: u32, note: &str) -> String {
    let header = format!("  --> {file}:{line}:{col}");
    let Ok(contents) = std::fs::read_to_string(file) else {
        return format!("{header}\n   = {note}");
    };
    let line_idx = line.saturating_sub(1) as usize;
    let Some(src_line) = contents.lines().nth(line_idx) else {
        return format!("{header}\n   = {note}");
    };
    let width = line.to_string().len().max(2);
    let caret_pad = col.saturating_sub(1) as usize;
    format!(
        "{header}\n{:>width$} |\n{:>width$} | {src_line}\n{:>width$} | {:caret_pad$}^ {note}",
        "", line, "", ""
    )
}
