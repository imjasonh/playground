//! Repo state: refs, the pack manifest, and file-log segment list.
//!
//! All of a repository's *mutable* state lives in one small, versioned
//! document. In production it is owned by a per-repo Durable Object — the
//! single serialization point Cloudflare gives us. Bulk data never lives
//! here; the document only *names* the immutable R2 objects that hold it.
//! That split is the core consistency story: a push becomes visible
//! atomically when this document flips, and readers always see a consistent
//! (refs, packs, filelog) snapshot.
//!
//! Two write paths, with different concurrency rules:
//!
//! * **Pushes** send a [`PushDelta`] applied via [`StateStore::apply_push`]:
//!   per-ref old-value CAS (git's actual contract) plus commuting appends
//!   (pack, filelog segment). Concurrent pushes to *disjoint* refs both land;
//!   only a true same-ref race fails, per-ref, with `fetch first`. This is
//!   what lifts the per-repo write ceiling measured in
//!   `docs/loadtest-scaling.md` — the old whole-document CAS made the entire
//!   multi-second push pipeline one conflict window.
//! * **Maintenance (repack)** applies a manifest *swap*
//!   ([`StateStore::apply_repack`]): replace exactly the consumed
//!   pack/segment ids, in place. Racing pushes only append, so they never
//!   invalidate a swap; only a concurrent repack that consumed one of the
//!   same ids makes the swap fail, discarding the staged output.

use async_trait::async_trait;
use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashSet};
use std::sync::{Arc, Mutex};

/// Metadata for one stored pack.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct PackMeta {
    /// Unique id and R2 key stem: `p-{nonce}` for a push, `m-{nonce}` for
    /// a repack. Never derived from the pack's bytes. Every zero-object pack
    /// is byte for byte the same, and the sweep that deletes a retired id
    /// must not delete a later push's pack.
    pub id: String,
    /// Pack size in bytes (drives repack scheduling).
    pub bytes: u64,
    /// Number of objects.
    pub objects: u64,
}

/// The versioned per-repo state document.
#[derive(Debug, Clone, Serialize, Deserialize, Default, PartialEq, Eq)]
pub struct RepoState {
    /// Symref target of HEAD (e.g. "refs/heads/main").
    pub head: String,
    /// refname → hex oid.
    pub refs: BTreeMap<String, String>,
    /// Packs, oldest first. Later packs shadow earlier ones for reads.
    pub packs: Vec<PackMeta>,
    /// File-log segment ids, oldest first (parallel to pushes; merged by
    /// maintenance).
    pub filelog: Vec<String>,
    /// Wall-clock time (epoch ms) of the last accepted push, recorded at
    /// apply time (the caller supplies the clock, since this crate is
    /// runtime-agnostic). `None` for a repo never pushed to. Surfaced by the
    /// status API as RFC 3339 `last_push`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub last_push_ms: Option<i64>,
    /// Wall-clock time (epoch ms) of the last successful pack consolidation
    /// (a repack swap that replaced packs). `None` until the first repack.
    /// Surfaced by the status API as RFC 3339 `last_repack`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub last_repack_ms: Option<i64>,
    /// Packs/segments superseded by a repack swap but not yet deleted from
    /// storage (deferred deletion): an in-flight request that loaded the
    /// pre-swap manifest may still be reading them. A later repack run
    /// deletes entries older than its grace period and sweeps them from
    /// this list.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub retired: Vec<RetiredId>,
    /// Packs whose bytes live in this document instead of R2, by pack id.
    /// Every key names a listed pack. A repack writes them to R2 inside its
    /// consolidated pack and drops them here in the same swap.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub inline: BTreeMap<String, InlinePack>,
}

/// A small push's stored objects, kept in the state document.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct InlinePack {
    pub pack: Blob,
    pub index: Blob,
    /// The file-log segment, absent when the push changed no paths.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub filelog: Option<Blob>,
}

impl InlinePack {
    pub fn bytes(&self) -> u64 {
        let filelog = self.filelog.as_ref().map_or(0, |f| f.0.len());
        (self.pack.0.len() + self.index.0.len() + filelog) as u64
    }
}

/// Immutable bytes, shared between clones of the state and serialized as
/// base64.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Blob(pub Arc<[u8]>);

impl Blob {
    pub fn new(bytes: Vec<u8>) -> Self {
        Blob(bytes.into())
    }
}

impl Serialize for Blob {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&BASE64.encode(&self.0))
    }
}

impl<'de> Deserialize<'de> for Blob {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let s = String::deserialize(d)?;
        BASE64
            .decode(s)
            .map(Blob::new)
            .map_err(serde::de::Error::custom)
    }
}

/// One deferred-deletion entry: a superseded pack/segment id and the swap
/// time that retired it.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct RetiredId {
    pub id: String,
    pub ms: i64,
}

impl RepoState {
    pub fn empty() -> Self {
        RepoState {
            head: "refs/heads/main".to_string(),
            ..Default::default()
        }
    }

    pub fn pack_ids(&self) -> Vec<String> {
        self.packs.iter().map(|p| p.id.clone()).collect()
    }

    /// The oid HEAD resolves to, if its target ref exists.
    pub fn head_oid(&self) -> Option<&String> {
        self.refs.get(&self.head)
    }

    /// Apply one push's delta against the *current* state (the merge-apply
    /// write path — see the module docs). Pure so the Durable Object and
    /// [`MemStateStore`] share one implementation.
    ///
    /// Per ref, in order: succeeds iff the ref's current value equals the
    /// claimed `old` (missing ref ≡ all-zeros), else fails with
    /// `fetch first`. If at least one ref landed: append the pack and
    /// file-log segment unless their id is already listed, re-point HEAD if
    /// its target vanished, and stamp `last_push_ms`. If nothing landed the
    /// state is untouched, and the caller deletes what it staged.
    ///
    /// A delta that carries inline bytes is refused whole, with
    /// `inline_refused` set and the state untouched, when they would push
    /// the document's inline total past the delta's `inline_budget`. The
    /// caller then writes the objects to R2 and applies again.
    pub fn merge_push(&mut self, delta: &PushDelta) -> PushApplied {
        const ZERO: &str = "0000000000000000000000000000000000000000";
        if let Some(inline) = &delta.inline {
            let listed = delta
                .new_pack
                .as_ref()
                .is_some_and(|p| self.inline.contains_key(&p.id));
            if !listed && self.inline_bytes() + inline.bytes() > delta.inline_budget {
                return PushApplied {
                    results: Vec::new(),
                    applied: false,
                    inline_refused: true,
                };
            }
        }
        let mut results = Vec::with_capacity(delta.ref_updates.len());
        let mut any_ok = false;
        for u in &delta.ref_updates {
            let current = self.refs.get(&u.name).map(String::as_str).unwrap_or(ZERO);
            if current != u.old {
                results.push(Some("fetch first".to_string()));
                continue;
            }
            if u.new == ZERO {
                self.refs.remove(&u.name);
            } else {
                self.refs.insert(u.name.clone(), u.new.clone());
            }
            results.push(None);
            any_ok = true;
        }
        if !any_ok {
            return PushApplied {
                results,
                applied: false,
                inline_refused: false,
            };
        }

        // Keep HEAD pointing at a branch that exists: fall back to `main`,
        // then the first branch.
        if !self.refs.contains_key(&self.head) {
            if self.refs.contains_key("refs/heads/main") {
                self.head = "refs/heads/main".to_string();
            } else if let Some(first) = self.refs.keys().find(|r| r.starts_with("refs/heads/")) {
                self.head = first.clone();
            }
        }

        if let Some(pack) = &delta.new_pack {
            if !self.packs.iter().any(|p| p.id == pack.id) {
                self.packs.push(pack.clone());
                if let Some(inline) = &delta.inline {
                    self.inline.insert(pack.id.clone(), inline.clone());
                }
            }
        }
        if let Some(seg) = &delta.filelog {
            if !self.filelog.contains(seg) {
                self.filelog.push(seg.clone());
            }
        }
        self.last_push_ms = Some(delta.last_push_ms);
        PushApplied {
            results,
            applied: true,
            inline_refused: false,
        }
    }

    /// Total bytes of the packs, indexes, and segments held inline.
    pub fn inline_bytes(&self) -> u64 {
        self.inline.values().map(InlinePack::bytes).sum()
    }

    /// Apply a repack's swap against the current state (pure — shared by the
    /// Durable Object and [`MemStateStore`]). Returns `false` (state
    /// untouched) if any consumed id is missing, which can only mean another
    /// repack raced this one: pushes append packs, they never remove them.
    ///
    /// The consolidated pack takes the position of the first removed pack,
    /// so the manifest's oldest-first shadowing order relative to packs
    /// outside the swap is preserved (the consolidation itself deduplicated
    /// oids keeping the newest copy within the consumed range). Consumed ids
    /// move to `retired` (deferred deletion — an in-flight reader may still
    /// hold the pre-swap manifest); ids in `sweep`, whose storage the caller
    /// already deleted after their grace period, leave `retired`.
    pub fn merge_repack(&mut self, swap: &RepackSwap) -> bool {
        let have_packs: std::collections::HashSet<&str> =
            self.packs.iter().map(|p| p.id.as_str()).collect();
        if !swap
            .remove_packs
            .iter()
            .all(|id| have_packs.contains(id.as_str()))
        {
            return false;
        }
        let have_filelog: std::collections::HashSet<&str> =
            self.filelog.iter().map(String::as_str).collect();
        if !swap
            .remove_filelog
            .iter()
            .all(|id| have_filelog.contains(id.as_str()))
        {
            return false;
        }

        if !swap.remove_packs.is_empty() {
            let inline_ids: HashSet<String> = self.inline.keys().cloned().collect();
            let new_pack = match &swap.new_pack {
                Some(p) => p,
                None => return false, // consolidation without a result pack
            };
            let removed: std::collections::HashSet<&str> =
                swap.remove_packs.iter().map(String::as_str).collect();
            let mut packs = Vec::with_capacity(self.packs.len() + 1 - swap.remove_packs.len());
            let mut inserted = false;
            for p in &self.packs {
                if removed.contains(p.id.as_str()) {
                    if !inserted {
                        packs.push(new_pack.clone());
                        inserted = true;
                    }
                } else {
                    packs.push(p.clone());
                }
            }
            self.packs = packs;

            let removed_fl: std::collections::HashSet<&str> =
                swap.remove_filelog.iter().map(String::as_str).collect();
            let mut filelog = Vec::with_capacity(self.filelog.len() + 1);
            let mut inserted_fl = false;
            for f in &self.filelog {
                if removed_fl.contains(f.as_str()) {
                    if !inserted_fl {
                        if let Some(new) = &swap.new_filelog {
                            filelog.push(new.clone());
                        }
                        inserted_fl = true;
                    }
                } else {
                    filelog.push(f.clone());
                }
            }
            self.filelog = filelog;

            // Retire the consumed ids (pack ids ∪ filelog ids — a push's
            // segment shares its pack's id, so dedupe). Inline ids have no
            // R2 objects to delete later. In-flight readers already hold
            // their bytes, so they leave the document now.
            for id in &swap.remove_packs {
                self.inline.remove(id);
            }
            for id in swap.remove_packs.iter().chain(&swap.remove_filelog) {
                if inline_ids.contains(id.as_str()) {
                    continue;
                }
                if !self.retired.iter().any(|r| &r.id == id) {
                    self.retired.push(RetiredId {
                        id: id.clone(),
                        ms: swap.now_ms,
                    });
                }
            }
            self.last_repack_ms = Some(swap.now_ms);
        }

        if !swap.sweep.is_empty() {
            let swept: std::collections::HashSet<&str> =
                swap.sweep.iter().map(String::as_str).collect();
            self.retired.retain(|r| !swept.contains(r.id.as_str()));
        }
        true
    }
}

/// One ref update inside a [`PushDelta`]: hex oids, all-zeros meaning
/// "absent" (`old`) / "delete" (`new`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RefDelta {
    pub name: String,
    pub old: String,
    pub new: String,
}

/// Everything one push changes, expressed as a delta so the state store can
/// merge it against the current state instead of replacing the whole
/// document. Serializable: it crosses the Durable Object boundary as JSON.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PushDelta {
    pub ref_updates: Vec<RefDelta>,
    /// The push's pack, already uploaded and indexed (append-only).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub new_pack: Option<PackMeta>,
    /// The push's file-log segment id, already written (append-only).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub filelog: Option<String>,
    /// Wall-clock time (epoch ms) stamped as the accepted-push time.
    pub last_push_ms: i64,
    /// The push's objects, when they go in the state document instead of
    /// R2. Requires `new_pack`; the filelog segment, if any, shares its id.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub inline: Option<InlinePack>,
    /// The most inline bytes the document may hold after this push.
    #[serde(default)]
    pub inline_budget: u64,
}

/// Result of [`StateStore::apply_push`].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PushApplied {
    /// Per-ref outcome, parallel to `PushDelta::ref_updates`; `None` = the
    /// update landed, `Some(reason)` = rejected (e.g. `fetch first`).
    pub results: Vec<Option<String>>,
    /// True iff at least one ref landed and the state was persisted.
    pub applied: bool,
    /// True when the inline objects didn't fit the budget. Nothing was
    /// checked or applied, and `results` is empty.
    #[serde(default)]
    pub inline_refused: bool,
}

/// One repack run's manifest change: replace a set of consumed pack ids
/// (and their file-log segment ids) with the consolidated pack, in place.
/// Applied via [`StateStore::apply_repack`], which **commutes with racing
/// pushes**: a push only appends packs, so it can never invalidate the
/// swap. The swap fails only if a consumed id is gone, i.e. another repack
/// raced this one. Serializable: it crosses the Durable Object boundary as
/// JSON.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RepackSwap {
    /// Pack ids consumed by the consolidation (all must still be present).
    pub remove_packs: Vec<String>,
    /// The consolidated pack, inserted at the first removed pack's position
    /// so shadowing order relative to unselected packs is preserved.
    /// `None` for a sweep-only swap (no consolidation this run).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub new_pack: Option<PackMeta>,
    /// File-log segment ids consumed by the merge (all must be present).
    pub remove_filelog: Vec<String>,
    /// The merged segment id (`None` when the merge produced no records).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub new_filelog: Option<String>,
    /// Swap time (epoch ms): stamped on the retired ids for the deferred-
    /// deletion grace period.
    pub now_ms: i64,
    /// Retired ids whose grace period has expired and whose storage the
    /// caller has already deleted: drop them from `retired`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub sweep: Vec<String>,
}

/// Errors from the state store.
#[derive(Debug, Clone)]
pub enum StateError {
    /// `commit` lost the race: someone else advanced the version.
    Conflict,
    Backend(String),
}

impl std::fmt::Display for StateError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            StateError::Conflict => write!(f, "state version conflict"),
            StateError::Backend(m) => write!(f, "state backend error: {m}"),
        }
    }
}

impl std::error::Error for StateError {}

/// Result of [`StateStore::load`]: the versioned state document plus the
/// maintenance-lease expiry (epoch ms; `0` when free / expired).
#[derive(Debug, Clone)]
pub struct LoadResult {
    pub state: RepoState,
    pub version: u64,
    /// Absolute epoch ms when the maintenance lease expires; `0` if free.
    pub lease_until_ms: i64,
}

/// The versioned state store (Durable Object in production).
#[async_trait(?Send)]
pub trait StateStore {
    /// Load a repo's state, version, and current maintenance-lease expiry.
    /// A repo that has never been pushed to returns an empty state at
    /// version 0 with no lease.
    async fn load(&self, repo: &str) -> Result<LoadResult, StateError>;

    /// Atomically merge one push's delta against the *current* state
    /// ([`RepoState::merge_push`]): per-ref old-value CAS plus commuting
    /// appends. Bumps the version when applied.
    async fn apply_push(&self, repo: &str, delta: &PushDelta) -> Result<PushApplied, StateError>;

    /// Atomically apply a repack's swap ([`RepoState::merge_repack`]):
    /// replace the consumed pack/file-log ids with the consolidated ones,
    /// in place. Returns `Ok(false)` (state untouched) when a consumed id is
    /// gone — another repack raced. Racing *pushes* never conflict with
    /// this: they only append. Bumps the version when applied.
    async fn apply_repack(&self, repo: &str, swap: &RepackSwap) -> Result<bool, StateError>;

    /// Try to acquire the repo's single maintenance lease for `holder` until
    /// `now_ms + ttl_ms`. Returns `false` if another holder's lease has not
    /// yet expired. The lease makes concurrent repack triggers (the per-push
    /// alarm, cron, the on-demand API) cheap to collapse: losers skip
    /// instead of doing a full consolidation's work and then losing the
    /// swap. The TTL bounds the damage of a crashed holder, and `holder`
    /// fences [`Self::repack_unlease`] so a slow/expired holder cannot
    /// clobber a newer holder's active lease.
    async fn repack_lease(
        &self,
        repo: &str,
        holder: &str,
        now_ms: i64,
        ttl_ms: i64,
    ) -> Result<bool, StateError>;

    /// Release the maintenance lease iff it is still owned by `holder`
    /// (best-effort; expiry also releases).
    async fn repack_unlease(&self, repo: &str, holder: &str) -> Result<(), StateError>;
}

/// In-memory [`StateStore`] for tests/benchmarks. Cheap to clone and
/// thread-safe (see [`crate::storage::MemStore`]).
#[derive(Default, Clone)]
pub struct MemStateStore {
    inner: Arc<Mutex<BTreeMap<String, (RepoState, u64)>>>,
    /// Maintenance lease `(expiry_ms, holder)` per repo.
    leases: Arc<Mutex<BTreeMap<String, (i64, String)>>>,
    /// Durable Object requests this store would have made in production
    /// (each `load` and `commit` is one DO request), for cost-model checks.
    ops: Arc<Mutex<u64>>,
}

impl MemStateStore {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn op_count(&self) -> u64 {
        *self.ops.lock().unwrap()
    }

    pub fn reset_op_count(&self) {
        *self.ops.lock().unwrap() = 0;
    }
}

#[async_trait(?Send)]
impl StateStore for MemStateStore {
    async fn load(&self, repo: &str) -> Result<LoadResult, StateError> {
        let _t = crate::metrics::BackendTimer::start(crate::metrics::Op::DoRequest);
        *self.ops.lock().unwrap() += 1;
        let (state, version) = self
            .inner
            .lock()
            .unwrap()
            .get(repo)
            .cloned()
            .unwrap_or((RepoState::empty(), 0));
        let lease_until_ms = self
            .leases
            .lock()
            .unwrap()
            .get(repo)
            .map(|(until, _)| *until)
            .unwrap_or(0);
        Ok(LoadResult {
            state,
            version,
            lease_until_ms,
        })
    }

    async fn apply_push(&self, repo: &str, delta: &PushDelta) -> Result<PushApplied, StateError> {
        let _t = crate::metrics::BackendTimer::start(crate::metrics::Op::DoRequest);
        *self.ops.lock().unwrap() += 1;
        let mut map = self.inner.lock().unwrap();
        let (mut state, version) = map.get(repo).cloned().unwrap_or((RepoState::empty(), 0));
        let applied = state.merge_push(delta);
        if applied.applied {
            map.insert(repo.to_string(), (state, version + 1));
        }
        Ok(applied)
    }

    async fn apply_repack(&self, repo: &str, swap: &RepackSwap) -> Result<bool, StateError> {
        let _t = crate::metrics::BackendTimer::start(crate::metrics::Op::DoRequest);
        *self.ops.lock().unwrap() += 1;
        let mut map = self.inner.lock().unwrap();
        let (mut state, version) = map.get(repo).cloned().unwrap_or((RepoState::empty(), 0));
        let applied = state.merge_repack(swap);
        if applied {
            map.insert(repo.to_string(), (state, version + 1));
        }
        Ok(applied)
    }

    async fn repack_lease(
        &self,
        repo: &str,
        holder: &str,
        now_ms: i64,
        ttl_ms: i64,
    ) -> Result<bool, StateError> {
        let _t = crate::metrics::BackendTimer::start(crate::metrics::Op::DoRequest);
        *self.ops.lock().unwrap() += 1;
        let mut leases = self.leases.lock().unwrap();
        if leases.get(repo).is_some_and(|(until, _)| *until > now_ms) {
            return Ok(false);
        }
        leases.insert(repo.to_string(), (now_ms + ttl_ms, holder.to_string()));
        Ok(true)
    }

    async fn repack_unlease(&self, repo: &str, holder: &str) -> Result<(), StateError> {
        let _t = crate::metrics::BackendTimer::start(crate::metrics::Op::DoRequest);
        *self.ops.lock().unwrap() += 1;
        let mut leases = self.leases.lock().unwrap();
        if leases
            .get(repo)
            .is_some_and(|(_, current)| current == holder)
        {
            leases.remove(repo);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use futures::executor::block_on;

    #[test]
    fn empty_repo_loads_at_version_zero() {
        block_on(async {
            let s = MemStateStore::new();
            let LoadResult {
                state, version: v, ..
            } = s.load("r").await.unwrap();
            assert_eq!(v, 0);
            assert!(state.refs.is_empty());
        });
    }

    const ZERO: &str = "0000000000000000000000000000000000000000";

    fn delta(updates: &[(&str, &str, &str)]) -> PushDelta {
        PushDelta {
            ref_updates: updates
                .iter()
                .map(|(name, old, new)| RefDelta {
                    name: name.to_string(),
                    old: old.to_string(),
                    new: new.to_string(),
                })
                .collect(),
            new_pack: None,
            filelog: None,
            last_push_ms: 42,
            inline: None,
            inline_budget: 0,
        }
    }

    #[test]
    fn merge_push_disjoint_refs_both_land() {
        let a = "a".repeat(40);
        let b = "b".repeat(40);
        // Two pushes prepared against the same (empty) snapshot: under
        // whole-document CAS the second would conflict; merged per-ref,
        // both land.
        let mut state = RepoState::empty();
        let r1 = state.merge_push(&delta(&[("refs/heads/one", ZERO, &a)]));
        let r2 = state.merge_push(&delta(&[("refs/heads/two", ZERO, &b)]));
        assert!(r1.applied && r2.applied);
        assert_eq!(r1.results, vec![None]);
        assert_eq!(r2.results, vec![None]);
        assert_eq!(state.refs.len(), 2);
        assert_eq!(state.last_push_ms, Some(42));
    }

    #[test]
    fn merge_push_same_ref_race_loser_fails_per_ref() {
        let a = "a".repeat(40);
        let b = "b".repeat(40);
        let c = "c".repeat(40);
        let mut state = RepoState::empty();
        state.merge_push(&delta(&[("refs/heads/main", ZERO, &a)]));
        // A racing push prepared against the pre-`a` snapshot: its stale
        // main update fails, but the branch update in the same push lands.
        let out = state.merge_push(&delta(&[
            ("refs/heads/main", ZERO, &b),
            ("refs/heads/feature", ZERO, &c),
        ]));
        assert!(out.applied);
        assert_eq!(out.results[0].as_deref(), Some("fetch first"));
        assert_eq!(out.results[1], None);
        assert_eq!(state.refs["refs/heads/main"], a);
        assert_eq!(state.refs["refs/heads/feature"], c);
    }

    #[test]
    fn merge_push_all_stale_leaves_state_untouched() {
        let a = "a".repeat(40);
        let b = "b".repeat(40);
        let mut state = RepoState::empty();
        state.merge_push(&delta(&[("refs/heads/main", ZERO, &a)]));
        let before = state.clone();
        let mut d = delta(&[("refs/heads/main", &b, &a)]);
        d.new_pack = Some(PackMeta {
            id: "p-x".into(),
            bytes: 1,
            objects: 1,
        });
        let out = state.merge_push(&d);
        assert!(!out.applied);
        assert_eq!(state, before, "no pack/filelog append, no timestamp");
    }

    #[test]
    fn merge_push_delete_and_head_fallback() {
        let a = "a".repeat(40);
        let mut state = RepoState::empty();
        state.merge_push(&delta(&[("refs/heads/dev", ZERO, &a)]));
        assert_eq!(state.head, "refs/heads/dev", "fallback picked first branch");
        state.merge_push(&delta(&[("refs/heads/main", ZERO, &a)]));
        let out = state.merge_push(&delta(&[("refs/heads/dev", &a, ZERO)]));
        assert!(out.applied);
        assert!(!state.refs.contains_key("refs/heads/dev"));
        assert_eq!(state.head, "refs/heads/main");
    }

    #[test]
    fn merge_push_replay_is_idempotent() {
        let a = "a".repeat(40);
        let mut d = delta(&[("refs/heads/main", ZERO, &a)]);
        d.new_pack = Some(PackMeta {
            id: "p-1".into(),
            bytes: 10,
            objects: 2,
        });
        d.filelog = Some("p-1".into());
        let mut state = RepoState::empty();
        assert!(state.merge_push(&d).applied);
        // A replayed delta must not double-append; the ref update itself
        // reports `fetch first` (old no longer matches) but pack/filelog
        // stay single.
        state.merge_push(&d);
        assert_eq!(state.packs.len(), 1);
        assert_eq!(state.filelog.len(), 1);
    }

    fn pack(id: &str) -> PackMeta {
        PackMeta {
            id: id.to_string(),
            bytes: 10,
            objects: 2,
        }
    }

    fn swap(
        remove: &[&str],
        new_pack: &str,
        remove_fl: &[&str],
        new_fl: Option<&str>,
    ) -> RepackSwap {
        RepackSwap {
            remove_packs: remove.iter().map(|s| s.to_string()).collect(),
            new_pack: Some(pack(new_pack)),
            remove_filelog: remove_fl.iter().map(|s| s.to_string()).collect(),
            new_filelog: new_fl.map(String::from),
            now_ms: 1000,
            sweep: Vec::new(),
        }
    }

    #[test]
    fn merge_repack_replaces_in_place_and_retires() {
        let mut state = RepoState::empty();
        state.packs = vec![pack("base"), pack("p1"), pack("p2"), pack("p3")];
        state.filelog = vec!["p1".into(), "p2".into(), "p3".into()];
        let ok = state.merge_repack(&swap(&["p1", "p2"], "m-1", &["p1", "p2"], Some("m-1")));
        assert!(ok);
        let ids: Vec<&str> = state.packs.iter().map(|p| p.id.as_str()).collect();
        assert_eq!(ids, vec!["base", "m-1", "p3"], "in-place, order preserved");
        assert_eq!(state.filelog, vec!["m-1".to_string(), "p3".to_string()]);
        // Consumed ids are retired (deduped: pack + segment share an id),
        // not gone from storage yet.
        let retired: Vec<&str> = state.retired.iter().map(|r| r.id.as_str()).collect();
        assert_eq!(retired, vec!["p1", "p2"]);
        assert!(state.retired.iter().all(|r| r.ms == 1000));
    }

    #[test]
    fn merge_repack_commutes_with_racing_push_appends() {
        // Repack planned against [p1, p2]; a push appends p3 before the swap
        // lands. The swap still applies; p3 is untouched.
        let mut state = RepoState::empty();
        state.packs = vec![pack("p1"), pack("p2")];
        state.merge_push(&PushDelta {
            ref_updates: vec![RefDelta {
                name: "refs/heads/x".into(),
                old: ZERO.into(),
                new: "a".repeat(40),
            }],
            new_pack: Some(pack("p3")),
            filelog: Some("p3".into()),
            last_push_ms: 1,
            inline: None,
            inline_budget: 0,
        });
        let ok = state.merge_repack(&swap(&["p1", "p2"], "m-1", &[], None));
        assert!(ok, "push appends never invalidate a repack swap");
        let ids: Vec<&str> = state.packs.iter().map(|p| p.id.as_str()).collect();
        assert_eq!(ids, vec!["m-1", "p3"]);
        assert_eq!(state.filelog, vec!["p3".to_string()]);
    }

    #[test]
    fn merge_repack_conflicts_when_a_consumed_pack_is_gone() {
        // A racing repack already consumed p1: the swap must not apply.
        let mut state = RepoState::empty();
        state.packs = vec![pack("m-other"), pack("p2")];
        state.filelog = vec!["p2".into()];
        let before = state.clone();
        let ok = state.merge_repack(&swap(&["p1", "p2"], "m-1", &[], None));
        assert!(!ok);
        assert_eq!(state, before, "state untouched on conflict");
    }

    #[test]
    fn merge_repack_sweep_clears_retired() {
        let mut state = RepoState::empty();
        state.packs = vec![pack("p1"), pack("p2"), pack("p3")];
        assert!(state.merge_repack(&swap(&["p1", "p2"], "m-1", &[], None)));
        assert_eq!(state.retired.len(), 2);
        // Next run: consolidates [m-1, p3] and sweeps the expired ids.
        let mut s2 = swap(&["m-1", "p3"], "m-2", &[], None);
        s2.sweep = vec!["p1".into(), "p2".into()];
        assert!(state.merge_repack(&s2));
        let retired: Vec<&str> = state.retired.iter().map(|r| r.id.as_str()).collect();
        assert_eq!(retired, vec!["m-1", "p3"], "old sweep out, new retire in");
        // Sweep-only swap (NoOp run with expired retired ids).
        let clear = RepackSwap {
            remove_packs: Vec::new(),
            new_pack: None,
            remove_filelog: Vec::new(),
            new_filelog: None,
            now_ms: 2000,
            sweep: vec!["m-1".into(), "p3".into()],
        };
        assert!(state.merge_repack(&clear));
        assert!(state.retired.is_empty());
        let ids: Vec<&str> = state.packs.iter().map(|p| p.id.as_str()).collect();
        assert_eq!(ids, vec!["m-2"]);
    }

    fn inline_delta(id: &str, refname: &str, oid: &str, len: usize, budget: u64) -> PushDelta {
        let mut d = delta(&[(refname, ZERO, oid)]);
        d.new_pack = Some(pack(id));
        d.filelog = Some(id.to_string());
        d.inline = Some(InlinePack {
            pack: Blob::new(vec![1; len]),
            index: Blob::new(vec![2; len]),
            filelog: Some(Blob::new(vec![3; len])),
        });
        d.inline_budget = budget;
        d
    }

    #[test]
    fn merge_push_stores_inline_bytes_with_the_pack() {
        let mut state = RepoState::empty();
        let out = state.merge_push(&inline_delta(
            "p-1",
            "refs/heads/main",
            &"a".repeat(40),
            10,
            100,
        ));
        assert!(out.applied && !out.inline_refused);
        assert_eq!(state.inline_bytes(), 30);
        assert!(state.inline.contains_key("p-1"));
    }

    #[test]
    fn merge_push_refuses_inline_over_budget_untouched() {
        let mut state = RepoState::empty();
        assert!(
            state
                .merge_push(&inline_delta(
                    "p-1",
                    "refs/heads/a",
                    &"a".repeat(40),
                    10,
                    50
                ))
                .applied
        );
        let before = state.clone();
        let out = state.merge_push(&inline_delta(
            "p-2",
            "refs/heads/b",
            &"b".repeat(40),
            10,
            50,
        ));
        assert!(out.inline_refused && !out.applied);
        assert!(out.results.is_empty());
        assert_eq!(state, before, "a refused push changes nothing");
    }

    #[test]
    fn merge_push_replayed_inline_delta_is_not_refused() {
        let mut state = RepoState::empty();
        let d = inline_delta("p-1", "refs/heads/main", &"a".repeat(40), 10, 30);
        assert!(state.merge_push(&d).applied);
        let replay = state.merge_push(&d);
        assert!(!replay.inline_refused, "its bytes are already counted");
        assert_eq!(state.inline_bytes(), 30);
    }

    #[test]
    fn merge_push_all_stale_inline_stores_nothing() {
        let mut state = RepoState::empty();
        let mut d = inline_delta("p-1", "refs/heads/main", &"a".repeat(40), 10, 100);
        d.ref_updates[0].old = "b".repeat(40);
        assert!(!state.merge_push(&d).applied);
        assert!(state.inline.is_empty());
    }

    #[test]
    fn merge_repack_drops_consumed_inline_without_retiring() {
        let mut state = RepoState::empty();
        state.merge_push(&inline_delta(
            "p1",
            "refs/heads/a",
            &"a".repeat(40),
            10,
            1000,
        ));
        state.merge_push(&inline_delta(
            "p2",
            "refs/heads/b",
            &"b".repeat(40),
            10,
            1000,
        ));
        state.merge_push(&inline_delta(
            "p3",
            "refs/heads/c",
            &"c".repeat(40),
            10,
            1000,
        ));
        assert!(state.merge_repack(&swap(&["p1", "p2"], "m-1", &["p1", "p2"], Some("m-1"))));
        let inline: Vec<&str> = state.inline.keys().map(String::as_str).collect();
        assert_eq!(inline, vec!["p3"]);
        assert!(state.retired.is_empty(), "inline ids have nothing in R2");
    }

    #[test]
    fn inline_pack_round_trips_through_json() {
        let mut state = RepoState::empty();
        state.merge_push(&inline_delta("p1", "refs/heads/a", &"a".repeat(40), 3, 100));
        let json = serde_json::to_string(&state).unwrap();
        assert!(
            json.contains("\"AQEB\""),
            "base64, not a number array: {json}"
        );
        let back: RepoState = serde_json::from_str(&json).unwrap();
        assert_eq!(back, state);
    }

    #[test]
    fn blob_rejects_invalid_base64() {
        let err = serde_json::from_str::<Blob>("\"not base64!\"").unwrap_err();
        assert!(err.to_string().contains("Invalid"), "{err}");
    }

    #[test]
    fn repack_lease_mutual_exclusion_expiry_release() {
        block_on(async {
            let s = MemStateStore::new();
            // Acquire; a second holder is refused until expiry.
            assert!(s.repack_lease("r", "h1", 1000, 100).await.unwrap());
            assert!(!s.repack_lease("r", "h2", 1050, 100).await.unwrap());
            // Expired: h2 takes over.
            assert!(s.repack_lease("r", "h2", 1101, 100).await.unwrap());
            // Stale holder h1 releasing MUST NOT clobber h2's active lease.
            s.repack_unlease("r", "h1").await.unwrap();
            assert!(!s.repack_lease("r", "h3", 1102, 100).await.unwrap());
            // Active holder h2 releasing frees it immediately.
            s.repack_unlease("r", "h2").await.unwrap();
            assert!(s.repack_lease("r", "h3", 1102, 100).await.unwrap());
            // Leases are per-repo.
            assert!(s.repack_lease("other", "h4", 1103, 100).await.unwrap());
        });
    }

    #[test]
    fn apply_push_bumps_version() {
        block_on(async {
            let s = MemStateStore::new();
            let LoadResult { version: v0, .. } = s.load("r").await.unwrap();
            let out = s
                .apply_push("r", &delta(&[("refs/heads/main", ZERO, &"a".repeat(40))]))
                .await
                .unwrap();
            assert!(out.applied);
            let LoadResult { version: v1, .. } = s.load("r").await.unwrap();
            assert_eq!(v1, v0 + 1);
        });
    }

    #[test]
    fn merge_repack_stamps_last_repack() {
        let mut state = RepoState::empty();
        state.packs = vec![
            PackMeta {
                id: "p1".into(),
                bytes: 1,
                objects: 1,
            },
            PackMeta {
                id: "p2".into(),
                bytes: 1,
                objects: 1,
            },
        ];
        assert!(state.last_repack_ms.is_none());
        assert!(state.merge_repack(&swap(&["p1", "p2"], "m-1", &[], None)));
        assert_eq!(state.last_repack_ms, Some(1000));
    }

    #[test]
    fn load_includes_lease_until() {
        block_on(async {
            let s = MemStateStore::new();
            assert!(s.repack_lease("r", "h1", 1000, 500).await.unwrap());
            let LoadResult { lease_until_ms, .. } = s.load("r").await.unwrap();
            assert_eq!(lease_until_ms, 1500);
        });
    }
}
