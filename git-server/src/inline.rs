//! Small pushes kept in the state document instead of R2.
//!
//! A push whose pack, index, and file-log segment together fit in
//! [`INLINE_PUSH_MAX_BYTES`] can ride along in its [`PushDelta`] and land in
//! [`RepoState::inline`]. That skips three R2 writes and the tip snapshot
//! write on the push path. The state store holds at most
//! [`INLINE_BUDGET_BYTES`] of them per repo; the next repack writes them to
//! R2 inside its consolidated pack and drops them from the document.
//!
//! Readers find those objects through [`InlineOverlay`]: a per-request
//! [`Store`] and [`StateStore`] that remembers the inline objects of every
//! state it loads and serves them before falling back to R2. Every
//! [`crate::repo::Repo`] in production must be built over one, or it cannot
//! read inline packs. Only the overlay returns an [`InlinePolicy`], so a
//! `Repo` over a bare store never writes inline objects in the first place.
//!
//! [`PushDelta`]: crate::refs::PushDelta

use crate::odb::{index_key, pack_key};
use crate::refs::{
    LoadResult, PushApplied, PushDelta, RepackSwap, RepoState, StateError, StateStore,
};
use crate::repo::filelog_key;
use crate::storage::{Result, Store, Uploader};
use async_trait::async_trait;
use std::cell::RefCell;
use std::collections::HashMap;
use std::ops::Deref;
use std::rc::Rc;
use std::sync::Arc;

/// The largest push, counting its pack, index, and file-log segment, that
/// may go in the state document.
pub const INLINE_PUSH_MAX_BYTES: u64 = 64 * 1024;

/// The most inline bytes one repo's state document may hold. Every state
/// load carries them, base64-encoded, so this bounds the cost each request
/// pays for the feature.
pub const INLINE_BUDGET_BYTES: u64 = 256 * 1024;

/// Limits on inline pushes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InlinePolicy {
    pub push_max_bytes: u64,
    pub budget_bytes: u64,
}

impl InlinePolicy {
    pub const PRODUCTION: InlinePolicy = InlinePolicy {
        push_max_bytes: INLINE_PUSH_MAX_BYTES,
        budget_bytes: INLINE_BUDGET_BYTES,
    };

    /// No push goes inline.
    pub const OFF: InlinePolicy = InlinePolicy {
        push_max_bytes: 0,
        budget_bytes: 0,
    };

    /// True when a push of `bytes` may go inline into `state`.
    pub fn admits(&self, state: &RepoState, bytes: u64) -> bool {
        bytes <= self.push_max_bytes && state.inline_bytes() + bytes <= self.budget_bytes
    }
}

/// A read-through map of objects over `base`. Reads check the map first;
/// writes go to `base`.
pub struct ObjectOverlay<S> {
    base: S,
    objects: RefCell<HashMap<String, Arc<[u8]>>>,
}

impl<S> ObjectOverlay<S> {
    pub fn new(base: S) -> Self {
        ObjectOverlay {
            base,
            objects: RefCell::new(HashMap::new()),
        }
    }

    pub fn insert(&self, key: String, bytes: Arc<[u8]>) {
        self.objects.borrow_mut().insert(key, bytes);
    }

    /// Serve `state`'s inline objects. Ids are unique and objects never
    /// change, so objects from older states stay.
    pub fn absorb(&self, repo: &str, state: &RepoState) {
        let mut objects = self.objects.borrow_mut();
        for (id, inline) in &state.inline {
            objects.insert(pack_key(repo, id), inline.pack.0.clone());
            objects.insert(index_key(repo, id), inline.index.0.clone());
            if let Some(filelog) = &inline.filelog {
                objects.insert(filelog_key(repo, id), filelog.0.clone());
            }
        }
    }

    fn lookup(&self, key: &str) -> Option<Arc<[u8]>> {
        self.objects.borrow().get(key).cloned()
    }
}

#[async_trait(?Send)]
impl<S, D> Store for ObjectOverlay<S>
where
    S: Deref<Target = D>,
    D: Store + ?Sized,
{
    async fn put(&self, key: &str, data: Vec<u8>) -> Result<()> {
        self.base.put(key, data).await
    }

    async fn get(&self, key: &str) -> Result<Option<Vec<u8>>> {
        match self.lookup(key) {
            Some(bytes) => Ok(Some(bytes.to_vec())),
            None => self.base.get(key).await,
        }
    }

    async fn get_range(&self, key: &str, offset: u64, len: u64) -> Result<Option<Vec<u8>>> {
        let Some(bytes) = self.lookup(key) else {
            return self.base.get_range(key, offset, len).await;
        };
        let start = (offset as usize).min(bytes.len());
        let end = start.saturating_add(len as usize).min(bytes.len());
        Ok(Some(bytes[start..end].to_vec()))
    }

    async fn size(&self, key: &str) -> Result<Option<u64>> {
        match self.lookup(key) {
            Some(bytes) => Ok(Some(bytes.len() as u64)),
            None => self.base.size(key).await,
        }
    }

    async fn delete(&self, key: &str) -> Result<()> {
        self.objects.borrow_mut().remove(key);
        self.base.delete(key).await
    }

    async fn start_upload(&self, key: &str) -> Result<Box<dyn Uploader>> {
        self.base.start_upload(key).await
    }
}

/// The store and state store for one request. See the module docs.
pub struct InlineOverlay<'a> {
    objects: ObjectOverlay<Rc<dyn Store + 'a>>,
    states: Rc<dyn StateStore + 'a>,
    policy: InlinePolicy,
}

impl<'a> InlineOverlay<'a> {
    pub fn new(
        store: Rc<dyn Store + 'a>,
        states: Rc<dyn StateStore + 'a>,
        policy: InlinePolicy,
    ) -> Self {
        InlineOverlay {
            objects: ObjectOverlay::new(store),
            states,
            policy,
        }
    }
}

#[async_trait(?Send)]
impl Store for InlineOverlay<'_> {
    async fn put(&self, key: &str, data: Vec<u8>) -> Result<()> {
        self.objects.put(key, data).await
    }

    async fn get(&self, key: &str) -> Result<Option<Vec<u8>>> {
        self.objects.get(key).await
    }

    async fn get_range(&self, key: &str, offset: u64, len: u64) -> Result<Option<Vec<u8>>> {
        self.objects.get_range(key, offset, len).await
    }

    async fn size(&self, key: &str) -> Result<Option<u64>> {
        self.objects.size(key).await
    }

    async fn delete(&self, key: &str) -> Result<()> {
        self.objects.delete(key).await
    }

    async fn start_upload(&self, key: &str) -> Result<Box<dyn Uploader>> {
        self.objects.start_upload(key).await
    }

    fn inline_policy(&self) -> Option<InlinePolicy> {
        Some(self.policy)
    }
}

#[async_trait(?Send)]
impl StateStore for InlineOverlay<'_> {
    async fn load(&self, repo: &str) -> std::result::Result<LoadResult, StateError> {
        let loaded = self.states.load(repo).await?;
        self.objects.absorb(repo, &loaded.state);
        Ok(loaded)
    }

    async fn apply_push(
        &self,
        repo: &str,
        delta: &PushDelta,
    ) -> std::result::Result<PushApplied, StateError> {
        self.states.apply_push(repo, delta).await
    }

    async fn apply_repack(
        &self,
        repo: &str,
        swap: &RepackSwap,
    ) -> std::result::Result<bool, StateError> {
        self.states.apply_repack(repo, swap).await
    }

    async fn repack_lease(
        &self,
        repo: &str,
        holder: &str,
        now_ms: i64,
        ttl_ms: i64,
    ) -> std::result::Result<bool, StateError> {
        self.states.repack_lease(repo, holder, now_ms, ttl_ms).await
    }

    async fn repack_unlease(
        &self,
        repo: &str,
        holder: &str,
    ) -> std::result::Result<(), StateError> {
        self.states.repack_unlease(repo, holder).await
    }
}
