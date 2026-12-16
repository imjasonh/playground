//! [`NodeEngine`], the storage logic that one node runs against an
//! [`AsyncObjectStore`]: it resolves branches to page maps, takes and renews
//! the writer lease, commits batches as LTX segments behind a ref
//! compare-and-swap, compacts segments, and garbage-collects objects
//! that no ref or manifest still names.

use crate::cache::FrameKey;
use crate::cache::Tier1Arena;
use crate::cache::Tier2Cache;
use crate::cache::Tier2SlabCache;
use crate::ltx::decode_ltx_index_tail;
use crate::ltx::decode_ltx_segment;
use crate::ltx::encode_ltx_segment;
use crate::ltx::verify_frame_checksum;
use crate::ltx::LtxError;
use crate::ltx::LtxIndexEntry;
use crate::ltx::DEFAULT_PAGE_SIZE;
use crate::metrics::CacheTier;
use crate::metrics::Counter;
use crate::metrics::Gauge;
use crate::metrics::Labels;
use crate::metrics::Latency;
use crate::metrics::NodeMetrics;
use crate::metrics::Telemetry;
use crate::pagemap::decode_metadata;
use crate::pagemap::encode_metadata;
use crate::pagemap::validate_branch_name;
use crate::pagemap::BatchBuffer;
use crate::pagemap::BranchRef;
use crate::pagemap::GcLockDoc;
use crate::pagemap::LeaseDoc;
use crate::pagemap::Manifest;
use crate::pagemap::PageMap;
use crate::pagemap::PrefetchPlan;
use crate::pagemap::RefState;
use crate::pagemap::SegmentMeta;
use crate::store::AsyncObjectStore;
use crate::store::CasWriteOutcome;
use crate::store::ObjectMeta;
use crate::store::PutCondition;
use crate::store::StoreError;
use serde::de::DeserializeOwned;
use serde::Deserialize;
use serde::Serialize;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fmt;
use std::sync::Arc;

/// What a segment's key says about it: its branch, its compaction level, the
/// transaction IDs it covers, and the epoch of the leader that wrote it.
#[derive(Debug, Clone, Copy)]
pub struct SegmentName<'a> {
    pub branch: &'a str,
    pub level: u8,
    pub min_txid: u64,
    pub max_txid: u64,
    pub epoch: u64,
}

/// How many keys a segment upload tries before it gives up.
const SEGMENT_KEY_ATTEMPTS: usize = 8;

/// How many manifests, and how many page maps, a node caches. Every commit
/// adds one of each.
const MAX_CACHED_MANIFESTS: usize = 64;

/// How many segment indexes a node caches before it drops those that the
/// manifest it is working with doesn't name.
const MAX_CACHED_INDEXES: usize = 1024;

pub const DEFAULT_LEASE_TTL_MS: i64 = 3_000;
pub const DEFAULT_GC_GRACE_MS: i64 = 600_000;
pub const DEFAULT_L0_COMPACT_THRESHOLD: usize = 16;

/// Errors produced by the object-storage sequencer and branch manager.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SequencerError {
    Store(StoreError),
    Ltx(LtxError),
    InvalidBranch(String),
    BranchNotFound(String),
    BranchAlreadyExists(String),
    ProtectedBranch(String),
    LeaseHeldByOther {
        branch: String,
        holder: String,
        epoch: u64,
        expires_at_ms: i64,
    },
    Fenced {
        branch: String,
        local_epoch: u64,
        remote_epoch: u64,
    },
    CasConflict(String),
    GcRaceDetected(String),
    CorruptMetadata(String),
    /// A manifest's page size differs from this node's `NodeConfig::page_size`, which sizes
    /// the Tier 1 frames.
    PageSizeMismatch {
        manifest: u32,
        configured: u32,
    },
}

impl fmt::Display for SequencerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Store(e) => write!(f, "{e}"),
            Self::Ltx(e) => write!(f, "{e}"),
            Self::InvalidBranch(msg) => write!(f, "{msg}"),
            Self::BranchNotFound(b) => write!(f, "branch '{b}' does not exist"),
            Self::BranchAlreadyExists(b) => write!(f, "branch '{b}' already exists"),
            Self::ProtectedBranch(b) => write!(f, "branch '{b}' is protected and cannot be deleted"),
            Self::LeaseHeldByOther {
                branch,
                holder,
                epoch,
                expires_at_ms,
            } => write!(
                f,
                "lease on branch '{branch}' is held by '{holder}' (epoch {epoch}) until {expires_at_ms}"
            ),
            Self::Fenced {
                branch,
                local_epoch,
                remote_epoch,
            } => write!(
                f,
                "fenced zombie leader on branch '{branch}': local epoch {local_epoch} < remote epoch {remote_epoch}"
            ),
            Self::CasConflict(msg) => write!(f, "CAS precondition conflict: {msg}"),
            Self::GcRaceDetected(msg) => write!(f, "GC race prevented: {msg}"),
            Self::CorruptMetadata(msg) => write!(f, "corrupt storage metadata: {msg}"),
            Self::PageSizeMismatch {
                manifest,
                configured,
            } => write!(
                f,
                "the database uses {manifest}-byte pages but this node is configured for {configured}-byte pages; set NodeConfig::page_size to {manifest}"
            ),
        }
    }
}

impl std::error::Error for SequencerError {}

impl From<StoreError> for SequencerError {
    fn from(e: StoreError) -> Self {
        Self::Store(e)
    }
}

impl From<LtxError> for SequencerError {
    fn from(e: LtxError) -> Self {
        Self::Ltx(e)
    }
}

/// Object-store path builder for a single `<db_id>` prefix.
#[derive(Debug, Clone)]
pub struct DbKeys {
    pub db_id: String,
}

impl DbKeys {
    pub fn new(db_id: impl Into<String>) -> Self {
        Self {
            db_id: db_id.into(),
        }
    }

    pub fn ref_key(&self, branch: &str) -> String {
        format!("{}/refs/{branch}.json", self.db_id)
    }

    pub fn refs_prefix(&self) -> String {
        format!("{}/refs/", self.db_id)
    }

    pub fn lease_rel(&self, branch: &str) -> String {
        format!("leases/{branch}.json")
    }

    pub fn full_key(&self, rel: &str) -> String {
        format!("{}/{rel}", self.db_id)
    }

    pub fn manifest_rel(&self, branch: &str, tip_txid: u64, epoch: u64, tag: &str) -> String {
        format!("manifests/{tip_txid:09}-e{epoch}-{tag}-{branch}.json")
    }

    /// Returns the key of `segment` under `<db_id>/`. `tag` comes from
    /// [`NodeEngine::unique_tag`].
    pub fn segment_rel(&self, segment: &SegmentName<'_>, tag: &str) -> String {
        let SegmentName {
            branch,
            level,
            min_txid,
            max_txid,
            epoch,
        } = segment;
        format!("{branch}/l{level}/{min_txid:09}-{max_txid:09}-e{epoch}-{tag}.ltx")
    }

    pub fn gc_lock_key(&self) -> String {
        format!("{}/gc_lock.json", self.db_id)
    }

    pub fn db_prefix(&self) -> String {
        format!("{}/", self.db_id)
    }
}

/// What a commit records as the new manifest's `pre_deploy_manifest`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PreDeployPin {
    /// Carry forward the value of the manifest that the commit builds on.
    Keep,
    /// Record the manifest that the commit replaces as the branch's head. The ref
    /// pins that manifest until the commit lands and the new head pins it after,
    /// so a GC sweep never finds its segments unreferenced.
    Head,
}

/// Active resolved snapshot for a branch (or historical `txid` pin).
#[derive(Debug, Clone)]
pub struct BranchState {
    pub branch: String,
    pub branch_ref: Option<BranchRef>,
    pub ref_etag: Option<String>,
    pub manifest: Manifest,
    pub pagemap: Arc<PageMap>,
}

impl BranchState {
    /// The manifest that the branch's ref names, or `None` for a branch with no
    /// commits.
    pub fn head_manifest(&self) -> Option<&str> {
        self.branch_ref
            .as_ref()
            .map(|branch_ref| branch_ref.head_manifest.as_str())
    }
}

/// Configuration for a stateless compute node's VFS cache and sequencer.
#[derive(Debug, Clone)]
pub struct NodeConfig {
    pub node_id: String,
    pub db_id: String,
    pub page_size: u32,
    pub tier1_frames: usize,
    pub tier2_bytes: usize,
    pub lease_ttl_ms: i64,
    pub l0_compact_threshold: usize,
    pub gc_grace_ms: i64,
    pub prefetch_max_bytes: u32,
    /// Base URL that this node writes into the leases it holds, so other nodes
    /// can forward writes to it.
    pub advertise_url: Option<String>,
    /// Sink and clock that receive this node's metrics.
    pub telemetry: Telemetry,
    /// Tier 2 cache to share with the other nodes in the process, such as a
    /// file-backed slab. `None` gives the node its own in-memory cache of
    /// `tier2_bytes`.
    pub tier2_cache: Option<Arc<dyn Tier2Cache>>,
}

impl Default for NodeConfig {
    fn default() -> Self {
        Self {
            node_id: "node-default".to_string(),
            db_id: "default".to_string(),
            page_size: DEFAULT_PAGE_SIZE,
            tier1_frames: 256,
            tier2_bytes: 4 * 1024 * 1024,
            lease_ttl_ms: DEFAULT_LEASE_TTL_MS,
            l0_compact_threshold: DEFAULT_L0_COMPACT_THRESHOLD,
            gc_grace_ms: DEFAULT_GC_GRACE_MS,
            prefetch_max_bytes: crate::pagemap::DEFAULT_PREFETCH_MAX_BYTES,
            advertise_url: None,
            telemetry: Telemetry::default(),
            tier2_cache: None,
        }
    }
}

/// A map that keeps the [`MAX_CACHED_MANIFESTS`] entries it used last.
struct LruMap<K, V> {
    clock: u64,
    entries: BTreeMap<K, (u64, V)>,
}

impl<K, V> Default for LruMap<K, V> {
    fn default() -> Self {
        Self {
            clock: 0,
            entries: BTreeMap::new(),
        }
    }
}

impl<K: Ord + Clone, V> LruMap<K, V> {
    fn get<Q: Ord + ?Sized>(&mut self, key: &Q) -> Option<&V>
    where
        K: std::borrow::Borrow<Q>,
    {
        self.clock += 1;
        let (used, value) = self.entries.get_mut(key)?;
        *used = self.clock;
        Some(value)
    }

    fn insert(&mut self, key: K, value: V) {
        self.clock += 1;
        self.entries.insert(key, (self.clock, value));
        if self.entries.len() > MAX_CACHED_MANIFESTS {
            let oldest = self
                .entries
                .iter()
                .min_by_key(|(_, (used, _))| *used)
                .map(|(key, _)| key.clone())
                .expect("the map is not empty");
            self.entries.remove(&oldest);
        }
    }
}

/// Per-node cache, lease table, manifest/index cache, and telemetry state.
pub struct NodeEngine {
    pub cfg: NodeConfig,
    pub keys: DbKeys,
    pub tier1: Tier1Arena,
    pub tier2: Arc<dyn Tier2Cache>,
    pub metrics: NodeMetrics,
    manifest_cache: LruMap<String, Manifest>,
    index_cache: BTreeMap<String, Vec<LtxIndexEntry>>,
    pagemap_cache: LruMap<(String, Option<u64>), Arc<PageMap>>,
    leases: BTreeMap<String, LeaseDoc>,
    manifest_nonce: u64,
}

impl NodeEngine {
    pub fn new(cfg: NodeConfig) -> Self {
        let keys = DbKeys::new(cfg.db_id.clone());
        let tier1 = Tier1Arena::new(cfg.page_size, cfg.tier1_frames);
        let tier2 = cfg
            .tier2_cache
            .clone()
            .unwrap_or_else(|| Arc::new(Tier2SlabCache::new(cfg.tier2_bytes)));
        let metrics = NodeMetrics::new(cfg.telemetry.clone());
        Self {
            cfg,
            keys,
            tier1,
            tier2,
            metrics,
            manifest_cache: LruMap::default(),
            index_cache: BTreeMap::new(),
            pagemap_cache: LruMap::default(),
            leases: BTreeMap::new(),
            manifest_nonce: 0,
        }
    }

    /// Returns a tag for an object key that no other key has used.
    ///
    /// Segments and manifests are immutable, and every cache keys them by
    /// their object key, so a key must never name two different objects, even
    /// after GC deletes the first one. The node ID, the time, and a counter
    /// keep the tag unique across nodes and across restarts of one node.
    pub fn unique_tag(&mut self, prefix: &str, now_ms: i64) -> String {
        self.manifest_nonce += 1;
        format!(
            "{prefix}{}-{now_ms}-{}",
            self.cfg.node_id, self.manifest_nonce
        )
    }

    /// Uploads `bytes` as a segment at a key that no object has, and returns
    /// the key under `<db_id>/`.
    ///
    /// The tag makes the key new, and `If-None-Match: *` makes sure: writing
    /// over a segment isn't safe, because a GC sweep that listed the old
    /// object as garbage would delete the new one, and a node that cached the
    /// old object's pages would go on reading them.
    async fn put_new_segment<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        segment: &SegmentName<'_>,
        bytes: &[u8],
        now_ms: i64,
    ) -> Result<String, SequencerError> {
        for _ in 0..SEGMENT_KEY_ATTEMPTS {
            let tag = self.unique_tag("s", now_ms);
            let rel = self.keys.segment_rel(segment, &tag);
            let outcome = store
                .put_conditional(
                    &self.keys.full_key(&rel),
                    bytes.to_vec(),
                    PutCondition::IfNoneMatchStar,
                    now_ms,
                )
                .await?;
            if matches!(outcome, CasWriteOutcome::Committed(_)) {
                return Ok(rel);
            }
        }
        Err(SequencerError::CasConflict(format!(
            "no free key for a segment of branch '{}' after {SEGMENT_KEY_ATTEMPTS} attempts",
            segment.branch
        )))
    }

    fn cache_index(&mut self, segment_key: String, index: Vec<LtxIndexEntry>, manifest: &Manifest) {
        self.index_cache.insert(segment_key, index);
        if self.index_cache.len() > MAX_CACHED_INDEXES {
            self.index_cache
                .retain(|key, _| manifest.segments.iter().any(|seg| seg.key == *key));
        }
    }

    pub fn cached_lease_epoch(&self, branch: &str) -> Option<u64> {
        self.leases.get(branch).map(|doc| doc.epoch)
    }

    pub fn drop_lease(&mut self, branch: &str) {
        self.leases.remove(branch);
    }

    /// Loads an immutable [`Manifest`] by its `<db_id>`-relative key (caching across calls).
    pub async fn load_manifest<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        manifest_rel: &str,
    ) -> Result<Manifest, SequencerError> {
        if let Some(m) = self.manifest_cache.get(manifest_rel) {
            return Ok(m.clone());
        }
        let full = self.keys.full_key(manifest_rel);
        let read = read_metadata::<Manifest, S>(store, &full).await;
        if matches!(read, Err(SequencerError::CorruptMetadata(_))) {
            self.metrics.add(Counter::ChecksumFailures, Labels::NONE, 1);
        }
        let Some((manifest, _)) = read? else {
            return Err(SequencerError::CorruptMetadata(format!(
                "missing manifest object {full}"
            )));
        };
        if manifest.page_size != self.cfg.page_size {
            return Err(SequencerError::PageSizeMismatch {
                manifest: manifest.page_size,
                configured: self.cfg.page_size,
            });
        }
        self.manifest_cache
            .insert(manifest_rel.to_string(), manifest.clone());
        Ok(manifest)
    }

    /// Resolves `refs/<branch>.json`, fetches any missing LTX segment index tails in single
    /// `Range` requests, and compiles an immutable [`Arc<PageMap>`].
    pub async fn resolve_branch<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        branch: &str,
        snapshot_txid: Option<u64>,
        now_ms: i64,
    ) -> Result<BranchState, SequencerError> {
        validate_branch_name(branch).map_err(SequencerError::InvalidBranch)?;
        let ref_key = self.keys.ref_key(branch);
        let read = read_metadata::<BranchRef, S>(store, &ref_key).await;
        if matches!(read, Err(SequencerError::CorruptMetadata(_))) {
            self.metrics.add(Counter::ChecksumFailures, Labels::NONE, 1);
        }
        let Some((branch_ref, ref_meta)) = read? else {
            if branch == "main" && snapshot_txid.is_none() {
                let manifest = Manifest::empty("main", self.cfg.page_size);
                return Ok(BranchState {
                    branch: "main".to_string(),
                    branch_ref: None,
                    ref_etag: None,
                    manifest,
                    pagemap: Arc::new(PageMap::new(self.cfg.page_size)),
                });
            }
            return Err(SequencerError::BranchNotFound(branch.to_string()));
        };

        if !branch_ref.is_live() {
            return Err(SequencerError::BranchNotFound(format!(
                "{branch} (fork in progress)"
            )));
        }
        if branch_ref.is_expired(now_ms) {
            return Err(SequencerError::BranchNotFound(format!(
                "{branch} (expired)"
            )));
        }

        let pagemap = self
            .build_pagemap_for_manifest(store, &branch_ref.head_manifest, snapshot_txid)
            .await?;
        let manifest = self.load_manifest(store, &branch_ref.head_manifest).await?;
        self.metrics.set(
            Gauge::L0Segments,
            manifest.segments.iter().filter(|s| s.level == 0).count() as u64,
        );

        Ok(BranchState {
            branch: branch.to_string(),
            branch_ref: Some(branch_ref),
            ref_etag: Some(ref_meta.etag),
            manifest,
            pagemap,
        })
    }

    /// Resolves an arbitrary immutable manifest key into an [`Arc<PageMap>`].
    pub async fn build_pagemap_for_manifest<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        manifest_rel: &str,
        snapshot_txid: Option<u64>,
    ) -> Result<Arc<PageMap>, SequencerError> {
        let cache_key = (manifest_rel.to_string(), snapshot_txid);
        if let Some(pm) = self.pagemap_cache.get(&cache_key) {
            return Ok(Arc::clone(pm));
        }
        let manifest = self.load_manifest(store, manifest_rel).await?;
        for seg in &manifest.segments {
            if snapshot_txid.is_some_and(|cap| seg.max_txid > cap) {
                continue;
            }
            if !self.index_cache.contains_key(&seg.key) {
                let full_seg = self.keys.full_key(&seg.key);
                let tail_len = seg.bytes.checked_sub(seg.index_offset).ok_or_else(|| {
                    SequencerError::CorruptMetadata(format!(
                        "segment {} bytes {} < index_offset {}",
                        seg.key, seg.bytes, seg.index_offset
                    ))
                })?;
                let Some(tail_bytes) = store
                    .get_range(&full_seg, seg.index_offset, tail_len)
                    .await?
                else {
                    return Err(SequencerError::CorruptMetadata(format!(
                        "missing LTX segment {full_seg}"
                    )));
                };
                let entries = match decode_ltx_index_tail(
                    &tail_bytes,
                    seg.index_offset,
                    manifest.page_size,
                ) {
                    Ok(entries) => entries,
                    Err(e) => {
                        self.metrics.add(Counter::ChecksumFailures, Labels::NONE, 1);
                        return Err(SequencerError::Ltx(e));
                    }
                };
                self.cache_index(seg.key.clone(), entries, &manifest);
            }
        }
        let pm = Arc::new(
            PageMap::from_manifest(&manifest, &self.index_cache, snapshot_txid)
                .map_err(SequencerError::CorruptMetadata)?,
        );
        self.pagemap_cache.insert(cache_key, Arc::clone(&pm));
        Ok(pm)
    }

    /// Executes a coalesced `Range` fetch for a cold page miss, verifies per-frame CRC64,
    /// populates Tier 2 warm slab and Tier 1 RAM arena, and returns all fetched pages.
    pub async fn hydrate_prefetch<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        plan: &PrefetchPlan,
    ) -> Result<Vec<(u32, Vec<u8>)>, SequencerError> {
        let full_seg = self.keys.full_key(&plan.segment_key);
        let fetch_started = self.metrics.start_timer();
        let Some(range_bytes) = store
            .get_range(&full_seg, plan.start_offset, plan.total_len as u64)
            .await?
        else {
            return Err(SequencerError::CorruptMetadata(format!(
                "missing segment on prefetch: {full_seg}"
            )));
        };
        if range_bytes.len() < plan.total_len as usize {
            return Err(SequencerError::Ltx(LtxError::Truncated {
                context: "prefetch_range",
                needed: plan.total_len as usize,
                actual: range_bytes.len(),
            }));
        }

        self.metrics
            .observe_since(Latency::Tier3Fetch, Labels::NONE, fetch_started);
        self.metrics
            .add(Counter::PageReads, Labels::tier(CacheTier::Origin), 1);
        self.metrics.add(
            Counter::PrefetchBytesFetched,
            Labels::NONE,
            plan.total_len as u64,
        );

        let mut out = Vec::with_capacity(plan.pages.len());
        for p in &plan.pages {
            let slice = &range_bytes[p.rel_offset..p.rel_offset + p.len];
            if let Err(e) = verify_frame_checksum(slice, p.frame_crc64) {
                self.metrics.add(Counter::ChecksumFailures, Labels::NONE, 1);
                return Err(SequencerError::Ltx(e));
            }
            let fk = FrameKey::new(Arc::clone(&plan.segment_key), p.pgno);
            self.tier2.put(&fk, slice, p.frame_crc64);
            self.tier1.insert(fk, p.page_kind, slice);
            out.push((p.pgno, slice.to_vec()));
        }
        Ok(out)
    }

    /// Reads the writer lease of `branch` from the store. A lease past its
    /// `expires_at_ms` is still returned.
    pub async fn read_lease<S: AsyncObjectStore + ?Sized>(
        &self,
        store: &S,
        branch: &str,
    ) -> Result<Option<LeaseDoc>, SequencerError> {
        let lease_full = self.keys.full_key(&self.keys.lease_rel(branch));
        Ok(read_metadata::<LeaseDoc, S>(store, &lease_full)
            .await?
            .map(|(doc, _)| doc))
    }

    /// Expires every writer lease held by this node across all branches, using
    /// conditional `If-Match` puts so a lease already taken by another node is
    /// left alone.
    pub async fn release_leases<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        now_ms: i64,
    ) -> Result<(), SequencerError> {
        let prefix = self.keys.full_key("leases/");
        for object in store.list_prefix(&prefix).await? {
            let Some((mut lease, meta)) = read_metadata::<LeaseDoc, S>(store, &object.key).await?
            else {
                continue;
            };
            if lease.leader_id != self.cfg.node_id || lease.expires_at_ms == 0 {
                continue;
            }
            lease.expires_at_ms = 0;
            // A failed precondition means another node took the lease.
            let _ = store
                .put_conditional(
                    &object.key,
                    encode_metadata(&lease),
                    PutCondition::IfMatch(meta.etag),
                    now_ms,
                )
                .await?;
        }
        self.leases.clear();
        Ok(())
    }

    /// Acquires or renews the branch writer lease via ETag CAS (`If-None-Match` / `If-Match`),
    /// returning the fenced monotonic `epoch`.
    pub async fn ensure_lease<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        branch: &str,
        min_epoch_floor: u64,
        now_ms: i64,
    ) -> Result<u64, SequencerError> {
        let renew_margin = (self.cfg.lease_ttl_ms / 3).max(1);
        if let Some(held) = self.leases.get(branch) {
            if held.leader_id == self.cfg.node_id
                && held.epoch >= min_epoch_floor
                && now_ms + renew_margin < held.expires_at_ms
            {
                return Ok(held.epoch);
            }
        }

        let lease_full = self.keys.full_key(&self.keys.lease_rel(branch));
        let current = read_metadata::<LeaseDoc, S>(store, &lease_full).await?;
        let (next_doc, cond) = match current {
            None => (
                LeaseDoc {
                    leader_id: self.cfg.node_id.clone(),
                    epoch: min_epoch_floor + 1,
                    expires_at_ms: now_ms + self.cfg.lease_ttl_ms,
                    leader_url: self.cfg.advertise_url.clone(),
                },
                PutCondition::IfNoneMatchStar,
            ),
            Some((existing, meta)) => {
                if existing.leader_id != self.cfg.node_id && now_ms < existing.expires_at_ms {
                    self.leases.remove(branch);
                    return Err(SequencerError::LeaseHeldByOther {
                        branch: branch.to_string(),
                        holder: existing.leader_id,
                        epoch: existing.epoch,
                        expires_at_ms: existing.expires_at_ms,
                    });
                }
                let next_epoch = if existing.leader_id == self.cfg.node_id
                    && now_ms < existing.expires_at_ms
                    && existing.epoch >= min_epoch_floor
                {
                    existing.epoch
                } else {
                    existing.epoch.max(min_epoch_floor) + 1
                };
                (
                    LeaseDoc {
                        leader_id: self.cfg.node_id.clone(),
                        epoch: next_epoch,
                        expires_at_ms: now_ms + self.cfg.lease_ttl_ms,
                        leader_url: self.cfg.advertise_url.clone(),
                    },
                    PutCondition::IfMatch(meta.etag),
                )
            }
        };

        let payload = encode_metadata(&next_doc);
        match store
            .put_conditional(&lease_full, payload, cond, now_ms)
            .await?
        {
            CasWriteOutcome::Committed(_) => {
                self.metrics
                    .add(Counter::LeaseAcquisitions, Labels::NONE, 1);
                let epoch = next_doc.epoch;
                self.leases.insert(branch.to_string(), next_doc);
                Ok(epoch)
            }
            CasWriteOutcome::PreconditionFailed { .. } => {
                self.leases.remove(branch);
                Err(SequencerError::CasConflict(format!(
                    "lease acquisition raced on branch '{branch}'"
                )))
            }
        }
    }

    /// Commits a coalesced [`BatchBuffer`] to `branch` using two-step immutable L0 + ETag CAS
    /// ref swing with storage-level `epoch` fencing.
    pub async fn commit_batch<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        state: &BranchState,
        batch: &BatchBuffer,
        pre_deploy: PreDeployPin,
        now_ms: i64,
    ) -> Result<BranchState, SequencerError> {
        let commit_started = self.metrics.start_timer();
        let branch = &state.branch;
        // The ref CAS below only catches a commit that lands after `state` was
        // read. A commit that landed between the transaction's snapshot and
        // `state` would have its pages overwritten by this batch's older images.
        if batch.base_head() != state.head_manifest() {
            self.metrics
                .add(Counter::ManifestCasConflicts, Labels::NONE, 1);
            return Err(SequencerError::CasConflict(format!(
                "branch '{branch}' moved from {} to {} after the transaction read it",
                batch.base_head().unwrap_or("no commits"),
                state.head_manifest().unwrap_or("no commits"),
            )));
        }
        let epoch = self
            .ensure_lease(store, branch, state.manifest.epoch, now_ms)
            .await?;

        let tx_span = batch.tx_count().max(1);
        let min_txid = state.manifest.tip_txid + 1;
        let max_txid = state.manifest.tip_txid + tx_span;

        let mut new_segments = state.manifest.segments.clone();
        let mut new_pagemap = (*state.pagemap).clone();
        let mut uploaded: Option<(Arc<str>, Vec<LtxIndexEntry>)> = None;

        if batch.unique_dirty_pages() > 0 {
            let encoded = batch.encode_l0(min_txid, max_txid, epoch)?;
            let name = SegmentName {
                branch,
                level: 0,
                min_txid,
                max_txid,
                epoch,
            };
            let seg_rel = self
                .put_new_segment(store, &name, &encoded.bytes, now_ms)
                .await?;

            let seg_key_arc: Arc<str> = Arc::from(seg_rel.as_str());
            new_pagemap = new_pagemap.apply_segment(
                Arc::clone(&seg_key_arc),
                max_txid,
                epoch,
                batch.db_size_pages(),
                &encoded.index,
            );
            new_segments.push(SegmentMeta {
                level: 0,
                min_txid,
                max_txid,
                key: seg_rel,
                bytes: encoded.bytes.len() as u64,
                index_offset: encoded.header.index_offset,
            });
            uploaded = Some((seg_key_arc, encoded.index));
        } else {
            new_pagemap =
                new_pagemap.apply_segment("", max_txid, epoch, batch.db_size_pages(), &[]);
        }

        let pre_deploy_manifest = match pre_deploy {
            PreDeployPin::Keep => state.manifest.pre_deploy_manifest.clone(),
            PreDeployPin::Head => state
                .branch_ref
                .as_ref()
                .map(|branch_ref| branch_ref.head_manifest.clone()),
        };
        let new_manifest = Manifest {
            branch: branch.clone(),
            epoch,
            tip_txid: max_txid,
            base_txid: state.manifest.base_txid,
            page_size: batch.page_size(),
            db_size_pages: batch.db_size_pages(),
            pre_deploy_manifest,
            segments: new_segments,
        };
        let tag = self.unique_tag("c", now_ms);
        let manifest_rel = self.keys.manifest_rel(branch, max_txid, epoch, &tag);
        let manifest_full = self.keys.full_key(&manifest_rel);
        let manifest_bytes = encode_metadata(&new_manifest);
        store
            .put_conditional(
                &manifest_full,
                manifest_bytes,
                PutCondition::Unconditional,
                now_ms,
            )
            .await?;

        let (new_ref, ref_cond) = match (&state.branch_ref, &state.ref_etag) {
            (Some(prev), Some(etag)) => {
                let mut updated = prev.clone();
                updated.head_manifest = manifest_rel.clone();
                (updated, PutCondition::IfMatch(etag.clone()))
            }
            _ => (
                BranchRef {
                    branch: branch.clone(),
                    parent_branch: None,
                    fork_txid: 0,
                    fork_manifest: None,
                    head_manifest: manifest_rel.clone(),
                    lease_key: self.keys.lease_rel(branch),
                    protected: branch == "main",
                    created_at_ms: now_ms,
                    expires_at_ms: None,
                    state: RefState::Live,
                },
                PutCondition::IfNoneMatchStar,
            ),
        };

        let ref_key = self.keys.ref_key(branch);
        let ref_bytes = encode_metadata(&new_ref);
        match store
            .put_conditional(&ref_key, ref_bytes, ref_cond, now_ms)
            .await?
        {
            CasWriteOutcome::Committed(meta) => {
                if let Some((seg_key, index)) = uploaded {
                    for entry in &index {
                        if let Some(page_bytes) = batch.dirty_pages().get(&entry.pgno) {
                            let fk = FrameKey::new(Arc::clone(&seg_key), entry.pgno);
                            self.tier2.put(&fk, page_bytes, entry.frame_crc64);
                            self.tier1.insert(fk, entry.page_kind, page_bytes);
                        }
                    }
                    self.cache_index(seg_key.to_string(), index, &new_manifest);
                }
                self.manifest_cache
                    .insert(manifest_rel.clone(), new_manifest.clone());
                let arc_pm = Arc::new(new_pagemap);
                self.pagemap_cache
                    .insert((manifest_rel, None), Arc::clone(&arc_pm));

                self.metrics.add(Counter::BatchesFlushed, Labels::NONE, 1);
                self.metrics
                    .add(Counter::BatchTransactions, Labels::NONE, tx_span);
                self.metrics.add(
                    Counter::DirtyPagesIn,
                    Labels::NONE,
                    batch.total_dirty_writes(),
                );
                self.metrics.add(
                    Counter::UniquePagesWritten,
                    Labels::NONE,
                    batch.unique_dirty_pages() as u64,
                );
                self.metrics.set(
                    Gauge::L0Segments,
                    new_manifest
                        .segments
                        .iter()
                        .filter(|s| s.level == 0)
                        .count() as u64,
                );
                self.metrics
                    .observe_since(Latency::Commit, Labels::NONE, commit_started);

                Ok(BranchState {
                    branch: branch.clone(),
                    branch_ref: Some(new_ref),
                    ref_etag: Some(meta.etag),
                    manifest: new_manifest,
                    pagemap: arc_pm,
                })
            }
            CasWriteOutcome::PreconditionFailed { .. } => {
                self.metrics
                    .add(Counter::ManifestCasConflicts, Labels::NONE, 1);
                // Check if a newer leader advanced the branch epoch and fence immediately.
                if let Ok(latest) = self.resolve_branch(store, branch, None, now_ms).await {
                    if latest.manifest.epoch > epoch {
                        self.metrics.add(Counter::FencedDemotions, Labels::NONE, 1);
                        self.leases.remove(branch);
                        return Err(SequencerError::Fenced {
                            branch: branch.clone(),
                            local_epoch: epoch,
                            remote_epoch: latest.manifest.epoch,
                        });
                    }
                }
                Err(SequencerError::CasConflict(format!(
                    "manifest ref CAS failed on branch '{branch}'"
                )))
            }
        }
    }

    /// Non-destructively merges `L0` segments into `L1` (or `L1` into `L2`) when a level's
    /// segment count reaches `cfg.l0_compact_threshold`. Never deletes superseded `.ltx`
    /// objects inline so CoW child branches remain readable.
    pub async fn maybe_compact_branch<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        branch: &str,
        force: bool,
        now_ms: i64,
    ) -> Result<bool, SequencerError> {
        let state = self.resolve_branch(store, branch, None, now_ms).await?;
        let (Some(branch_ref), Some(ref_etag)) = (&state.branch_ref, &state.ref_etag) else {
            return Ok(false);
        };

        // Pick level 0 -> 1 first, then level 1 -> 2.
        let l0_count = state
            .manifest
            .segments
            .iter()
            .filter(|s| s.level == 0)
            .count();
        let l1_count = state
            .manifest
            .segments
            .iter()
            .filter(|s| s.level == 1)
            .count();
        let source_level = if (force && l0_count >= 2) || l0_count >= self.cfg.l0_compact_threshold
        {
            0u8
        } else if (force && l1_count >= 2) || l1_count >= self.cfg.l0_compact_threshold {
            1u8
        } else {
            return Ok(false);
        };
        let target_level = source_level + 1;

        // Only compact segments belonging to `source_level` (ordered by txid).
        let mut to_merge: Vec<SegmentMeta> = state
            .manifest
            .segments
            .iter()
            .filter(|s| s.level == source_level)
            .cloned()
            .collect();
        to_merge.sort_by_key(|s| (s.min_txid, s.max_txid));
        if to_merge.len() < 2 {
            return Ok(false);
        }

        let min_txid = to_merge.first().expect("non-empty").min_txid;
        let max_txid = to_merge.last().expect("non-empty").max_txid;

        let mut merged_pages: BTreeMap<u32, Vec<u8>> = BTreeMap::new();
        for seg in &to_merge {
            let full_seg = self.keys.full_key(&seg.key);
            let Some((raw, _)) = store.get_with_meta(&full_seg).await? else {
                return Err(SequencerError::CorruptMetadata(format!(
                    "missing segment during compaction: {full_seg}"
                )));
            };
            let decoded = match decode_ltx_segment(&raw) {
                Ok(d) => d,
                Err(e) => {
                    self.metrics.add(Counter::ChecksumFailures, Labels::NONE, 1);
                    return Err(SequencerError::Ltx(e));
                }
            };
            for (pgno, buf) in decoded.pages {
                if pgno <= state.manifest.db_size_pages {
                    merged_pages.insert(pgno, buf);
                }
            }
        }

        if merged_pages.is_empty() {
            return Ok(false);
        }

        let epoch = state.manifest.epoch.max(1);
        let encoded = encode_ltx_segment(
            state.manifest.page_size,
            min_txid,
            max_txid,
            epoch,
            state.manifest.db_size_pages,
            &merged_pages,
        )?;
        let name = SegmentName {
            branch,
            level: target_level,
            min_txid,
            max_txid,
            epoch,
        };
        let merged_rel = self
            .put_new_segment(store, &name, &encoded.bytes, now_ms)
            .await?;

        let merged_keys: BTreeSet<&str> = to_merge.iter().map(|s| s.key.as_str()).collect();
        let mut remaining: Vec<SegmentMeta> = state
            .manifest
            .segments
            .iter()
            .filter(|s| !merged_keys.contains(s.key.as_str()))
            .cloned()
            .collect();
        remaining.push(SegmentMeta {
            level: target_level,
            min_txid,
            max_txid,
            key: merged_rel.clone(),
            bytes: encoded.bytes.len() as u64,
            index_offset: encoded.header.index_offset,
        });
        remaining.sort_by_key(|s| (s.min_txid, s.max_txid, std::cmp::Reverse(s.level)));

        let mut new_manifest = state.manifest.clone();
        new_manifest.segments = remaining;
        let tag = self.unique_tag("cmp", now_ms);
        let manifest_rel = self
            .keys
            .manifest_rel(branch, new_manifest.tip_txid, epoch, &tag);
        let manifest_full = self.keys.full_key(&manifest_rel);
        store
            .put_conditional(
                &manifest_full,
                encode_metadata(&new_manifest),
                PutCondition::Unconditional,
                now_ms,
            )
            .await?;

        let mut new_ref = branch_ref.clone();
        new_ref.head_manifest = manifest_rel.clone();
        match store
            .put_conditional(
                &self.keys.ref_key(branch),
                encode_metadata(&new_ref),
                PutCondition::IfMatch(ref_etag.clone()),
                now_ms,
            )
            .await?
        {
            CasWriteOutcome::Committed(_) => {
                self.cache_index(merged_rel, encoded.index, &new_manifest);
                self.manifest_cache.insert(manifest_rel, new_manifest);
                self.metrics.add(Counter::CompactionRuns, Labels::NONE, 1);
                Ok(true)
            }
            CasWriteOutcome::PreconditionFailed { .. } => {
                self.metrics
                    .add(Counter::ManifestCasConflicts, Labels::NONE, 1);
                Ok(false)
            }
        }
    }

    /// Fails when the deletion batch that a GC sweep published in
    /// `<db_id>/gc_lock.json` names one of `candidate_segments`.
    ///
    /// The lock's expiry time doesn't matter here. A sweep that outlives its lock
    /// keeps deleting its batch until it sees that it lost the lock, and a sweep
    /// that takes the lock over republishes the batch.
    pub async fn ensure_no_gc_deletion_race<S: AsyncObjectStore + ?Sized>(
        &self,
        store: &S,
        candidate_segments: &[SegmentMeta],
    ) -> Result<(), SequencerError> {
        let lock_key = self.keys.gc_lock_key();
        let Some((doc, _)) = read_metadata::<GcLockDoc, S>(store, &lock_key).await? else {
            return Ok(());
        };
        let deleting: BTreeSet<&str> = doc.deleting_segments.iter().map(String::as_str).collect();
        for seg in candidate_segments {
            if deleting.contains(seg.key.as_str()) {
                return Err(SequencerError::GcRaceDetected(format!(
                    "segment {} is being swept by GC holder '{}'",
                    seg.key, doc.holder_id
                )));
            }
        }
        Ok(())
    }

    /// Checks that a GC sweep can't delete a segment of a manifest that a new
    /// branch copied from `parent` while the parent's head was `parent_head`.
    ///
    /// Call this once the new branch's ref is durable. A sweep publishes its
    /// deletion batch, then reads the refs again and keeps every segment that
    /// a ref pins. A segment that the parent's head still names was pinned the
    /// whole time. Any other segment became garbage when the parent compacted,
    /// and a sweep that read the refs before the new ref existed deletes it.
    /// That sweep's batch is still published, or the sweep finished and the
    /// segment is gone.
    pub async fn verify_fork_segments<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        parent: &str,
        parent_head: &str,
        segments: &[SegmentMeta],
    ) -> Result<(), SequencerError> {
        let parent_ref = read_metadata::<BranchRef, S>(store, &self.keys.ref_key(parent)).await?;
        let pinned: BTreeSet<String> = match parent_ref {
            Some((current, _)) if !current.is_live() => BTreeSet::new(),
            Some((current, _)) if current.head_manifest == parent_head => return Ok(()),
            Some((current, _)) => {
                let head = self.load_manifest(store, &current.head_manifest).await?;
                head.segments.into_iter().map(|seg| seg.key).collect()
            }
            None => BTreeSet::new(),
        };
        let unpinned: Vec<SegmentMeta> = segments
            .iter()
            .filter(|seg| !pinned.contains(&seg.key))
            .cloned()
            .collect();
        self.ensure_no_gc_deletion_race(store, &unpinned).await?;
        for seg in &unpinned {
            let full = self.keys.full_key(&seg.key);
            if store.head(&full).await?.is_none() {
                return Err(SequencerError::GcRaceDetected(format!(
                    "segment {} was deleted by a GC sweep",
                    seg.key
                )));
            }
        }
        Ok(())
    }

    /// Adds the segments that `branch_ref` keeps alive to `live`: those of its head
    /// manifest, of the head's pre-deploy manifest, and of its fork manifest.
    ///
    /// Fails when a manifest can't be read. Treating an unreadable manifest as
    /// one that pins nothing would let the sweep delete live segments.
    async fn collect_pinned_segments<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        branch_ref: &BranchRef,
        live: &mut BTreeSet<String>,
    ) -> Result<(), SequencerError> {
        let head = self.load_manifest(store, &branch_ref.head_manifest).await?;
        let mut pinned = vec![branch_ref.head_manifest.clone()];
        pinned.extend(head.pre_deploy_manifest);
        pinned.extend(branch_ref.fork_manifest.clone());
        for manifest_rel in pinned {
            let manifest = self.load_manifest(store, &manifest_rel).await?;
            for seg in &manifest.segments {
                live.insert(self.keys.full_key(&seg.key));
            }
        }
        Ok(())
    }

    /// Fails unless `<db_id>/gc_lock.json` still belongs to this node.
    async fn ensure_gc_lock_held<S: AsyncObjectStore + ?Sized>(
        &self,
        store: &S,
    ) -> Result<(), SequencerError> {
        let lock_key = self.keys.gc_lock_key();
        match read_metadata::<GcLockDoc, S>(store, &lock_key).await? {
            Some((doc, _)) if doc.holder_id == self.cfg.node_id => Ok(()),
            _ => Err(SequencerError::CasConflict(
                "gc_lock lost during delete phase".to_string(),
            )),
        }
    }

    /// Runs a multi-branch reference-pinned mark-and-sweep GC cycle:
    /// 1. Acquires `<db_id>/gc_lock.json` via CAS.
    /// 2. Reclaims expired non-protected branch refs and their leases.
    /// 3. Computes `live_segments = union(head, pre_deploy, fork)` across all live branches.
    /// 4. Publishes `deleting_segments` to `gc_lock.json`, reads the refs again to keep
    ///    what a ref pinned in the meantime, and deletes orphaned `.ltx` objects older
    ///    than `cfg.gc_grace_ms`.
    pub async fn gc_sweep<S: AsyncObjectStore + ?Sized>(
        &mut self,
        store: &S,
        now_ms: i64,
    ) -> Result<GcReport, SequencerError> {
        let lock_key = self.keys.gc_lock_key();
        let lock_ttl_ms = 30_000i64;
        let existing_lock = read_metadata::<GcLockDoc, S>(store, &lock_key).await?;
        // A previous holder whose lock expired can still be deleting its batch, so
        // the batch stays published for branch creation to check.
        let (init_cond, inherited) = match existing_lock {
            None => (PutCondition::IfNoneMatchStar, Vec::new()),
            Some((doc, meta)) => {
                if now_ms < doc.expires_at_ms && doc.holder_id != self.cfg.node_id {
                    return Err(SequencerError::GcRaceDetected(format!(
                        "gc_lock held by '{}' until {}",
                        doc.holder_id, doc.expires_at_ms
                    )));
                }
                (PutCondition::IfMatch(meta.etag), doc.deleting_segments)
            }
        };

        let initial_lock = GcLockDoc {
            holder_id: self.cfg.node_id.clone(),
            expires_at_ms: now_ms + lock_ttl_ms,
            deleting_segments: inherited.clone(),
        };
        let lock_meta = match store
            .put_conditional(&lock_key, encode_metadata(&initial_lock), init_cond, now_ms)
            .await?
        {
            CasWriteOutcome::Committed(meta) => meta,
            CasWriteOutcome::PreconditionFailed { .. } => {
                return Err(SequencerError::CasConflict(
                    "gc_lock acquisition raced".to_string(),
                ));
            }
        };

        let ref_objs = store.list_prefix(&self.keys.refs_prefix()).await?;
        let mut expired_branches = Vec::new();
        let mut live_segments = BTreeSet::new();
        let mut ref_keys = BTreeSet::new();

        for obj in &ref_objs {
            let Some((branch_ref, ref_meta)) =
                read_metadata::<BranchRef, S>(store, &obj.key).await?
            else {
                continue;
            };
            if !branch_ref.is_live() {
                // Another fork can replace the ref during the sweep, so the second
                // read of the refs pins what the ref names then.
                ref_keys.insert(obj.key.clone());
                if let RefState::Forking { until_ms } = branch_ref.state {
                    if now_ms < until_ms {
                        self.collect_pinned_segments(store, &branch_ref, &mut live_segments)
                            .await?;
                    } else {
                        // The fork is past its deadline, so stop pinning its segments.
                        // Changing the ref first makes the fork's own update fail if
                        // the fork is slow and not crashed.
                        let mut abandoned = branch_ref.clone();
                        abandoned.state = RefState::Abandoned;
                        store
                            .put_conditional(
                                &obj.key,
                                encode_metadata(&abandoned),
                                PutCondition::IfMatch(ref_meta.etag),
                                now_ms,
                            )
                            .await?;
                    }
                }
                continue;
            }
            if branch_ref.is_expired(now_ms) {
                store.delete(&obj.key).await?;
                let lease_full = self.keys.full_key(&branch_ref.lease_key);
                store.delete(&lease_full).await?;
                expired_branches.push(branch_ref.branch);
                continue;
            }
            self.collect_pinned_segments(store, &branch_ref, &mut live_segments)
                .await?;
            ref_keys.insert(obj.key.clone());
        }

        let all_objs = store.list_prefix(&self.keys.db_prefix()).await?;
        let mut candidates_full = Vec::new();
        let mut candidates_rel = Vec::new();
        let db_pref = self.keys.db_prefix();

        for obj in &all_objs {
            if !obj.key.ends_with(".ltx") {
                continue;
            }
            if live_segments.contains(&obj.key) {
                continue;
            }
            let age_ms = now_ms.saturating_sub(obj.last_modified_ms);
            if age_ms > self.cfg.gc_grace_ms {
                if let Some(rel) = obj.key.strip_prefix(&db_pref) {
                    candidates_rel.push(rel.to_string());
                    // A listing can omit the ref of the branch that wrote the segment.
                    if let Some((branch, _)) = rel.split_once('/') {
                        ref_keys.insert(self.keys.ref_key(branch));
                    }
                }
                candidates_full.push(obj.key.clone());
            }
        }

        if !candidates_full.is_empty() {
            let deleting_segments: BTreeSet<String> =
                inherited.into_iter().chain(candidates_rel).collect();
            let deleting_lock = GcLockDoc {
                holder_id: self.cfg.node_id.clone(),
                expires_at_ms: now_ms + lock_ttl_ms,
                deleting_segments: deleting_segments.into_iter().collect(),
            };
            match store
                .put_conditional(
                    &lock_key,
                    encode_metadata(&deleting_lock),
                    PutCondition::IfMatch(lock_meta.etag),
                    now_ms,
                )
                .await?
            {
                CasWriteOutcome::Committed(_) => {}
                CasWriteOutcome::PreconditionFailed { .. } => {
                    return Err(SequencerError::CasConflict(
                        "gc_lock lost before delete phase".to_string(),
                    ));
                }
            }

            // Keep what a ref pinned between the mark and the lock update. Read the refs
            // from the mark too, because a listing can omit a ref that exists.
            let verify_refs = store.list_prefix(&self.keys.refs_prefix()).await?;
            ref_keys.extend(verify_refs.into_iter().map(|obj| obj.key));
            for ref_key in &ref_keys {
                let Some((branch_ref, _)) = read_metadata::<BranchRef, S>(store, ref_key).await?
                else {
                    continue;
                };
                if branch_ref.pins_segments(now_ms) {
                    self.collect_pinned_segments(store, &branch_ref, &mut live_segments)
                        .await?;
                }
            }
        }

        let mut deleted_segments = Vec::new();
        for key in candidates_full {
            if !live_segments.contains(&key) {
                // Another sweep takes an expired lock over, and branch creation trusts
                // the lock that sweep holds, so stop deleting once the lock is lost.
                self.ensure_gc_lock_held(store).await?;
                store.delete(&key).await?;
                deleted_segments.push(key);
            }
        }

        if self.ensure_gc_lock_held(store).await.is_ok() {
            let _ = store.delete(&lock_key).await;
        }
        self.metrics.add(Counter::GcSweeps, Labels::NONE, 1);
        self.metrics.add(
            Counter::GcDeletedSegments,
            Labels::NONE,
            deleted_segments.len() as u64,
        );

        Ok(GcReport {
            expired_branches,
            deleted_segments,
            live_segment_count: live_segments.len(),
        })
    }
}

/// How many times to fetch a metadata object whose checksum doesn't match before
/// reporting it as corrupt. The damage can happen in transfer, and then the next
/// fetch returns the stored bytes.
const METADATA_READ_ATTEMPTS: usize = 3;

/// Fetches the metadata document at `full_key` and checks its checksum. Returns
/// `None` when the object doesn't exist.
pub async fn read_metadata<T, S>(
    store: &S,
    full_key: &str,
) -> Result<Option<(T, ObjectMeta)>, SequencerError>
where
    T: DeserializeOwned,
    S: AsyncObjectStore + ?Sized,
{
    let mut last_err = String::new();
    for _ in 0..METADATA_READ_ATTEMPTS {
        let Some((bytes, meta)) = store.get_with_meta(full_key).await? else {
            return Ok(None);
        };
        match decode_metadata(&bytes) {
            Ok(doc) => return Ok(Some((doc, meta))),
            Err(e) => last_err = e,
        }
    }
    Err(SequencerError::CorruptMetadata(format!(
        "{full_key}: {last_err}"
    )))
}

/// Summary returned by [`NodeEngine::gc_sweep`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GcReport {
    pub expired_branches: Vec<String>,
    pub deleted_segments: Vec<String>,
    pub live_segment_count: usize,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::poll_immediate;
    use crate::store::MemObjectStore;
    use crate::store::SyncAsAsyncStore;

    #[test]
    fn caches_stay_bounded_across_many_commits() {
        let mem = MemObjectStore::default();
        let store = SyncAsAsyncStore(&mem);
        let mut node = NodeEngine::new(NodeConfig::default());
        let mut state = poll_immediate(node.resolve_branch(&store, "main", None, 0)).unwrap();
        let commits = MAX_CACHED_MANIFESTS * 2;
        for i in 0..commits {
            let mut batch = BatchBuffer::new(
                DEFAULT_PAGE_SIZE,
                1,
                state.head_manifest().map(str::to_string),
            );
            batch.write_page(1, &vec![i as u8; DEFAULT_PAGE_SIZE as usize]);
            batch.record_tx_committed();
            state = poll_immediate(node.commit_batch(
                &store,
                &state,
                &batch,
                PreDeployPin::Keep,
                i as i64,
            ))
            .unwrap();
        }
        assert_eq!(state.manifest.tip_txid, commits as u64);
        assert_eq!(node.manifest_cache.entries.len(), MAX_CACHED_MANIFESTS);
        assert_eq!(node.pagemap_cache.entries.len(), MAX_CACHED_MANIFESTS);

        let live = Manifest {
            segments: vec![SegmentMeta {
                level: 1,
                min_txid: 1,
                max_txid: 1,
                key: "live".to_string(),
                bytes: 0,
                index_offset: 0,
            }],
            ..Manifest::empty("main", DEFAULT_PAGE_SIZE)
        };
        node.index_cache.clear();
        for i in 0..MAX_CACHED_INDEXES {
            node.cache_index(format!("dead-{i}"), Vec::new(), &live);
        }
        node.cache_index("live".to_string(), Vec::new(), &live);
        assert_eq!(node.index_cache.keys().collect::<Vec<_>>(), ["live"]);
    }

    #[test]
    fn lru_map_drops_the_entry_used_longest_ago() {
        let mut map = LruMap::default();
        map.insert(0, "kept by reads");
        for i in 1..=MAX_CACHED_MANIFESTS * 2 {
            assert!(map.get(&0).is_some(), "entry 0 dropped at insert {i}");
            map.insert(i, "filler");
        }
        assert_eq!(map.entries.len(), MAX_CACHED_MANIFESTS);
        assert!(map.get(&1).is_none());
        assert!(map.get(&(MAX_CACHED_MANIFESTS * 2)).is_some());
    }
}
