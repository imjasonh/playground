//! Repository orchestration: push ingestion, fetch object selection, and the
//! push-time file-log index.
//!
//! The push pipeline (all before report-status is returned, so every derived
//! view is consistent the moment the client sees "ok"):
//!
//! 1. scan the raw pack while it arrives. A pack that fits in 5 MiB is one
//!    R2 put after the scan succeeds. A larger pack spills into a multipart
//!    upload so the isolate does not hold it;
//! 2. resolve deltas with ranged reads and write the `GSIX` index;
//! 3. verify ref-target connectivity (cheap: targets + tree roots exist);
//! 4. build the file-log segment for the new commits (first-parent tree
//!    diffs), giving the read APIs their "which commit last touched this
//!    path" chain without history walks;
//! 5. merge-apply the push's delta to the repo state document: refs, pack
//!    manifest, file-log manifest flip together, atomically.
//!
//! The fetch side selects objects ([`collect_fetch_set`] for reachability
//! walks, [`collect_shallow_set`] for depth-bounded ones — both honoring an
//! optional partial-clone [`ObjectFilter`]), plans per-object emission
//! ([`plan_pack`]: verbatim copy, `REF_DELTA` copy, or materialize), and
//! streams the pack in bounded chunks ([`PackEmitter`]).

use crate::filter::ObjectFilter;
use crate::inline::ObjectOverlay;
use crate::object::{ObjType, Oid, TreeEntry};
use crate::odb::{index_key, pack_key, Odb};
use crate::pack::index::{resolve_pack, ExternalBases, PackIndex};
use crate::pack::scan::ScannedPack;
use crate::pack::{EntryRecord, PackScanner};
use crate::refs::{Blob, InlinePack, PackMeta, PushDelta, RefDelta, RepoState, StateStore};
use crate::storage::{Store, Uploader};
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::rc::Rc;
use std::sync::Arc;

/// Handle for one repository: byte store + state store + name.
pub struct Repo<'a> {
    pub store: &'a dyn Store,
    pub states: &'a dyn StateStore,
    pub name: &'a str,
}

// ---------------------------------------------------------------------------
// File-log index
// ---------------------------------------------------------------------------

/// How a commit changed a path.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Change {
    Add,
    Modify,
    Delete,
}

/// One file-log record: commit C touched `path`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FileLogRecord {
    pub path: String,
    /// Hex commit oid.
    pub commit: String,
    /// Commit time (epoch seconds) for ordering/display.
    pub time: i64,
    pub change: Change,
    /// Blob oid after the change (empty for deletes).
    pub blob: String,
    /// The previous (commit, blob) that touched this path in the repository
    /// when the push landed, possibly on another branch. Read APIs don't use
    /// it: see [`last_change`].
    pub prev_commit: Option<String>,
    pub prev_blob: Option<String>,
}

/// A file-log segment: the records produced by one push (or one maintenance
/// merge). Stored at `<repo>/filelog/<segment-id>` in the binary `GSFL`
/// format below (a compact record stream — parsing it is ~10× faster than
/// JSON and it's less than half the size, which matters because read APIs
/// load segments per request).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct FileLogSegment {
    pub records: Vec<FileLogRecord>,
}

const GSFL_MAGIC: &[u8; 4] = b"GSFL";
const GSFL_VERSION: u32 = 1;

/// Serialized size of one GSFL record minus its variable-length path:
/// path_len(2) + commit(20) + time(8) + change(1) + blob(20) +
/// prev_commit(20) + prev_blob(20). Keep in sync with
/// [`FileLogSegment::to_bytes`]; used for shard-size accounting.
const GSFL_RECORD_FIXED_BYTES: usize = 2 + 20 + 8 + 1 + 20 + 20 + 20;

impl FileLogSegment {
    /// Serialize: header, then per record `path_len(u16) path commit(20)
    /// time(i64) change(u8) blob(20) prev_commit(20) prev_blob(20)` with
    /// zero-oids encoding "absent".
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(16 + self.records.len() * 128);
        out.extend_from_slice(GSFL_MAGIC);
        out.extend_from_slice(&GSFL_VERSION.to_be_bytes());
        out.extend_from_slice(&(self.records.len() as u32).to_be_bytes());
        let oid_or_zero = |s: &Option<String>| -> [u8; 20] {
            s.as_deref().and_then(Oid::from_hex).unwrap_or(Oid::ZERO).0
        };
        for r in &self.records {
            let path = r.path.as_bytes();
            out.extend_from_slice(&(path.len() as u16).to_be_bytes());
            out.extend_from_slice(path);
            out.extend_from_slice(&Oid::from_hex(&r.commit).unwrap_or(Oid::ZERO).0);
            out.extend_from_slice(&r.time.to_be_bytes());
            out.push(match r.change {
                Change::Add => 0,
                Change::Modify => 1,
                Change::Delete => 2,
            });
            out.extend_from_slice(&Oid::from_hex(&r.blob).unwrap_or(Oid::ZERO).0);
            out.extend_from_slice(&oid_or_zero(&r.prev_commit));
            out.extend_from_slice(&oid_or_zero(&r.prev_blob));
        }
        out
    }

    pub fn from_bytes(data: &[u8]) -> Result<FileLogSegment, String> {
        if data.len() < 12 || &data[..4] != GSFL_MAGIC {
            return Err("bad GSFL magic".into());
        }
        let version = u32::from_be_bytes(data[4..8].try_into().unwrap());
        if version != GSFL_VERSION {
            return Err(format!("unsupported GSFL version {version}"));
        }
        let count = u32::from_be_bytes(data[8..12].try_into().unwrap()) as usize;
        let mut records = Vec::with_capacity(count);
        let mut p = 12usize;
        let take = |p: &mut usize, n: usize| -> Result<&[u8], String> {
            let s = data.get(*p..*p + n).ok_or("GSFL truncated")?;
            *p += n;
            Ok(s)
        };
        for _ in 0..count {
            let path_len = u16::from_be_bytes(take(&mut p, 2)?.try_into().unwrap()) as usize;
            let path = String::from_utf8_lossy(take(&mut p, path_len)?).into_owned();
            let commit = Oid::from_bytes(take(&mut p, 20)?).unwrap();
            let time = i64::from_be_bytes(take(&mut p, 8)?.try_into().unwrap());
            let change = match take(&mut p, 1)?[0] {
                0 => Change::Add,
                1 => Change::Modify,
                2 => Change::Delete,
                other => return Err(format!("bad GSFL change {other}")),
            };
            let blob = Oid::from_bytes(take(&mut p, 20)?).unwrap();
            let prev_commit = Oid::from_bytes(take(&mut p, 20)?).unwrap();
            let prev_blob = Oid::from_bytes(take(&mut p, 20)?).unwrap();
            let opt = |o: Oid| (!o.is_zero()).then(|| o.to_hex());
            records.push(FileLogRecord {
                path,
                commit: commit.to_hex(),
                time,
                change,
                blob: if blob.is_zero() {
                    String::new()
                } else {
                    blob.to_hex()
                },
                prev_commit: opt(prev_commit),
                prev_blob: opt(prev_blob),
            });
        }
        if p != data.len() {
            return Err("GSFL trailing bytes".into());
        }
        Ok(FileLogSegment { records })
    }
}

pub fn filelog_key(repo: &str, seg_id: &str) -> String {
    format!("{repo}/filelog/{seg_id}")
}

/// Cross-request cache of immutable file-log objects (plain GSFL segments,
/// GSFI indexes, and individual shards). Push prev-pointer loads and read
/// APIs hit the same keys repeatedly on a hot isolate; segments never change
/// once written, so a hit is always safe. Eviction is LRU by byte size.
const FILELOG_CACHE_BUDGET: usize = 4 * 1024 * 1024;

thread_local! {
    static FILELOG_CACHE: RefCell<FilelogCache> = RefCell::new(FilelogCache::new());
}

struct FilelogCache {
    map: HashMap<String, Vec<u8>>,
    order: std::collections::VecDeque<String>,
    bytes: usize,
}

impl FilelogCache {
    fn new() -> Self {
        Self {
            map: HashMap::new(),
            order: std::collections::VecDeque::new(),
            bytes: 0,
        }
    }

    fn touch(&mut self, key: &str) {
        if let Some(i) = self.order.iter().position(|k| k == key) {
            if let Some(k) = self.order.remove(i) {
                self.order.push_back(k);
            }
        }
    }

    fn get(&mut self, key: &str) -> Option<Vec<u8>> {
        let hit = self.map.get(key).cloned()?;
        self.touch(key);
        Some(hit)
    }

    fn put(&mut self, key: String, data: &[u8]) {
        if self.map.contains_key(&key) {
            self.touch(&key);
            return;
        }
        while self.bytes + data.len() > FILELOG_CACHE_BUDGET && !self.order.is_empty() {
            if let Some(old) = self.order.pop_front() {
                if let Some(evicted) = self.map.remove(&old) {
                    self.bytes = self.bytes.saturating_sub(evicted.len());
                }
            }
        }
        if data.len() > FILELOG_CACHE_BUDGET {
            return;
        }
        self.bytes += data.len();
        self.map.insert(key.clone(), data.to_vec());
        self.order.push_back(key);
    }
}

fn cached_filelog_bytes(key: &str) -> Option<Vec<u8>> {
    FILELOG_CACHE.with(|c| c.borrow_mut().get(key))
}

/// Remember file-log bytes after an R2 get or a successful write.
pub fn remember_filelog_bytes(key: String, data: &[u8]) {
    FILELOG_CACHE.with(|c| c.borrow_mut().put(key, data));
}

/// Test helper: drop isolate file-log + tip caches.
pub fn clear_filelog_cache_for_test() {
    FILELOG_CACHE.with(|c| {
        let mut c = c.borrow_mut();
        c.map.clear();
        c.order.clear();
        c.bytes = 0;
    });
    clear_tip_cache_for_test();
}

async fn get_filelog_bytes(store: &dyn Store, key: &str) -> Result<Vec<u8>, String> {
    if let Some(hit) = cached_filelog_bytes(key) {
        return Ok(hit);
    }
    let bytes = store
        .get(key)
        .await
        .map_err(|e| e.to_string())?
        .ok_or_else(|| format!("missing filelog object {key}"))?;
    remember_filelog_bytes(key.to_string(), &bytes);
    Ok(bytes)
}

// ---------------------------------------------------------------------------
// Sharded file-log (path-range shards + GSFI index)
// ---------------------------------------------------------------------------

/// Target shard size. Small enough that a scoped query parses ~1 shard in a
/// fraction of a millisecond; large enough that shard count (and thus Class B
/// reads for whole-log loads) stays low.
pub const FILELOG_SHARD_TARGET_BYTES: usize = 256 * 1024;

const GSFI_MAGIC: &[u8; 4] = b"GSFI";
const GSFI_VERSION: u32 = 1;

/// One shard's entry in a `GSFI` index: records for paths in
/// `[min_path, max_path]` live in `<segment-id>.<k>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShardInfo {
    pub min_path: String,
    pub max_path: String,
    pub records: u32,
}

/// Serialize a shard index.
fn shard_index_to_bytes(shards: &[ShardInfo]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(GSFI_MAGIC);
    out.extend_from_slice(&GSFI_VERSION.to_be_bytes());
    out.extend_from_slice(&(shards.len() as u32).to_be_bytes());
    for s in shards {
        out.extend_from_slice(&(s.min_path.len() as u16).to_be_bytes());
        out.extend_from_slice(s.min_path.as_bytes());
        out.extend_from_slice(&(s.max_path.len() as u16).to_be_bytes());
        out.extend_from_slice(s.max_path.as_bytes());
        out.extend_from_slice(&s.records.to_be_bytes());
    }
    out
}

fn shard_index_from_bytes(data: &[u8]) -> Result<Vec<ShardInfo>, String> {
    if data.len() < 12 || &data[..4] != GSFI_MAGIC {
        return Err("bad GSFI magic".into());
    }
    let version = u32::from_be_bytes(data[4..8].try_into().unwrap());
    if version != GSFI_VERSION {
        return Err(format!("unsupported GSFI version {version}"));
    }
    let count = u32::from_be_bytes(data[8..12].try_into().unwrap()) as usize;
    let mut p = 12usize;
    let take = |p: &mut usize, n: usize| -> Result<&[u8], String> {
        let s = data.get(*p..*p + n).ok_or("GSFI truncated")?;
        *p += n;
        Ok(s)
    };
    let mut shards = Vec::with_capacity(count);
    for _ in 0..count {
        let min_len = u16::from_be_bytes(take(&mut p, 2)?.try_into().unwrap()) as usize;
        let min_path = String::from_utf8_lossy(take(&mut p, min_len)?).into_owned();
        let max_len = u16::from_be_bytes(take(&mut p, 2)?.try_into().unwrap()) as usize;
        let max_path = String::from_utf8_lossy(take(&mut p, max_len)?).into_owned();
        let records = u32::from_be_bytes(take(&mut p, 4)?.try_into().unwrap());
        shards.push(ShardInfo {
            min_path,
            max_path,
            records,
        });
    }
    Ok(shards)
}

fn shard_key(repo: &str, seg_id: &str, k: usize) -> String {
    format!("{repo}/filelog/{seg_id}.{k}")
}

/// Write `records` as a sharded file-log segment: records are stably sorted
/// by path (preserving per-path chronological order), split at path
/// boundaries into ~[`FILELOG_SHARD_TARGET_BYTES`] shards, and described by a
/// `GSFI` index at the segment's own key. A path's records are never split
/// across shards, so any single-path query touches exactly one shard.
///
/// Returns the number of shards written (0 if `records` was empty).
pub async fn write_sharded_filelog(
    store: &dyn Store,
    repo: &str,
    seg_id: &str,
    mut records: Vec<FileLogRecord>,
) -> Result<usize, String> {
    if records.is_empty() {
        return Ok(0);
    }
    records.sort_by(|a, b| a.path.cmp(&b.path)); // stable: keeps time order per path

    let mut shards: Vec<ShardInfo> = Vec::new();
    let mut current: Vec<FileLogRecord> = Vec::new();
    let mut current_bytes = 0usize;

    async fn flush(
        store: &dyn Store,
        repo: &str,
        seg_id: &str,
        shards: &mut Vec<ShardInfo>,
        current: &mut Vec<FileLogRecord>,
    ) -> Result<(), String> {
        if current.is_empty() {
            return Ok(());
        }
        let info = ShardInfo {
            min_path: current.first().unwrap().path.clone(),
            max_path: current.last().unwrap().path.clone(),
            records: current.len() as u32,
        };
        let seg = FileLogSegment {
            records: std::mem::take(current),
        };
        let key = shard_key(repo, seg_id, shards.len());
        let bytes = seg.to_bytes();
        remember_filelog_bytes(key.clone(), &bytes);
        store.put(&key, bytes).await.map_err(|e| e.to_string())?;
        shards.push(info);
        Ok(())
    }

    let mut records = records.into_iter().peekable();
    while let Some(r) = records.next() {
        current_bytes += GSFL_RECORD_FIXED_BYTES + r.path.len();
        let path_changes = records
            .peek()
            .map(|next| next.path != r.path)
            .unwrap_or(true);
        current.push(r);
        if current_bytes >= FILELOG_SHARD_TARGET_BYTES && path_changes {
            flush(store, repo, seg_id, &mut shards, &mut current).await?;
            current_bytes = 0;
        }
    }
    flush(store, repo, seg_id, &mut shards, &mut current).await?;

    let index_key = filelog_key(repo, seg_id);
    let index_bytes = shard_index_to_bytes(&shards);
    remember_filelog_bytes(index_key.clone(), &index_bytes);
    store
        .put(&index_key, index_bytes)
        .await
        .map_err(|e| e.to_string())?;
    Ok(shards.len())
}

/// Delete a file-log segment, whether plain or sharded.
pub async fn delete_filelog(store: &dyn Store, repo: &str, seg_id: &str) -> Result<(), String> {
    let key = filelog_key(repo, seg_id);
    if let Some(bytes) = store.get(&key).await.map_err(|e| e.to_string())? {
        if bytes.len() >= 4 && &bytes[..4] == GSFI_MAGIC {
            if let Ok(shards) = shard_index_from_bytes(&bytes) {
                for k in 0..shards.len() {
                    let _ = store.delete(&shard_key(repo, seg_id, k)).await;
                }
            }
        }
    }
    store.delete(&key).await.map_err(|e| e.to_string())
}

/// What part of the file-log a request needs. Scoped loads read only the
/// shards whose path range intersects the scope — the difference between
/// parsing a whole repo's history and parsing ~one shard.
pub enum FilelogScope<'a> {
    /// Everything (push prev-pointer indexing over arbitrary paths).
    All,
    /// One exact path (blame).
    Path(&'a str),
    /// All paths under a prefix (directory listings; `""` = whole tree).
    Prefix(&'a str),
    /// A specific set of paths (push prev-pointers when changes are known).
    Paths(&'a std::collections::HashSet<String>),
}

impl FilelogScope<'_> {
    /// Does a shard covering `[min, max]` possibly contain scoped records?
    fn intersects(&self, min: &str, max: &str) -> bool {
        match self {
            FilelogScope::All => true,
            FilelogScope::Path(p) => *p >= min && *p <= max,
            FilelogScope::Prefix(pre) => {
                // Paths with this prefix form the range [pre, successor(pre)).
                // A shard whose min is above the prefix without *carrying* it
                // is entirely past that range (first differing byte is
                // larger); a shard whose max is below `pre` is entirely
                // before it. Everything else may contain prefixed paths.
                max >= *pre && (min.starts_with(*pre) || *pre >= min)
            }
            FilelogScope::Paths(set) => set.iter().any(|p| p.as_str() >= min && p.as_str() <= max),
        }
    }
}

/// Workers allow only a handful of simultaneous outbound connections.
/// Same cap as the pack-index loads in `odb`.
const FILELOG_LOAD_BATCH: usize = 6;

/// Load the file-log segments a request needs, newest first. Plain (per-push)
/// segments are always loaded whole. They are small and recent. Sharded
/// (maintenance-merged) segments contribute only the shards intersecting
/// `scope`. Segment objects are fetched in batches of
/// [`FILELOG_LOAD_BATCH`]. The shards of one segment are fetched together.
/// A full load pays about one round trip per batch, not one per segment.
pub async fn load_filelog_scoped(
    store: &dyn Store,
    repo: &str,
    state: &RepoState,
    scope: &FilelogScope<'_>,
) -> Result<Vec<FileLogSegment>, String> {
    let _t = crate::timing::Phase::start("filelog: load+parse");
    let (segs, _) = load_filelog_ids(store, repo, &state.filelog, scope).await?;
    Ok(segs)
}

/// Load only the file-log objects listed in `ids` (oldest→newest as in
/// [`RepoState::filelog`]), newest segment first in the returned vec.
/// The bool is true when every segment contributed all of its records
/// (safe to build a complete tip map).
async fn load_filelog_ids(
    store: &dyn Store,
    repo: &str,
    ids: &[String],
    scope: &FilelogScope<'_>,
) -> Result<(Vec<FileLogSegment>, bool), String> {
    let mut segs = Vec::new();
    let mut complete = true;
    let newest_first: Vec<&str> = ids.iter().rev().map(|id| id.as_str()).collect();
    for chunk in newest_first.chunks(FILELOG_LOAD_BATCH) {
        let headers = futures::future::try_join_all(chunk.iter().map(|id| {
            let key = filelog_key(repo, id);
            async move { get_filelog_bytes(store, &key).await }
        }))
        .await?;
        for (id, bytes) in chunk.iter().zip(headers) {
            if bytes.len() >= 4 && &bytes[..4] == GSFI_MAGIC {
                let shards = shard_index_from_bytes(&bytes)?;
                let selected: Vec<(usize, bool)> = shards
                    .iter()
                    .enumerate()
                    .map(|(k, info)| (k, scope.intersects(&info.min_path, &info.max_path)))
                    .collect();
                if !matches!(scope, FilelogScope::All) && selected.iter().any(|(_, hit)| !*hit) {
                    complete = false;
                }
                let fetches = selected.into_iter().filter(|(_, hit)| *hit).map(|(k, _)| {
                    let key = shard_key(repo, id, k);
                    async move { get_filelog_bytes(store, &key).await }
                });
                for shard_bytes in futures::future::try_join_all(fetches).await? {
                    segs.push(FileLogSegment::from_bytes(&shard_bytes)?);
                }
            } else {
                segs.push(FileLogSegment::from_bytes(&bytes)?);
            }
        }
    }
    Ok((segs, complete))
}

// ---------------------------------------------------------------------------
// Isolate tip cache (push prev-pointers)
// ---------------------------------------------------------------------------

/// Newest commit/blob for one path — enough to fill file-log prev-pointers
/// without reloading every segment on a hot isolate.
#[derive(Clone, Debug)]
struct PathTip {
    commit: String,
    blob: String,
}

/// Per-repo tip map keyed by the exact `state.filelog` vector it was built
/// from. Between auto-repacks, each push only appends a segment id, so the
/// next request extends the map with the suffix instead of re-reading the
/// whole backlog (the O(S) Class B tax that dominated under pack backlog).
#[derive(Clone, Debug)]
struct RepoTips {
    filelog_ids: Vec<String>,
    tips: HashMap<String, PathTip>,
}

thread_local! {
    static TIP_CACHE: RefCell<HashMap<String, RepoTips>> = RefCell::new(HashMap::new());
}

fn clear_tip_cache_for_test() {
    TIP_CACHE.with(|c| c.borrow_mut().clear());
}

/// Snapshot of one repo's tip map. A new isolate reads this instead of every
/// file-log segment. The id list is the fingerprint: a mismatch falls back
/// to a suffix load or a full load.
const TIPS_MAGIC: &[u8; 4] = b"GSTT";
/// Skip the snapshot when the encoded map is larger than this. The push
/// still keeps the in-memory map.
const TIPS_SNAPSHOT_MAX_BYTES: usize = 1024 * 1024;

fn tips_key(repo: &str) -> String {
    format!("{repo}/filelog-tips")
}

fn encode_tips(tips: &RepoTips) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    out.extend_from_slice(TIPS_MAGIC);
    let Ok(n_ids) = u32::try_from(tips.filelog_ids.len()) else {
        return None;
    };
    push_u32(&mut out, n_ids);
    for id in &tips.filelog_ids {
        if !push_str(&mut out, id) {
            return None;
        }
    }
    let mut paths: Vec<&String> = tips.tips.keys().collect();
    paths.sort();
    let Ok(n_paths) = u32::try_from(paths.len()) else {
        return None;
    };
    push_u32(&mut out, n_paths);
    for path in paths {
        let tip = &tips.tips[path];
        if !push_str(&mut out, path)
            || !push_str(&mut out, &tip.commit)
            || !push_str(&mut out, &tip.blob)
        {
            return None;
        }
    }
    Some(out)
}

fn push_u32(out: &mut Vec<u8>, n: u32) {
    out.extend_from_slice(&n.to_le_bytes());
}

fn push_str(out: &mut Vec<u8>, s: &str) -> bool {
    let Ok(len) = u16::try_from(s.len()) else {
        return false;
    };
    out.extend_from_slice(&len.to_le_bytes());
    out.extend_from_slice(s.as_bytes());
    true
}

fn decode_tips(bytes: &[u8]) -> Option<RepoTips> {
    if bytes.len() < 8 || &bytes[..4] != TIPS_MAGIC {
        return None;
    }
    let mut p = 4;
    let n_ids = read_u32(bytes, &mut p)?;
    let mut filelog_ids = Vec::with_capacity(n_ids as usize);
    for _ in 0..n_ids {
        filelog_ids.push(read_str(bytes, &mut p)?.to_string());
    }
    let n_paths = read_u32(bytes, &mut p)?;
    let mut tips = HashMap::with_capacity(n_paths as usize);
    for _ in 0..n_paths {
        let path = read_str(bytes, &mut p)?.to_string();
        let commit = read_str(bytes, &mut p)?.to_string();
        let blob = read_str(bytes, &mut p)?.to_string();
        tips.insert(path, PathTip { commit, blob });
    }
    if p != bytes.len() {
        return None;
    }
    Some(RepoTips { filelog_ids, tips })
}

fn read_u32(bytes: &[u8], p: &mut usize) -> Option<u32> {
    let n = u32::from_le_bytes(bytes.get(*p..*p + 4)?.try_into().ok()?);
    *p += 4;
    Some(n)
}

fn read_str<'a>(bytes: &'a [u8], p: &mut usize) -> Option<&'a str> {
    let len = u16::from_le_bytes(bytes.get(*p..*p + 2)?.try_into().ok()?) as usize;
    *p += 2;
    let s = std::str::from_utf8(bytes.get(*p..*p + len)?).ok()?;
    *p += len;
    Some(s)
}

async fn load_tip_snapshot(store: &dyn Store, repo: &str) -> Option<RepoTips> {
    let bytes = store.get(&tips_key(repo)).await.ok().flatten()?;
    decode_tips(&bytes)
}

async fn store_tip_snapshot(store: &dyn Store, repo: &str, tips: &RepoTips) {
    let Some(bytes) = encode_tips(tips) else {
        return;
    };
    if bytes.len() > TIPS_SNAPSHOT_MAX_BYTES {
        return;
    }
    let _ = store.put(&tips_key(repo), bytes).await;
}

fn cache_tips(repo: &str, tips: RepoTips) {
    TIP_CACHE.with(|c| {
        c.borrow_mut().insert(repo.to_string(), tips);
    });
}

fn cached_tips(repo: &str) -> Option<RepoTips> {
    TIP_CACHE.with(|c| c.borrow().get(repo).cloned())
}

fn merge_segment_into_tips(tips: &mut HashMap<String, PathTip>, seg: &FileLogSegment) {
    for r in &seg.records {
        tips.insert(
            r.path.clone(),
            PathTip {
                commit: r.commit.clone(),
                blob: r.blob.clone(),
            },
        );
    }
}

/// Tips for `state.filelog`.
///
/// * Exact fingerprint match in memory: no Class B.
/// * Same match in the R2 snapshot: one Class B, then the map stays in memory.
/// * `state.filelog` extends that fingerprint: load only the new suffix.
/// * Otherwise cold-load via `scope`. A complete load (every segment
///   contributed all of its records) is written back to memory and to the
///   snapshot.
async fn tips_for_state(
    store: &dyn Store,
    repo: &str,
    state: &RepoState,
    scope: &FilelogScope<'_>,
) -> Result<HashMap<String, PathTip>, String> {
    if let Some(cache) = cached_tips(repo) {
        if let Some(tips) = extend_cached_tips(store, repo, state, cache).await? {
            return Ok(tips);
        }
    } else if let Some(saved) = load_tip_snapshot(store, repo).await {
        if let Some(tips) = extend_cached_tips(store, repo, state, saved).await? {
            return Ok(tips);
        }
    }

    let (segs, complete) = load_filelog_ids(store, repo, &state.filelog, scope).await?;
    let mut tips: HashMap<String, PathTip> = HashMap::new();
    for seg in segs.iter().rev() {
        merge_segment_into_tips(&mut tips, seg);
    }
    if complete {
        let saved = RepoTips {
            filelog_ids: state.filelog.clone(),
            tips: tips.clone(),
        };
        cache_tips(repo, saved.clone());
        if !state.filelog.is_empty() {
            store_tip_snapshot(store, repo, &saved).await;
        }
    }
    Ok(tips)
}

/// Use `cache` when it matches `state.filelog`, or load the suffix when
/// `state.filelog` still starts with it. `None` means the caller should
/// cold-load.
async fn extend_cached_tips(
    store: &dyn Store,
    repo: &str,
    state: &RepoState,
    cache: RepoTips,
) -> Result<Option<HashMap<String, PathTip>>, String> {
    if cache.filelog_ids == state.filelog {
        let tips = cache.tips.clone();
        cache_tips(repo, cache);
        return Ok(Some(tips));
    }
    if state.filelog.starts_with(cache.filelog_ids.as_slice()) {
        let new_ids = &state.filelog[cache.filelog_ids.len()..];
        // Suffix loads always use All: plain segments are small, and we
        // need a complete tip map to keep serving later pushes.
        let (segs, complete) = load_filelog_ids(store, repo, new_ids, &FilelogScope::All).await?;
        let mut tips = cache.tips;
        for seg in segs.iter().rev() {
            merge_segment_into_tips(&mut tips, seg);
        }
        if complete {
            let saved = RepoTips {
                filelog_ids: state.filelog.clone(),
                tips: tips.clone(),
            };
            cache_tips(repo, saved.clone());
            store_tip_snapshot(store, repo, &saved).await;
        }
        return Ok(Some(tips));
    }
    Ok(None)
}

/// After a push writes `new_id`, fold its records into the tip cache so the
/// next push on this isolate pays zero Class B for prev-pointers when the
/// DO state matches `prior_filelog + [new_id]`. A racing push that started
/// from an older snapshot leaves the cache in place.
///
/// `persist` also writes the R2 snapshot. Inline pushes skip it: a cold
/// isolate extends the older snapshot by the inline suffix instead.
async fn remember_tips_after_push(
    store: &dyn Store,
    repo: &str,
    prior_filelog: &[String],
    new_id: &str,
    segment: &FileLogSegment,
    persist: bool,
) {
    let updated = TIP_CACHE.with(|c| {
        let mut map = c.borrow_mut();
        let tips = match map.get(repo) {
            Some(cache) if cache.filelog_ids.as_slice() == prior_filelog => cache.tips.clone(),
            // Another push on this isolate already advanced the cache.
            // Leave that fingerprint. The next read suffix-extends when the
            // committed list still starts with it.
            Some(_) => return None,
            None if prior_filelog.is_empty() => HashMap::new(),
            None => return None,
        };
        let mut tips = tips;
        merge_segment_into_tips(&mut tips, segment);
        let mut filelog_ids = prior_filelog.to_vec();
        filelog_ids.push(new_id.to_string());
        let saved = RepoTips { filelog_ids, tips };
        map.insert(repo.to_string(), saved.clone());
        Some(saved)
    });
    if let (Some(saved), true) = (updated, persist) {
        store_tip_snapshot(store, repo, &saved).await;
    }
}

/// Load all of a repo's file-log segments, newest first.
pub async fn load_filelog(
    store: &dyn Store,
    repo: &str,
    state: &RepoState,
) -> Result<Vec<FileLogSegment>, String> {
    load_filelog_scoped(store, repo, state, &FilelogScope::All).await
}

/// All records for one path, newest first (blame's version chain source).
/// Single pass over the segments, however many versions the chain has.
pub fn records_for_path<'a>(segments: &'a [FileLogSegment], path: &str) -> Vec<&'a FileLogRecord> {
    let mut out = Vec::new();
    for seg in segments {
        for r in seg.records.iter().rev() {
            if r.path == path {
                out.push(r);
            }
        }
    }
    out
}

/// A per-request lookup index over the file-log, built in one pass so N
/// lookups cost N·log(paths) instead of N full scans.
pub struct FileLogView<'a> {
    /// path → its records, newest first. Ordered so prefix queries are range
    /// scans.
    by_path: BTreeMap<&'a str, Vec<&'a FileLogRecord>>,
}

impl<'a> FileLogView<'a> {
    /// `segments` newest-first (as [`load_filelog`] returns them).
    pub fn new(segments: &'a [FileLogSegment]) -> Self {
        let mut by_path: BTreeMap<&str, Vec<&FileLogRecord>> = BTreeMap::new();
        for seg in segments {
            for r in seg.records.iter().rev() {
                by_path.entry(r.path.as_str()).or_default().push(r);
            }
        }
        FileLogView { by_path }
    }

    /// Every record for `path`, on any branch, newest first.
    pub fn records(&self, path: &str) -> &[&'a FileLogRecord] {
        self.by_path.get(path).map_or(&[], Vec::as_slice)
    }

    /// The commits with a record under `prefix`, with their commit times.
    pub fn commits_under(&self, prefix: &str) -> HashMap<&'a str, i64> {
        self.by_path
            .range(prefix..)
            .take_while(|(k, _)| k.starts_with(prefix))
            .flat_map(|(_, rs)| rs.iter().map(|r| (r.commit.as_str(), r.time)))
            .collect()
    }
}

/// Most first-parent hops a read API walks before it gives up.
const MAX_FIRST_PARENT_HOPS: usize = 4096;

/// The newest first-parent ancestor of `from`, itself included, for which
/// `hit` holds.
pub async fn first_parent_hit(
    odb: &Odb<'_>,
    from: Oid,
    hit: impl Fn(&str) -> bool,
) -> Result<Option<Oid>, String> {
    let mut cur = from;
    for _ in 0..MAX_FIRST_PARENT_HOPS {
        if hit(&cur.to_hex()) {
            return Ok(Some(cur));
        }
        match odb.read_commit(cur).await?.parents.first() {
            Some(&p) => cur = p,
            None => return Ok(None),
        }
    }
    Ok(None)
}

/// The record of the newest first-parent ancestor of `from`, itself
/// included, that changed a path, given every record for the path and the
/// blob `from` holds there.
///
/// That ancestor's record holds the same blob. When only one record does,
/// it is the answer with no history walk; records on other branches can
/// share the path but rarely the blob.
pub async fn last_change<'a>(
    odb: &Odb<'_>,
    records: &[&'a FileLogRecord],
    from: Oid,
    blob: Oid,
) -> Result<Option<&'a FileLogRecord>, String> {
    let blob = blob.to_hex();
    let mut same = records.iter().filter(|r| r.blob == blob);
    if let (Some(r), None) = (same.next(), same.next()) {
        return Ok(Some(r));
    }
    let hit = first_parent_hit(odb, from, |c| records.iter().any(|r| r.commit == c)).await?;
    Ok(hit.and_then(|c| {
        let c = c.to_hex();
        records.iter().find(|r| r.commit == c).copied()
    }))
}

// ---------------------------------------------------------------------------
// Push ingestion
// ---------------------------------------------------------------------------

/// Packs at most this size are one `PutObject`. Anything larger spills into
/// a multipart upload. 5 MiB is R2's minimum part size, so the first spill
/// is also the first full part.
const SINGLE_PUT_MAX: usize = 5 * 1024 * 1024;

/// A scanned push pack.
pub struct IngestedPack {
    pub id: String,
    pub scanned: ScannedPack,
    /// The whole pack when it stayed under [`SINGLE_PUT_MAX`]. It is not
    /// stored yet: [`Repo::apply_push`] decides between R2 and the state
    /// document. `None` means a multipart upload already published it.
    pub bytes: Option<Vec<u8>>,
}

/// Streaming pack ingest: scans raw pack bytes as they arrive and streams
/// large packs to R2.
pub struct PackIngest<'a> {
    store: &'a dyn Store,
    key: String,
    pack_id: String,
    /// Bytes held until the pack either finishes or crosses [`SINGLE_PUT_MAX`].
    pending: Vec<u8>,
    uploader: Option<Box<dyn Uploader>>,
    scanner: PackScanner,
}

impl<'a> PackIngest<'a> {
    /// `nonce` must be unique per push. The caller provides randomness since
    /// this crate stays runtime-agnostic.
    pub fn start(repo: &Repo<'a>, nonce: &str) -> Result<PackIngest<'a>, String> {
        let pack_id = format!("p-{nonce}");
        Ok(PackIngest {
            store: repo.store,
            key: pack_key(repo.name, &pack_id),
            pack_id,
            pending: Vec::new(),
            uploader: None,
            scanner: PackScanner::new(),
        })
    }

    pub async fn feed(&mut self, chunk: &[u8]) -> Result<(), String> {
        self.scanner.feed(chunk)?;
        if let Some(uploader) = self.uploader.as_mut() {
            return uploader.write(chunk).await.map_err(|e| e.to_string());
        }
        self.pending.extend_from_slice(chunk);
        if self.pending.len() <= SINGLE_PUT_MAX {
            return Ok(());
        }
        self.spill().await
    }

    async fn spill(&mut self) -> Result<(), String> {
        let mut uploader = self
            .store
            .start_upload(&self.key)
            .await
            .map_err(|e| e.to_string())?;
        let pending = std::mem::take(&mut self.pending);
        uploader.write(&pending).await.map_err(|e| e.to_string())?;
        self.uploader = Some(uploader);
        Ok(())
    }

    /// Finish the scan. A spilled pack is published; a pack that fails the
    /// scan is never published, and its multipart upload is aborted.
    pub async fn finish(mut self) -> Result<IngestedPack, String> {
        let scanned = match self.scanner.finish() {
            Ok(scanned) => scanned,
            Err(e) => {
                if let Some(uploader) = self.uploader.take() {
                    let _ = uploader.abort().await;
                }
                return Err(e);
            }
        };
        let bytes = match self.uploader.take() {
            Some(uploader) => {
                uploader.complete().await.map_err(|e| e.to_string())?;
                None
            }
            None => Some(std::mem::take(&mut self.pending)),
        };
        Ok(IngestedPack {
            id: self.pack_id,
            scanned,
            bytes,
        })
    }

    /// Drop a rejected push. A pack that never spilled has nothing in R2.
    pub async fn abort(mut self) -> Result<(), String> {
        if let Some(uploader) = self.uploader.take() {
            uploader.abort().await.map_err(|e| e.to_string())?;
        }
        Ok(())
    }
}

/// An [`ExternalBases`] over an existing odb snapshot, for thin-pack pushes.
pub struct OdbBases<'a>(pub &'a Odb<'a>);

#[async_trait::async_trait(?Send)]
impl ExternalBases for OdbBases<'_> {
    async fn get_object(&self, oid: Oid) -> Result<Option<(ObjType, Rc<Vec<u8>>)>, String> {
        self.0.read(oid).await
    }
}

/// One ref update command from a push.
#[derive(Debug, Clone)]
pub struct RefUpdate {
    pub name: String,
    pub old: Oid,
    pub new: Oid,
}

/// Per-ref result for report-status.
#[derive(Debug, Clone)]
pub struct RefResult {
    pub name: String,
    /// `None` = ok; `Some(reason)` = rejected.
    pub error: Option<String>,
}

/// Outcome of a completed push.
pub struct PushOutcome {
    pub results: Vec<RefResult>,
    /// True if the state document was updated.
    pub applied: bool,
}

/// A push after resolution and validation, before the state store call.
enum StagedPush {
    /// No command is valid; the errors are per command.
    Rejected(Vec<Option<String>>),
    /// The delta to apply. `updates` maps each of its ref updates back to a
    /// command index; `errors` holds the commands already rejected.
    Ready {
        delta: PushDelta,
        updates: Vec<usize>,
        errors: Vec<Option<String>>,
    },
}

/// Zip commands with their per-command errors into report-status results.
fn to_results(commands: &[RefUpdate], errors: Vec<Option<String>>) -> Vec<RefResult> {
    commands
        .iter()
        .zip(errors)
        .map(|(c, error)| RefResult {
            name: c.name.clone(),
            error,
        })
        .collect()
}

impl<'a> Repo<'a> {
    pub async fn load_state(&self) -> Result<crate::refs::LoadResult, String> {
        self.states.load(self.name).await.map_err(|e| e.to_string())
    }

    /// Open an odb over the given state's packs.
    pub async fn odb(&self, state: &RepoState) -> Result<Odb<'a>, String> {
        Odb::open(self.store, self.name, &state.pack_ids()).await
    }

    /// Complete a push: the pack (if any) has been streamed via
    /// [`PackIngest`]; resolve it, index it, build the file-log segment,
    /// verify, and send the resulting [`PushDelta`] to the state store,
    /// which merges it against the *current* state (per-ref CAS +
    /// commuting appends — see [`crate::refs`]). `state` is the snapshot
    /// loaded at request start; it drives the odb view and file-log build,
    /// but ref freshness is decided at apply time, so concurrent pushes to
    /// disjoint refs all land.
    ///
    /// A push that lands nothing deletes the pack, index, and file-log
    /// segment it staged. Pack ids are unique per push, so no state can
    /// reference them. When the state store call itself fails, the push may
    /// have landed with its response lost, so the staged objects stay.
    ///
    /// A small push may carry its objects inline in the delta (see
    /// [`crate::inline`]). If the state store refuses them for lack of
    /// budget, they go to R2 and the delta is applied again without them.
    pub async fn apply_push(
        &self,
        commands: Vec<RefUpdate>,
        ingested: Option<IngestedPack>,
        state: RepoState,
        now_ms: i64,
    ) -> Result<PushOutcome, String> {
        let pack_id = ingested.as_ref().map(|p| p.id.clone());
        let (mut delta, updates, mut errors) =
            match self.stage_push(&commands, ingested, &state, now_ms).await {
                Ok(StagedPush::Ready {
                    delta,
                    updates,
                    errors,
                }) => (delta, updates, errors),
                Ok(StagedPush::Rejected(errors)) => {
                    self.discard_staged(pack_id.as_deref(), false).await;
                    return Ok(PushOutcome {
                        results: to_results(&commands, errors),
                        applied: false,
                    });
                }
                Err(e) => {
                    self.discard_staged(pack_id.as_deref(), true).await;
                    return Err(e);
                }
            };

        // Merge-apply against the current state: per-ref CAS decides
        // freshness; the pack/filelog appends commute with racing pushes.
        let mut applied = self
            .states
            .apply_push(self.name, &delta)
            .await
            .map_err(|e| e.to_string())?;
        if applied.inline_refused {
            if let (Some(inline), Some(id)) = (delta.inline.take(), pack_id.as_deref()) {
                if let Err(e) = self.put_inline(id, &inline).await {
                    self.discard_staged(Some(id), true).await;
                    return Err(e);
                }
            }
            applied = self
                .states
                .apply_push(self.name, &delta)
                .await
                .map_err(|e| e.to_string())?;
        }
        if !applied.applied && delta.inline.is_none() {
            self.discard_staged(pack_id.as_deref(), delta.filelog.is_some())
                .await;
        }
        for (i, result) in updates.iter().zip(applied.results) {
            errors[*i] = result;
        }
        Ok(PushOutcome {
            results: to_results(&commands, errors),
            applied: applied.applied,
        })
    }

    /// Write a push's objects to R2, pack first.
    async fn put_inline(&self, id: &str, inline: &InlinePack) -> Result<(), String> {
        let mut objects = vec![
            (pack_key(self.name, id), &inline.pack),
            (index_key(self.name, id), &inline.index),
        ];
        if let Some(filelog) = &inline.filelog {
            objects.push((filelog_key(self.name, id), filelog));
        }
        for (key, blob) in objects {
            self.store
                .put(&key, blob.0.to_vec())
                .await
                .map_err(|e| e.to_string())?;
        }
        Ok(())
    }

    /// Delete what a push staged under `pack_id`. Best effort: a failed
    /// delete leaves an unreferenced object, which nothing reads.
    async fn discard_staged(&self, pack_id: Option<&str>, filelog: bool) {
        let Some(id) = pack_id else {
            return;
        };
        let _ = self.store.delete(&pack_key(self.name, id)).await;
        let _ = self.store.delete(&index_key(self.name, id)).await;
        crate::odb::forget_index(self.name, id);
        if filelog {
            let _ = delete_filelog(self.store, self.name, id).await;
        }
    }

    /// Resolve, index, and validate a push, then store its pack, index, and
    /// file-log segment, in R2 or inline in the returned delta. Returns the
    /// per-command errors instead when no command is valid; nothing is
    /// stored then, except a pack that already spilled to R2.
    async fn stage_push(
        &self,
        commands: &[RefUpdate],
        ingested: Option<IngestedPack>,
        state: &RepoState,
        now_ms: i64,
    ) -> Result<StagedPush, String> {
        // Resolve + index the new pack (if the push carried one). Append the
        // in-memory index onto `odb` — do not reopen every prior pack index
        // from R2 (that was ~P Class B reads for no new information). The
        // odb reads an unstored pack from `staging`.
        let staging = ObjectOverlay::new(self.store);
        let mut odb = Odb::open(&staging, self.name, &state.pack_ids()).await?;
        let mut pack_bytes: Option<Arc<[u8]>> = None;
        let mut index_bytes: Option<Vec<u8>> = None;
        let new_pack: Option<PackMeta> = match &ingested {
            Some(IngestedPack { id, scanned, bytes }) => {
                let _t = crate::timing::Phase::start("push: resolve+index");
                let key = pack_key(self.name, id);
                let records =
                    resolve_pack(self.store, &key, scanned, &OdbBases(&odb), bytes.as_deref())
                        .await?;
                let index = PackIndex::new(records);
                index_bytes = Some(index.to_bytes());
                if let Some(bytes) = bytes {
                    let bytes: Arc<[u8]> = bytes.as_slice().into();
                    staging.insert(key, bytes.clone());
                    pack_bytes = Some(bytes);
                }
                let meta = PackMeta {
                    id: id.clone(),
                    bytes: scanned.total_len,
                    objects: scanned.entries.len() as u64,
                };
                odb.push_pack(self.name, id.clone(), index);
                Some(meta)
            }
            None => None,
        };

        // Validate each command Worker-side, where the odb is: connectivity
        // (cheap tier — the target must exist, and if it is a commit its
        // root tree must too; full connectivity is enforced by construction
        // for honest clients, whose pack was verified self-contained or thin
        // against our own bases). Ref *freshness* is deliberately not
        // checked here: the snapshot may be stale, and the authoritative
        // per-ref old-value check happens at apply time in the state store.
        // `errors[i]` = Some(reason) for commands rejected here.
        let mut errors: Vec<Option<String>> = vec![None; commands.len()];
        let mut updates = Vec::new();
        for (i, cmd) in commands.iter().enumerate() {
            if !cmd.new.is_zero() {
                let missing = match odb.read(cmd.new).await? {
                    None => true,
                    Some((ObjType::Commit, data)) => {
                        let commit = crate::object::parse_commit(&data)?;
                        odb.read(commit.tree).await?.is_none()
                    }
                    Some(_) => false,
                };
                if missing {
                    errors[i] = Some("missing necessary objects".to_string());
                    continue;
                }
            }
            updates.push((
                i,
                RefDelta {
                    name: cmd.name.clone(),
                    old: cmd.old.to_hex(),
                    new: cmd.new.to_hex(),
                },
            ));
        }

        if updates.is_empty() {
            return Ok(StagedPush::Rejected(errors));
        }

        // Build the file-log segment for the new commits. Typical pushes
        // write one small plain segment; a huge push (e.g. an initial
        // import) is sharded immediately so the read APIs are fast right
        // away rather than only after the next maintenance merge.
        let mut filelog_id = None;
        let mut inline = None;
        let mut inline_budget = 0;
        if let Some(meta) = &new_pack {
            let segment = {
                let _t = crate::timing::Phase::start("push: filelog build");
                self.build_filelog_segment(&odb, &meta.id, state).await?
            };
            let mut filelog_bytes = None;
            let mut sharded = false;
            if !segment.records.is_empty() {
                let bytes = segment.to_bytes();
                if bytes.len() > 2 * FILELOG_SHARD_TARGET_BYTES {
                    write_sharded_filelog(self.store, self.name, &meta.id, segment.records.clone())
                        .await?;
                    sharded = true;
                } else {
                    remember_filelog_bytes(filelog_key(self.name, &meta.id), &bytes);
                    filelog_bytes = Some(bytes);
                }
                filelog_id = Some(meta.id.clone());
            }

            let index = index_bytes.take().unwrap_or_default();
            let total = pack_bytes.as_ref().map_or(0, |p| p.len())
                + index.len()
                + filelog_bytes.as_ref().map_or(0, Vec::len);
            let policy = self
                .store
                .inline_policy()
                .filter(|p| pack_bytes.is_some() && !sharded && p.admits(state, total as u64));
            match (policy, pack_bytes) {
                (Some(policy), Some(pack)) => {
                    inline = Some(InlinePack {
                        pack: Blob(pack),
                        index: Blob::new(index),
                        filelog: filelog_bytes.map(Blob::new),
                    });
                    inline_budget = policy.budget_bytes;
                }
                (_, pack) => {
                    let _t = crate::timing::Phase::start("push: store objects");
                    let mut objects = Vec::with_capacity(3);
                    if let Some(pack) = pack {
                        objects.push((pack_key(self.name, &meta.id), pack.to_vec()));
                    }
                    objects.push((index_key(self.name, &meta.id), index));
                    if let Some(bytes) = filelog_bytes {
                        objects.push((filelog_key(self.name, &meta.id), bytes));
                    }
                    for (key, bytes) in objects {
                        self.store
                            .put(&key, bytes)
                            .await
                            .map_err(|e| e.to_string())?;
                    }
                }
            }
            if filelog_id.is_some() {
                remember_tips_after_push(
                    self.store,
                    self.name,
                    &state.filelog,
                    &meta.id,
                    &segment,
                    inline.is_none(),
                )
                .await;
            }
        }

        let delta = PushDelta {
            ref_updates: updates.iter().map(|(_, u)| u.clone()).collect(),
            new_pack,
            filelog: filelog_id,
            last_push_ms: now_ms,
            inline,
            inline_budget,
        };
        Ok(StagedPush::Ready {
            delta,
            updates: updates.into_iter().map(|(i, _)| i).collect(),
            errors,
        })
    }

    /// Diff each new commit against its first parent, producing file-log
    /// records with prev-pointers. `new_pack_id` is the pack just appended to
    /// `odb`; commits that already lived in an older pack are skipped.
    async fn build_filelog_segment(
        &self,
        odb: &Odb<'_>,
        new_pack_id: &str,
        state: &RepoState,
    ) -> Result<FileLogSegment, String> {
        let candidate_oids: Vec<(Oid, ObjType)> = {
            let new_index = odb
                .pack_index(new_pack_id)
                .ok_or_else(|| format!("new pack {new_pack_id} not open"))?;
            new_index
                .records
                .iter()
                .map(|r| (r.oid, r.final_type))
                .collect()
        };
        // New commits: commit-typed entries of this pack not already stored.
        let mut new_commits: Vec<Oid> = Vec::new();
        for (oid, ty) in candidate_oids {
            if ty == ObjType::Commit && !odb.contains_excluding(oid, new_pack_id) {
                new_commits.push(oid);
            }
        }
        if new_commits.is_empty() {
            return Ok(FileLogSegment::default());
        }

        // Topologically order (parents before children) within the new set.
        let set: HashSet<Oid> = new_commits.iter().copied().collect();
        let mut parsed: HashMap<Oid, crate::object::Commit> = HashMap::new();
        for &c in &new_commits {
            parsed.insert(c, odb.read_commit(c).await?);
        }
        let mut indegree: HashMap<Oid, usize> = HashMap::new();
        let mut children: HashMap<Oid, Vec<Oid>> = HashMap::new();
        for (&c, commit) in &parsed {
            let mut deg = 0;
            for p in &commit.parents {
                if set.contains(p) {
                    deg += 1;
                    children.entry(*p).or_default().push(c);
                }
            }
            indegree.insert(c, deg);
        }
        let mut queue: VecDeque<Oid> = indegree
            .iter()
            .filter(|(_, &d)| d == 0)
            .map(|(&c, _)| c)
            .collect();
        let mut ordered = Vec::with_capacity(new_commits.len());
        while let Some(c) = queue.pop_front() {
            ordered.push(c);
            for &child in children.get(&c).map(|v| v.as_slice()).unwrap_or(&[]) {
                let d = indegree.get_mut(&child).unwrap();
                *d -= 1;
                if *d == 0 {
                    queue.push_back(child);
                }
            }
        }

        // Pass 1: diff every new commit, collecting records without their
        // prev-pointers (so we know the full changed-path set up front).
        let mut segment = FileLogSegment::default();
        for c in ordered {
            let commit = &parsed[&c];
            let parent_tree = match commit.parents.first() {
                Some(p) => Some(odb.read_commit(*p).await?.tree),
                None => None,
            };
            let mut changes = Vec::new();
            diff_trees(odb, parent_tree, Some(commit.tree), "", &mut changes).await?;
            for (path, change, blob) in changes {
                segment.records.push(FileLogRecord {
                    path,
                    commit: c.to_hex(),
                    time: commit.commit_time,
                    change,
                    blob: blob.map(|b| b.to_hex()).unwrap_or_default(),
                    prev_commit: None,
                    prev_blob: None,
                });
            }
        }

        // Pass 2: fill in prev-pointers from the isolate tip cache when
        // possible (exact fingerprint or suffix extend). Cold miss still
        // scopes to the changed paths so a sharded history does not pull
        // every shard.
        let changed: HashSet<String> = segment.records.iter().map(|r| r.path.clone()).collect();
        let tips =
            tips_for_state(self.store, self.name, state, &FilelogScope::Paths(&changed)).await?;
        let mut in_push_latest: HashMap<String, (String, String)> = HashMap::new(); // path → (commit, blob)
        for r in &mut segment.records {
            let (prev_commit, prev_blob) = match in_push_latest.get(&r.path) {
                Some((pc, pb)) => (Some(pc.clone()), Some(pb.clone())),
                None => match tips.get(&r.path) {
                    Some(prev) => (Some(prev.commit.clone()), Some(prev.blob.clone())),
                    None => (None, None),
                },
            };
            r.prev_commit = prev_commit;
            r.prev_blob = prev_blob;
            in_push_latest.insert(r.path.clone(), (r.commit.clone(), r.blob.clone()));
        }
        Ok(segment)
    }
}

/// Recursive tree diff, emitting `(path, change, new-blob)` tuples for blob
/// entries. `old`/`new` are tree oids (None = absent side).
///
/// Tree objects store entries in git's canonical sort order, so both sides
/// are walked with a two-pointer merge — no maps, no re-sorting. Unchanged
/// subtrees (equal oids) are skipped without being read, which is what keeps
/// a push's file-log cost proportional to its *changes*, not tree size.
async fn diff_trees(
    odb: &Odb<'_>,
    old: Option<Oid>,
    new: Option<Oid>,
    prefix: &str,
    out: &mut Vec<(String, Change, Option<Oid>)>,
) -> Result<(), String> {
    if old == new {
        return Ok(());
    }
    let old_entries = match old {
        Some(t) => odb.read_tree(t).await?,
        None => std::rc::Rc::new(Vec::new()),
    };
    let new_entries = match new {
        Some(t) => odb.read_tree(t).await?,
        None => std::rc::Rc::new(Vec::new()),
    };

    let join = |name: &str| {
        if prefix.is_empty() {
            name.to_string()
        } else {
            format!("{prefix}/{name}")
        }
    };

    // git sorts tree entries by name with directories compared as "name/";
    // emulate that key so the merge walk pairs entries correctly even when a
    // path flips between file and directory.
    let sort_key = |e: &TreeEntry| -> Vec<u8> {
        let mut k = e.name.as_bytes().to_vec();
        if e.is_tree() {
            k.push(b'/');
        }
        k
    };

    let (mut i, mut j) = (0usize, 0usize);
    while i < old_entries.len() || j < new_entries.len() {
        let take = match (old_entries.get(i), new_entries.get(j)) {
            (Some(oe), Some(ne)) => sort_key(oe).cmp(&sort_key(ne)),
            (Some(_), None) => std::cmp::Ordering::Less,
            (None, Some(_)) => std::cmp::Ordering::Greater,
            (None, None) => unreachable!(),
        };
        match take {
            std::cmp::Ordering::Equal => {
                let (oe, ne) = (&old_entries[i], &new_entries[j]);
                i += 1;
                j += 1;
                if oe.oid == ne.oid && oe.mode == ne.mode {
                    continue;
                }
                let path = join(&ne.name);
                match (oe.is_tree(), ne.is_tree()) {
                    (true, true) => {
                        Box::pin(diff_trees(odb, Some(oe.oid), Some(ne.oid), &path, out)).await?
                    }
                    (true, false) => {
                        Box::pin(diff_trees(odb, Some(oe.oid), None, &path, out)).await?;
                        out.push((path, Change::Add, Some(ne.oid)));
                    }
                    (false, true) => {
                        out.push((path.clone(), Change::Delete, None));
                        Box::pin(diff_trees(odb, None, Some(ne.oid), &path, out)).await?;
                    }
                    (false, false) => out.push((path, Change::Modify, Some(ne.oid))),
                }
            }
            std::cmp::Ordering::Less => {
                let oe = &old_entries[i];
                i += 1;
                let path = join(&oe.name);
                if oe.is_tree() {
                    Box::pin(diff_trees(odb, Some(oe.oid), None, &path, out)).await?;
                } else {
                    out.push((path, Change::Delete, None));
                }
            }
            std::cmp::Ordering::Greater => {
                let ne = &new_entries[j];
                j += 1;
                let path = join(&ne.name);
                if ne.is_tree() {
                    Box::pin(diff_trees(odb, None, Some(ne.oid), &path, out)).await?;
                } else {
                    out.push((path, Change::Add, Some(ne.oid)));
                }
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Fetch object selection
// ---------------------------------------------------------------------------

/// Objects to send for a fetch, plus the set the client already has (thin
/// bases).
pub struct FetchSet {
    /// Oids to include in the pack, commits first.
    pub include: Vec<Oid>,
    /// Common commits acknowledged during negotiation.
    pub common: Vec<Oid>,
    /// Objects known to exist on the client (usable as thin-pack bases).
    pub client_has: HashSet<Oid>,
}

/// Compute the object set for a fetch: everything reachable from `wants`
/// minus everything reachable from `haves`. When `filter` is set, tree-walk
/// discoveries that fail the filter are omitted; oids named in `wants` are
/// always included (gitprotocol-pack: explicit wants bypass the filter).
pub async fn collect_fetch_set(
    odb: &Odb<'_>,
    wants: &[Oid],
    haves: &[Oid],
    filter: Option<&ObjectFilter>,
) -> Result<FetchSet, String> {
    // Ancestors of haves (bounded: stop exploring once a commit is known).
    let mut have_commits: HashSet<Oid> = HashSet::new();
    let mut common = Vec::new();
    let mut queue: VecDeque<Oid> = VecDeque::new();
    for &h in haves {
        if odb.contains(h) {
            common.push(h);
            queue.push_back(h);
        }
    }
    while let Some(c) = queue.pop_front() {
        if !have_commits.insert(c) {
            continue;
        }
        if let Ok(commit) = odb.read_commit(c).await {
            for p in commit.parents {
                queue.push_back(p);
            }
        }
    }

    // Commits to send: BFS from wants, stopping at have_commits.
    let mut include_commits: Vec<Oid> = Vec::new();
    let mut seen: HashSet<Oid> = HashSet::new();
    let mut boundary: HashSet<Oid> = HashSet::new();
    let mut tags: Vec<Oid> = Vec::new();
    let mut queue: VecDeque<Oid> = VecDeque::new();
    for &w in wants {
        let (ty, _) = odb
            .read(w)
            .await?
            .ok_or_else(|| format!("want {w} not found"))?;
        match ty {
            ObjType::Tag => {
                tags.push(w);
                let peeled = odb.peel_to_commit(w).await?;
                queue.push_back(peeled);
            }
            ObjType::Commit => queue.push_back(w),
            _ => {
                // Direct tree/blob want (unusual); include as-is.
                include_commits.push(w);
            }
        }
    }
    while let Some(c) = queue.pop_front() {
        if have_commits.contains(&c) {
            boundary.insert(c);
            continue;
        }
        if !seen.insert(c) {
            continue;
        }
        include_commits.push(c);
        let commit = odb.read_commit(c).await?;
        for p in commit.parents {
            queue.push_back(p);
        }
    }

    // Objects the client demonstrably has: full tree closure of boundary
    // commits (their trees/blobs are all reachable from the client's haves).
    let mut client_has: HashSet<Oid> = HashSet::new();
    for &b in &boundary {
        client_has.insert(b);
        if let Ok(commit) = odb.read_commit(b).await {
            collect_tree_closure(odb, commit.tree, &mut client_has).await?;
        }
    }
    for &h in &have_commits {
        client_has.insert(h);
    }

    // Trees/blobs of included commits, minus what the client has.
    let mut include: Vec<Oid> = tags;
    let mut included: HashSet<Oid> = include.iter().copied().collect();
    for &c in &include_commits {
        if included.insert(c) {
            include.push(c);
        }
    }
    for &c in &include_commits {
        // Direct tree/blob wants land here too; read() dispatches on type.
        let (ty, data) = odb
            .read(c)
            .await?
            .ok_or_else(|| format!("object {c} not found"))?;
        if ty != ObjType::Commit {
            continue;
        }
        let commit = crate::object::parse_commit(&data)?;
        collect_new_tree_objects(
            odb,
            commit.tree,
            &client_has,
            &mut included,
            &mut include,
            filter,
            0,
        )
        .await?;
    }

    Ok(FetchSet {
        include,
        common,
        client_has,
    })
}

/// A shallow (`--depth N`) fetch plan: the objects to send, plus the
/// shallow-boundary bookkeeping the client needs in the `shallow-info`
/// response section.
pub struct ShallowPlan {
    pub set: FetchSet,
    /// Commits whose parents are omitted (the new shallow boundary).
    pub shallow: Vec<Oid>,
    /// Commits the client held as shallow that are now fully included.
    pub unshallow: Vec<Oid>,
}

/// Compute the object set for a depth-bounded fetch. Walks commits from
/// `wants` to at most `depth` commits deep (the tip is depth 1, matching
/// `git --depth`), includes each reached commit's tree closure (optionally
/// filtered), and records the depth-boundary commits as shallow.
/// `client_shallow` are the boundaries the client already has (for deepening
/// an existing shallow clone); commits among them that we now include with
/// parents become `unshallow`.
pub async fn collect_shallow_set(
    odb: &Odb<'_>,
    wants: &[Oid],
    depth: usize,
    client_shallow: &HashSet<Oid>,
    filter: Option<&ObjectFilter>,
) -> Result<ShallowPlan, String> {
    let depth = depth.max(1);
    let mut include_commits: Vec<Oid> = Vec::new();
    let mut seen: HashSet<Oid> = HashSet::new();
    let mut shallow: Vec<Oid> = Vec::new();
    let mut tags: Vec<Oid> = Vec::new();
    let mut queue: VecDeque<(Oid, usize)> = VecDeque::new();

    for &w in wants {
        let (ty, _) = odb
            .read(w)
            .await?
            .ok_or_else(|| format!("want {w} not found"))?;
        match ty {
            ObjType::Tag => {
                tags.push(w);
                queue.push_back((odb.peel_to_commit(w).await?, 1));
            }
            ObjType::Commit => queue.push_back((w, 1)),
            _ => include_commits.push(w),
        }
    }

    while let Some((c, d)) = queue.pop_front() {
        if !seen.insert(c) {
            continue;
        }
        include_commits.push(c);
        let commit = odb.read_commit(c).await?;
        if d >= depth {
            // Boundary: omit parents. If it has any, the client sees it as
            // shallow.
            if !commit.parents.is_empty() {
                shallow.push(c);
            }
        } else {
            for p in commit.parents {
                queue.push_back((p, d + 1));
            }
        }
    }

    // A previously-shallow boundary the client now has in full (its parents
    // are included this round) is no longer shallow.
    let boundary: HashSet<Oid> = shallow.iter().copied().collect();
    let unshallow: Vec<Oid> = client_shallow
        .iter()
        .copied()
        .filter(|c| seen.contains(c) && !boundary.contains(c))
        .collect();

    // Objects: tree closure of every included commit. Sending objects the
    // client may already have (on a re-deepen) is harmless — git dedupes —
    // so the skip set is empty.
    let skip: HashSet<Oid> = HashSet::new();
    let mut include: Vec<Oid> = tags;
    let mut included: HashSet<Oid> = include.iter().copied().collect();
    for &c in &include_commits {
        if included.insert(c) {
            include.push(c);
        }
    }
    for &c in &include_commits {
        let (ty, data) = odb
            .read(c)
            .await?
            .ok_or_else(|| format!("object {c} not found"))?;
        if ty != ObjType::Commit {
            continue;
        }
        let commit = crate::object::parse_commit(&data)?;
        collect_new_tree_objects(
            odb,
            commit.tree,
            &skip,
            &mut included,
            &mut include,
            filter,
            0,
        )
        .await?;
    }

    Ok(ShallowPlan {
        set: FetchSet {
            include,
            common: Vec::new(),
            client_has: HashSet::new(),
        },
        shallow,
        unshallow,
    })
}

/// Add every object in `tree`'s closure to `out`.
async fn collect_tree_closure(
    odb: &Odb<'_>,
    tree: Oid,
    out: &mut HashSet<Oid>,
) -> Result<(), String> {
    if !out.insert(tree) {
        return Ok(());
    }
    let entries = odb.read_tree(tree).await?;
    for e in entries.iter() {
        if e.is_tree() {
            Box::pin(collect_tree_closure(odb, e.oid, out)).await?;
        } else {
            out.insert(e.oid);
        }
    }
    Ok(())
}

/// Add tree-closure objects not already in `skip`/`included`, honouring an
/// optional object filter. `tree_depth` is 0 for a commit's root tree.
/// Explicit wants are added by the caller before this walk, so they are never
/// re-evaluated here.
async fn collect_new_tree_objects(
    odb: &Odb<'_>,
    tree: Oid,
    skip: &HashSet<Oid>,
    included: &mut HashSet<Oid>,
    out: &mut Vec<Oid>,
    filter: Option<&ObjectFilter>,
    tree_depth: usize,
) -> Result<(), String> {
    if skip.contains(&tree) || !included.insert(tree) {
        return Ok(());
    }
    // tree:<depth> can omit the tree itself (and everything under it).
    if let Some(f) = filter {
        if !f.include_tree_at(tree_depth) {
            included.remove(&tree);
            return Ok(());
        }
    }
    out.push(tree);
    let entries = odb.read_tree(tree).await?;
    for e in entries.iter() {
        if e.is_tree() {
            Box::pin(collect_new_tree_objects(
                odb,
                e.oid,
                skip,
                included,
                out,
                filter,
                tree_depth + 1,
            ))
            .await?;
        } else {
            // Blob / symlink / gitlink. Filter only applies to blob objects;
            // gitlinks (commits) and anything we can't type stay included so
            // we don't break submodule-bearing trees.
            if let Some(f) = filter {
                match odb.meta(e.oid) {
                    Some((ObjType::Blob, size)) if !f.include_blob(size) => continue,
                    _ => {}
                }
            }
            if !skip.contains(&e.oid) && included.insert(e.oid) {
                out.push(e.oid);
            }
        }
    }
    Ok(())
}

/// How one planned object will be emitted into the response pack.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EmitMode {
    /// Copy the stored compressed payload verbatim (full entry).
    Copy,
    /// Copy the stored compressed delta verbatim as `REF_DELTA` on this base.
    RefDelta(Oid),
    /// Base unavailable to the client: materialize and re-deflate.
    Materialize,
}

/// A fully decided pack emission plan: which entries, from which packs, in
/// which representation. Metadata only (~100 B/object) — payload bytes are
/// read during emission, not planning.
pub struct PackPlan {
    pub entries: Vec<(String, EntryRecord, EmitMode)>,
}

/// Decide the emission plan for a fetch set, reusing compressed bytes
/// wherever the representation allows.
///
/// Objects are emitted in *source pack offset order*, not selection order:
/// reads then walk each pack sequentially, so the odb's block cache turns
/// per-object ranged reads into O(bytes / block size) backend requests.
/// (Entry order within a pack is ours to choose — we only emit full and
/// `REF_DELTA` entries, which `git index-pack` accepts in any order.)
pub fn plan_pack(odb: &Odb<'_>, set: &FetchSet, thin_ok: bool) -> Result<PackPlan, String> {
    let included: HashSet<Oid> = set.include.iter().copied().collect();
    let mut entries: Vec<(String, EntryRecord, EmitMode)> = Vec::with_capacity(set.include.len());
    for &oid in &set.include {
        let (pack_id, rec) = odb
            .locate(oid)
            .ok_or_else(|| format!("object {oid} not found"))?;
        let mode = match rec.base_oid {
            None => EmitMode::Copy,
            Some(base)
                if included.contains(&base) || (thin_ok && set.client_has.contains(&base)) =>
            {
                EmitMode::RefDelta(base)
            }
            Some(_) => EmitMode::Materialize,
        };
        entries.push((pack_id.to_string(), rec.clone(), mode));
    }
    entries.sort_by(|a, b| (&a.0, a.1.data_start).cmp(&(&b.0, b.1.data_start)));
    Ok(PackPlan { entries })
}

/// Incremental pack emission: yields the pack in bounded chunks so a
/// response can stream a repo of any size without holding it in memory (the
/// Workers isolate limit is a hard 128 MiB — see `tests/memory.rs`).
///
/// Copied payloads are appended in ≤1 MiB pieces via ranged reads (a single
/// huge blob is never resident); only [`EmitMode::Materialize`] entries
/// (deltas whose base the client lacks — rare) materialize a whole object.
pub struct PackEmitter {
    entries: Vec<(String, EntryRecord, EmitMode)>,
    idx: usize,
    /// Payload bytes of the current entry already appended.
    payload_pos: u64,
    header_written: bool,
    writer: Option<crate::pack::write::PackWriter>,
}

/// Target response chunk size, and the piece size for copied payload reads.
const EMIT_CHUNK: usize = 1024 * 1024;

impl PackEmitter {
    pub fn new(plan: PackPlan) -> PackEmitter {
        let writer = crate::pack::write::PackWriter::new(plan.entries.len() as u32);
        PackEmitter {
            entries: plan.entries,
            idx: 0,
            payload_pos: 0,
            header_written: false,
            writer: Some(writer),
        }
    }

    /// Produce the next ~[`EMIT_CHUNK`] of pack bytes, or `None` when done.
    pub async fn next_chunk(&mut self, odb: &Odb<'_>) -> Result<Option<Vec<u8>>, String> {
        let Some(w) = self.writer.as_mut() else {
            return Ok(None);
        };
        while self.idx < self.entries.len() && w.buffered() < EMIT_CHUNK {
            let (pack_id, rec, mode) = &self.entries[self.idx];
            match mode {
                EmitMode::Materialize => {
                    let (ty, content) = odb
                        .read(rec.oid)
                        .await?
                        .ok_or_else(|| format!("object {} not found", rec.oid))?;
                    w.add_full(ty, &content);
                    self.idx += 1;
                }
                EmitMode::Copy | EmitMode::RefDelta(_) => {
                    if !self.header_written {
                        match mode {
                            EmitMode::Copy => w.begin_full_precompressed(rec.stored_type, rec.size),
                            EmitMode::RefDelta(base) => {
                                w.begin_ref_delta_precompressed(*base, rec.payload_size)
                            }
                            EmitMode::Materialize => unreachable!(),
                        }
                        self.header_written = true;
                        self.payload_pos = 0;
                    }
                    let total = rec.data_end - rec.data_start;
                    let piece = (total - self.payload_pos).min(EMIT_CHUNK as u64);
                    let bytes = odb
                        .read_compressed_range(pack_id, rec, self.payload_pos, piece)
                        .await?;
                    w.append_payload(&bytes);
                    self.payload_pos += piece;
                    if self.payload_pos >= total {
                        w.end_entry();
                        self.header_written = false;
                        self.idx += 1;
                    }
                }
            }
        }
        if self.idx < self.entries.len() {
            return Ok(Some(w.take_chunk()));
        }
        // All entries emitted: flush whatever is buffered plus the trailer.
        let mut out = w.take_chunk();
        let (tail, _sum) = self.writer.take().unwrap().finish();
        out.extend_from_slice(&tail);
        Ok(Some(out))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::storage::MemStore;
    use futures::executor::block_on;

    fn record(path: &str, n: u64) -> FileLogRecord {
        // Offset by 1: the all-zero oid encodes "absent" in GSFL.
        FileLogRecord {
            path: path.to_string(),
            commit: format!("{:040x}", n + 1),
            time: n as i64,
            change: if n == 0 { Change::Add } else { Change::Modify },
            blob: format!("{:040x}", n + 1_000_000),
            prev_commit: (n > 0).then(|| format!("{n:040x}")),
            prev_blob: (n > 0).then(|| format!("{:040x}", n + 999_999)),
        }
    }

    #[test]
    fn filelog_segment_binary_roundtrip() {
        let seg = FileLogSegment {
            records: vec![record("a/b.txt", 0), record("a/b.txt", 1), record("z", 5)],
        };
        let parsed = FileLogSegment::from_bytes(&seg.to_bytes()).unwrap();
        assert_eq!(parsed.records.len(), 3);
        assert_eq!(parsed.records[0].path, "a/b.txt");
        assert_eq!(parsed.records[0].change, Change::Add);
        assert_eq!(parsed.records[1].prev_commit, seg.records[1].prev_commit);
        assert!(FileLogSegment::from_bytes(b"JUNK").is_err());
    }

    #[test]
    fn sharded_filelog_roundtrip_and_scoped_loads() {
        block_on(async {
            clear_filelog_cache_for_test();
            let store = MemStore::new();
            // Enough records across enough paths to force several shards.
            let mut records = Vec::new();
            for p in 0..3_000 {
                let path = format!("dir{:02}/subdir/file{p:05}.txt", p % 20);
                for v in 0..3 {
                    records.push(record(&path, v));
                }
            }
            let shards = write_sharded_filelog(&store, "r", "seg", records.clone())
                .await
                .unwrap();
            assert!(shards >= 3, "expected several shards, got {shards}");

            let state = RepoState {
                filelog: vec!["seg".to_string()],
                ..RepoState::empty()
            };

            // Exact-path scope: exactly one shard is loaded (a path's records
            // are never split), and the chain is complete and in order.
            clear_filelog_cache_for_test();
            store.reset_op_counts();
            let target = "dir07/subdir/file00707.txt";
            let segs = load_filelog_scoped(&store, "r", &state, &FilelogScope::Path(target))
                .await
                .unwrap();
            // index + 1 shard = 2 reads
            assert_eq!(store.op_counts().class_b, 2, "one shard per path query");
            let chain = records_for_path(&segs, target);
            assert_eq!(chain.len(), 3);
            assert_eq!(chain[0].time, 2, "newest first");
            assert_eq!(chain[2].change, Change::Add);

            // Isolate cache: repeat query does no Class B.
            store.reset_op_counts();
            let _ = load_filelog_scoped(&store, "r", &state, &FilelogScope::Path(target))
                .await
                .unwrap();
            assert_eq!(store.op_counts().class_b, 0, "filelog cache hit");

            // Prefix scope: sees every path in the directory.
            let segs =
                load_filelog_scoped(&store, "r", &state, &FilelogScope::Prefix("dir07/subdir/"))
                    .await
                    .unwrap();
            let view = FileLogView::new(&segs);
            for p in 0..3_000u32 {
                if p % 20 == 7 {
                    let path = format!("dir07/subdir/file{p:05}.txt");
                    assert!(!view.records(&path).is_empty(), "{path} visible");
                }
            }
            assert!(!view.commits_under("dir07/").is_empty());

            // Scoped load must return a strict subset of the whole log.
            clear_filelog_cache_for_test();
            store.reset_op_counts();
            let all = load_filelog_scoped(&store, "r", &state, &FilelogScope::All)
                .await
                .unwrap();
            let all_reads = store.op_counts().class_b;
            assert_eq!(all.iter().map(|s| s.records.len()).sum::<usize>(), 9_000);
            // Cold load: index + every shard. (Cache flushes under budget may
            // re-fetch a key; never fewer than the shard set.)
            assert!(
                all_reads as usize > shards,
                "cold full load: got {all_reads} Class B for {shards} shards"
            );
            // Deleting removes the index and every shard.
            delete_filelog(&store, "r", "seg").await.unwrap();
            assert!(store.keys().iter().all(|k| !k.contains("filelog")));
        });
    }

    #[test]
    fn scope_intersection_rules() {
        let hit = |scope: &FilelogScope<'_>, min: &str, max: &str| scope.intersects(min, max);
        // Path scope.
        assert!(hit(&FilelogScope::Path("m"), "a", "z"));
        assert!(!hit(&FilelogScope::Path("a"), "b", "z"));
        assert!(!hit(&FilelogScope::Path("z"), "a", "y"));
        // Prefix scope: shards strictly before or after the prefix range are
        // excluded…
        assert!(!hit(&FilelogScope::Prefix("src/"), "a", "b"));
        assert!(!hit(&FilelogScope::Prefix("src/"), "srcz", "zzz"));
        // …but shards starting inside or spanning the range are included.
        assert!(hit(&FilelogScope::Prefix("src/"), "src/zz", "zzz"));
        assert!(hit(&FilelogScope::Prefix("src/"), "a", "zzz"));
        assert!(hit(&FilelogScope::Prefix(""), "a", "b")); // root: everything
                                                           // Paths scope.
        let mut set = std::collections::HashSet::new();
        set.insert("m/file".to_string());
        assert!(hit(&FilelogScope::Paths(&set), "a", "z"));
        assert!(!hit(&FilelogScope::Paths(&set), "n", "z"));
    }

    #[test]
    fn tip_cache_skips_repeat_and_extends_suffix() {
        block_on(async {
            clear_filelog_cache_for_test();
            let store = MemStore::new();
            let mut ids = Vec::new();
            for i in 0..8u64 {
                let id = format!("seg{i}");
                let seg = FileLogSegment {
                    records: vec![
                        record("tracked.txt", i),
                        record(&format!("other{i}.txt"), i),
                    ],
                };
                let bytes = seg.to_bytes();
                let key = filelog_key("tip-repo", &id);
                store.put(&key, bytes).await.unwrap();
                ids.push(id);
            }
            clear_filelog_cache_for_test();
            let state = RepoState {
                filelog: ids.clone(),
                ..RepoState::empty()
            };
            let changed: HashSet<String> = ["tracked.txt".to_string()].into_iter().collect();

            store.reset_op_counts();
            let tips = tips_for_state(&store, "tip-repo", &state, &FilelogScope::Paths(&changed))
                .await
                .unwrap();
            let cold = store.op_counts().class_b;
            assert_eq!(
                cold, 9,
                "cold tip build probes the snapshot, then loads each plain segment"
            );
            assert_eq!(
                tips.get("tracked.txt").unwrap().commit,
                format!("{:040x}", 8)
            );

            store.reset_op_counts();
            let tips2 = tips_for_state(&store, "tip-repo", &state, &FilelogScope::Paths(&changed))
                .await
                .unwrap();
            assert_eq!(store.op_counts().class_b, 0, "exact tip-cache hit");
            assert_eq!(
                tips2.get("tracked.txt").map(|t| t.commit.as_str()),
                tips.get("tracked.txt").map(|t| t.commit.as_str())
            );

            // Simulate the push that just landed: fold seg into tip cache.
            let new = FileLogSegment {
                records: vec![record("tracked.txt", 8)],
            };
            remember_tips_after_push(&store, "tip-repo", &ids, "seg8", &new, true).await;
            let mut ids2 = ids.clone();
            ids2.push("seg8".into());
            let key = filelog_key("tip-repo", "seg8");
            let bytes = new.to_bytes();
            store.put(&key, bytes).await.unwrap();

            let state2 = RepoState {
                filelog: ids2,
                ..RepoState::empty()
            };
            store.reset_op_counts();
            let tips3 = tips_for_state(&store, "tip-repo", &state2, &FilelogScope::Paths(&changed))
                .await
                .unwrap();
            assert_eq!(
                store.op_counts().class_b,
                0,
                "post-push tip fingerprint matches; no suffix reload"
            );
            assert_eq!(
                tips3.get("tracked.txt").unwrap().commit,
                format!("{:040x}", 9)
            );

            // Concurrent segment from another isolate: only the new id is read.
            let foreign = FileLogSegment {
                records: vec![record("tracked.txt", 9)],
            };
            let fkey = filelog_key("tip-repo", "seg9");
            let fbytes = foreign.to_bytes();
            store.put(&fkey, fbytes).await.unwrap();
            let mut ids3 = state2.filelog.clone();
            ids3.push("seg9".into());
            let state3 = RepoState {
                filelog: ids3,
                ..RepoState::empty()
            };
            store.reset_op_counts();
            let tips4 = tips_for_state(&store, "tip-repo", &state3, &FilelogScope::Paths(&changed))
                .await
                .unwrap();
            assert_eq!(
                store.op_counts().class_b,
                1,
                "suffix extend loads only the new segment"
            );
            assert_eq!(
                tips4.get("tracked.txt").unwrap().commit,
                format!("{:040x}", 10)
            );
        });
    }

    #[test]
    fn tip_snapshot_serves_a_fresh_isolate() {
        block_on(async {
            clear_filelog_cache_for_test();
            let store = MemStore::new();
            let mut ids = Vec::new();
            for i in 0..4u64 {
                let id = format!("seg{i}");
                let seg = FileLogSegment {
                    records: vec![record("tracked.txt", i)],
                };
                store
                    .put(&filelog_key("snap", &id), seg.to_bytes())
                    .await
                    .unwrap();
                ids.push(id);
            }
            let state = RepoState {
                filelog: ids,
                ..RepoState::empty()
            };
            let changed: HashSet<String> = ["tracked.txt".to_string()].into_iter().collect();
            store.reset_op_counts();
            tips_for_state(&store, "snap", &state, &FilelogScope::Paths(&changed))
                .await
                .unwrap();
            assert_eq!(
                store.op_counts().class_b,
                5,
                "cold load probes the snapshot, then reads each segment"
            );
            assert_eq!(
                store.op_counts().class_a,
                1,
                "cold load writes the snapshot"
            );

            clear_filelog_cache_for_test();
            store.reset_op_counts();
            let tips = tips_for_state(&store, "snap", &state, &FilelogScope::Paths(&changed))
                .await
                .unwrap();
            assert_eq!(
                store.op_counts().class_b,
                1,
                "fresh isolate reads the snapshot"
            );
            assert_eq!(store.op_counts().class_a, 0);
            assert_eq!(
                tips.get("tracked.txt").unwrap().commit,
                format!("{:040x}", 4)
            );
        });
    }

    #[test]
    fn racing_push_keeps_the_tip_cache_prefix() {
        block_on(async {
            clear_filelog_cache_for_test();
            let store = MemStore::new();
            let ids = Vec::<String>::new();
            let first = FileLogSegment {
                records: vec![record("a.txt", 1)],
            };
            let second = FileLogSegment {
                records: vec![record("b.txt", 2)],
            };
            remember_tips_after_push(&store, "race", &ids, "segA", &first, true).await;
            // segB started from the same empty snapshot and finishes second.
            remember_tips_after_push(&store, "race", &ids, "segB", &second, true).await;
            store
                .put(&filelog_key("race", "segA"), first.to_bytes())
                .await
                .unwrap();
            store
                .put(&filelog_key("race", "segB"), second.to_bytes())
                .await
                .unwrap();
            let state = RepoState {
                filelog: vec!["segA".into(), "segB".into()],
                ..RepoState::empty()
            };
            let changed: HashSet<String> = ["a.txt".into(), "b.txt".into()].into_iter().collect();
            store.reset_op_counts();
            let tips = tips_for_state(&store, "race", &state, &FilelogScope::Paths(&changed))
                .await
                .unwrap();
            assert_eq!(
                store.op_counts().class_b,
                1,
                "the cache still names segA, so only segB is read"
            );
            assert!(tips.contains_key("a.txt"));
            assert!(tips.contains_key("b.txt"));
        });
    }

    #[test]
    fn tip_snapshot_rejects_trailing_bytes() {
        let tips = RepoTips {
            filelog_ids: vec!["a".into()],
            tips: HashMap::new(),
        };
        let mut bytes = encode_tips(&tips).unwrap();
        bytes.push(1);
        assert!(decode_tips(&bytes).is_none());
    }

    /// Tiny commit+tree+blobs fixture for filter selection tests.
    async fn install_fixture(store: &MemStore, repo: &str) -> (Oid, Oid, Oid, Oid, String) {
        use crate::object::{encode_tree, hash_object};
        use crate::pack::write::PackWriter;

        let small = b"tiny".to_vec();
        let large = vec![b'X'; 2048];
        let small_oid = hash_object(ObjType::Blob, &small);
        let large_oid = hash_object(ObjType::Blob, &large);
        let mut entries = vec![
            TreeEntry {
                mode: "100644".into(),
                name: "large.bin".into(),
                oid: large_oid,
            },
            TreeEntry {
                mode: "100644".into(),
                name: "small.txt".into(),
                oid: small_oid,
            },
        ];
        entries.sort_by(|a, b| a.name.cmp(&b.name));
        let tree = encode_tree(&entries);
        let tree_oid = hash_object(ObjType::Tree, &tree);
        let commit = format!(
            "tree {tree_oid}\nauthor T <t@x> 1700000000 +0000\ncommitter T <t@x> 1700000000 +0000\n\nmsg\n"
        );
        let commit_oid = hash_object(ObjType::Commit, commit.as_bytes());

        let mut w = PackWriter::new(4);
        w.add_full(ObjType::Blob, &small);
        w.add_full(ObjType::Blob, &large);
        w.add_full(ObjType::Tree, &tree);
        w.add_full(ObjType::Commit, commit.as_bytes());
        let (pack, _) = w.finish();

        let id = crate::testutil::install_pack(store, repo, &pack).await;
        (commit_oid, tree_oid, small_oid, large_oid, id)
    }

    #[test]
    fn fetch_set_blob_none_omits_blobs_keeps_tree() {
        block_on(async {
            let store = MemStore::new();
            let (commit, tree, small, large, id) = install_fixture(&store, "r").await;
            let odb = Odb::open(&store, "r", &[id]).await.unwrap();
            let filter = ObjectFilter::BlobNone;
            let set = collect_fetch_set(&odb, &[commit], &[], Some(&filter))
                .await
                .unwrap();
            let have: HashSet<Oid> = set.include.iter().copied().collect();
            assert!(have.contains(&commit), "commit included");
            assert!(have.contains(&tree), "tree included");
            assert!(!have.contains(&small), "small blob filtered");
            assert!(!have.contains(&large), "large blob filtered");
        });
    }

    #[test]
    fn fetch_set_blob_limit_keeps_small_omits_large() {
        block_on(async {
            let store = MemStore::new();
            let (commit, _tree, small, large, id) = install_fixture(&store, "r").await;
            let odb = Odb::open(&store, "r", &[id]).await.unwrap();
            let filter = ObjectFilter::BlobLimit(100);
            let set = collect_fetch_set(&odb, &[commit], &[], Some(&filter))
                .await
                .unwrap();
            let have: HashSet<Oid> = set.include.iter().copied().collect();
            assert!(have.contains(&small), "small blob under limit");
            assert!(!have.contains(&large), "large blob over limit");
        });
    }

    #[test]
    fn fetch_set_explicit_blob_want_bypasses_filter() {
        block_on(async {
            let store = MemStore::new();
            let (commit, _tree, small, large, id) = install_fixture(&store, "r").await;
            let odb = Odb::open(&store, "r", &[id]).await.unwrap();
            let filter = ObjectFilter::BlobNone;
            // Skeleton + explicit want for one blob (follow-up fetch pattern).
            let set = collect_fetch_set(&odb, &[commit, large], &[], Some(&filter))
                .await
                .unwrap();
            let have: HashSet<Oid> = set.include.iter().copied().collect();
            assert!(have.contains(&large), "explicit want overrides filter");
            assert!(!have.contains(&small), "non-wanted blob still filtered");
        });
    }

    fn ingest_repo<'a>(store: &'a MemStore, states: &'a crate::refs::MemStateStore) -> Repo<'a> {
        Repo {
            store,
            states,
            name: "r",
        }
    }

    #[test]
    fn small_pack_waits_for_the_push_to_store_it() {
        block_on(async {
            let store = MemStore::new();
            let states = crate::refs::MemStateStore::new();
            let repo = ingest_repo(&store, &states);
            let mut writer = crate::pack::write::PackWriter::new(1);
            writer.add_full(ObjType::Blob, b"hello");
            let (pack, _) = writer.finish();

            store.reset_op_counts();
            let mut ingest = PackIngest::start(&repo, "n").unwrap();
            for chunk in pack.chunks(3) {
                ingest.feed(chunk).await.unwrap();
            }
            assert_eq!(store.op_counts().class_a, 0, "no upload before finish");
            let IngestedPack { id, scanned, bytes } = ingest.finish().await.unwrap();
            assert_eq!(scanned.entries.len(), 1);
            assert_eq!(bytes.as_deref(), Some(pack.as_slice()));
            assert_eq!(store.op_counts().class_a, 0, "apply_push stores it");
            assert!(store.get(&pack_key("r", &id)).await.unwrap().is_none());
        });
    }

    #[test]
    fn corrupt_small_pack_is_not_uploaded() {
        block_on(async {
            let store = MemStore::new();
            let states = crate::refs::MemStateStore::new();
            let repo = ingest_repo(&store, &states);
            store.reset_op_counts();
            let mut ingest = PackIngest::start(&repo, "bad").unwrap();
            ingest.feed(b"not a pack").await.unwrap();
            assert!(ingest.finish().await.is_err());
            assert_eq!(store.op_counts().class_a, 0);
            assert!(store.get(&pack_key("r", "p-bad")).await.unwrap().is_none());
        });
    }

    /// A one-blob pack larger than the single-put cap.
    fn big_pack() -> Vec<u8> {
        // Incompressible, so the pack itself crosses the 5 MiB put cap.
        let content = crate::testutil::deterministic_noise(6 * 1024 * 1024, 0x1234_5678);
        let mut writer = crate::pack::write::PackWriter::new(1);
        writer.add_full(ObjType::Blob, &content);
        let (pack, _) = writer.finish();
        assert!(pack.len() > SINGLE_PUT_MAX);
        pack
    }

    #[test]
    fn pack_over_the_put_cap_spills_to_multipart() {
        block_on(async {
            let store = MemStore::new();
            let states = crate::refs::MemStateStore::new();
            let repo = ingest_repo(&store, &states);
            let pack = big_pack();

            store.reset_op_counts();
            let mut ingest = PackIngest::start(&repo, "big").unwrap();
            for chunk in pack.chunks(64 * 1024) {
                ingest.feed(chunk).await.unwrap();
            }
            assert!(
                store.op_counts().class_a >= 2,
                "create plus at least one part, got {}",
                store.op_counts().class_a
            );
            let IngestedPack { id, scanned, bytes } = ingest.finish().await.unwrap();
            assert!(bytes.is_none(), "a spilled pack is not kept in memory");
            assert_eq!(scanned.entries.len(), 1);
            assert!(store.op_counts().class_a >= 3, "complete is a third write");
            assert_eq!(store.get(&pack_key("r", &id)).await.unwrap().unwrap(), pack);
            assert_eq!(store.open_uploads(), 0);
        });
    }

    #[test]
    fn corrupt_spilled_pack_aborts_its_upload() {
        block_on(async {
            let store = MemStore::new();
            let states = crate::refs::MemStateStore::new();
            let repo = ingest_repo(&store, &states);
            // Truncated: every chunk scans, and only `finish` sees the
            // missing trailer.
            let mut pack = big_pack();
            pack.truncate(pack.len() - 10);

            let mut ingest = PackIngest::start(&repo, "bad").unwrap();
            for chunk in pack.chunks(64 * 1024) {
                ingest.feed(chunk).await.unwrap();
            }
            assert_eq!(store.open_uploads(), 1, "the pack spilled to multipart");
            assert!(ingest.finish().await.is_err());
            assert_eq!(store.open_uploads(), 0, "the upload was aborted");
            assert!(store.get(&pack_key("r", "p-bad")).await.unwrap().is_none());
        });
    }

    /// A pack holding one commit with one file, and the commit's id.
    fn commit_pack(message: &str) -> (Vec<u8>, Oid) {
        let blob = message.as_bytes();
        let blob_id = crate::object::hash_object(ObjType::Blob, blob);
        let mut tree = b"100644 f\0".to_vec();
        tree.extend_from_slice(&blob_id.0);
        let tree_id = crate::object::hash_object(ObjType::Tree, &tree);
        let commit = format!(
            "tree {}\nauthor A <a@example.com> 0 +0000\ncommitter A <a@example.com> 0 +0000\n\n{message}\n",
            tree_id.to_hex()
        );
        let commit_id = crate::object::hash_object(ObjType::Commit, commit.as_bytes());
        let mut writer = crate::pack::write::PackWriter::new(3);
        writer.add_full(ObjType::Blob, blob);
        writer.add_full(ObjType::Tree, &tree);
        writer.add_full(ObjType::Commit, commit.as_bytes());
        (writer.finish().0, commit_id)
    }

    /// Ingest `pack` under `nonce` and apply `commands` against the current
    /// state. Returns the pack id and the outcome.
    async fn push(
        repo: &Repo<'_>,
        nonce: &str,
        pack: &[u8],
        commands: Vec<RefUpdate>,
    ) -> (String, PushOutcome) {
        let mut ingest = PackIngest::start(repo, nonce).unwrap();
        ingest.feed(pack).await.unwrap();
        let ingested = ingest.finish().await.unwrap();
        let id = ingested.id.clone();
        let state = repo.load_state().await.unwrap().state;
        let outcome = repo
            .apply_push(commands, Some(ingested), state, 0)
            .await
            .unwrap();
        (id, outcome)
    }

    fn create_main(new: Oid) -> Vec<RefUpdate> {
        vec![RefUpdate {
            name: "refs/heads/main".to_string(),
            old: Oid::ZERO,
            new,
        }]
    }

    fn keys_naming(store: &MemStore, pack_id: &str) -> Vec<String> {
        store
            .keys()
            .into_iter()
            .filter(|k| k.contains(pack_id))
            .collect()
    }

    #[test]
    fn rejected_push_deletes_what_it_staged() {
        block_on(async {
            let store = MemStore::new();
            let states = crate::refs::MemStateStore::new();
            let repo = ingest_repo(&store, &states);

            let (pack, first) = commit_pack("one");
            let (landed, out) = push(&repo, "one", &pack, create_main(first)).await;
            assert!(out.applied);
            let kept = keys_naming(&store, &landed);
            assert!(kept.iter().any(|k| k.ends_with(".pack")));
            assert!(kept.iter().any(|k| k.ends_with(".idx")));
            assert!(kept.iter().any(|k| k.contains("/filelog/")));

            // Stale old value: the state store refuses it after the pack,
            // index, and file-log segment are written.
            let (pack, second) = commit_pack("two");
            let (stale, out) = push(&repo, "two", &pack, create_main(second)).await;
            assert!(!out.applied);
            assert_eq!(out.results[0].error.as_deref(), Some("fetch first"));
            assert_eq!(keys_naming(&store, &stale), Vec::<String>::new());

            // A target the pack doesn't carry is refused before the state
            // store is called.
            let (pack, _) = commit_pack("three");
            let missing = crate::object::hash_object(ObjType::Commit, b"absent");
            let update = vec![RefUpdate {
                name: "refs/heads/other".to_string(),
                old: Oid::ZERO,
                new: missing,
            }];
            let (orphan, out) = push(&repo, "three", &pack, update).await;
            assert!(!out.applied);
            assert_eq!(
                out.results[0].error.as_deref(),
                Some("missing necessary objects")
            );
            assert_eq!(keys_naming(&store, &orphan), Vec::<String>::new());

            assert_eq!(keys_naming(&store, &landed), kept);
            let state = repo.load_state().await.unwrap().state;
            assert_eq!(state.packs.len(), 1);
        });
    }

    fn overlay(
        store: &MemStore,
        states: &crate::refs::MemStateStore,
        policy: crate::inline::InlinePolicy,
    ) -> crate::inline::InlineOverlay<'static> {
        crate::inline::InlineOverlay::new(Rc::new(store.clone()), Rc::new(states.clone()), policy)
    }

    fn inline_repo<'a>(backend: &'a crate::inline::InlineOverlay<'static>) -> Repo<'a> {
        Repo {
            store: backend,
            states: backend,
            name: "r",
        }
    }

    /// True when a fresh request can read `oid`.
    async fn readable(store: &MemStore, states: &crate::refs::MemStateStore, oid: Oid) -> bool {
        let backend = overlay(store, states, crate::inline::InlinePolicy::OFF);
        let repo = inline_repo(&backend);
        let state = repo.load_state().await.unwrap().state;
        let odb = repo.odb(&state).await.unwrap();
        odb.read(oid).await.unwrap().is_some()
    }

    #[test]
    fn small_push_lands_inline_without_r2_writes() {
        block_on(async {
            let store = MemStore::new();
            let states = crate::refs::MemStateStore::new();
            let backend = overlay(&store, &states, crate::inline::InlinePolicy::PRODUCTION);
            let repo = inline_repo(&backend);

            store.reset_op_counts();
            let (pack, first) = commit_pack("one");
            let (id, out) = push(&repo, "one", &pack, create_main(first)).await;
            assert!(out.applied);
            assert_eq!(store.op_counts().class_a, 0, "no pack, index, or tips put");
            assert_eq!(keys_naming(&store, &id), Vec::<String>::new());
            let state = repo.load_state().await.unwrap().state;
            let inline = &state.inline[&id];
            assert!(inline.filelog.is_some());
            assert!(readable(&store, &states, first).await);
        });
    }

    #[test]
    fn push_over_the_inline_limit_goes_to_r2() {
        block_on(async {
            let store = MemStore::new();
            let states = crate::refs::MemStateStore::new();
            let policy = crate::inline::InlinePolicy {
                push_max_bytes: 16,
                budget_bytes: 1024 * 1024,
            };
            let backend = overlay(&store, &states, policy);
            let repo = inline_repo(&backend);
            let (pack, first) = commit_pack("one");
            let (id, out) = push(&repo, "one", &pack, create_main(first)).await;
            assert!(out.applied);
            assert_eq!(keys_naming(&store, &id).len(), 3, "pack, index, filelog");
            assert!(repo.load_state().await.unwrap().state.inline.is_empty());
        });
    }

    #[test]
    fn inline_push_refused_for_budget_falls_back_to_r2() {
        block_on(async {
            let store = MemStore::new();
            let states = crate::refs::MemStateStore::new();
            let policy = crate::inline::InlinePolicy {
                push_max_bytes: crate::inline::INLINE_PUSH_MAX_BYTES,
                budget_bytes: 600,
            };
            let backend = overlay(&store, &states, policy);
            let repo = inline_repo(&backend);
            // Both pushes stage against the empty snapshot, so each fits
            // the budget alone; the state store sees they don't together.
            let snapshot = repo.load_state().await.unwrap().state;
            let mut ids = Vec::new();
            for (nonce, branch) in [("a", "refs/heads/a"), ("b", "refs/heads/b")] {
                let (pack, oid) = commit_pack(nonce);
                let mut ingest = PackIngest::start(&repo, nonce).unwrap();
                ingest.feed(&pack).await.unwrap();
                let ingested = ingest.finish().await.unwrap();
                ids.push((ingested.id.clone(), oid));
                let commands = vec![RefUpdate {
                    name: branch.to_string(),
                    old: Oid::ZERO,
                    new: oid,
                }];
                let out = repo
                    .apply_push(commands, Some(ingested), snapshot.clone(), 0)
                    .await
                    .unwrap();
                assert!(out.applied);
            }
            let state = repo.load_state().await.unwrap().state;
            assert!(state.inline.contains_key(&ids[0].0));
            assert!(!state.inline.contains_key(&ids[1].0), "over budget");
            assert_eq!(keys_naming(&store, &ids[1].0).len(), 3);
            assert!(state.inline_bytes() <= 600);
            for (_, oid) in &ids {
                assert!(readable(&store, &states, *oid).await);
            }
        });
    }

    #[test]
    fn stale_inline_push_stores_nothing() {
        block_on(async {
            let store = MemStore::new();
            let states = crate::refs::MemStateStore::new();
            let backend = overlay(&store, &states, crate::inline::InlinePolicy::PRODUCTION);
            let repo = inline_repo(&backend);
            let (pack, first) = commit_pack("one");
            push(&repo, "one", &pack, create_main(first)).await;
            let (pack, second) = commit_pack("two");
            let (stale, out) = push(&repo, "two", &pack, create_main(second)).await;
            assert!(!out.applied);
            assert!(store.keys().is_empty(), "both pushes stayed out of R2");
            let state = repo.load_state().await.unwrap().state;
            assert!(!state.inline.contains_key(&stale));
        });
    }

    #[test]
    fn repack_moves_inline_packs_to_r2() {
        block_on(async {
            let store = MemStore::new();
            let states = crate::refs::MemStateStore::new();
            let backend = overlay(&store, &states, crate::inline::InlinePolicy::PRODUCTION);
            let repo = inline_repo(&backend);
            let mut oids = Vec::new();
            let mut old = Oid::ZERO;
            for i in 0..3 {
                let (pack, oid) = commit_pack(&format!("c{i}"));
                let update = vec![RefUpdate {
                    name: "refs/heads/main".to_string(),
                    old,
                    new: oid,
                }];
                assert!(push(&repo, &format!("n{i}"), &pack, update).await.1.applied);
                oids.push(oid);
                old = oid;
            }
            assert_eq!(repo.load_state().await.unwrap().state.inline.len(), 3);

            let budget = crate::maintenance::RepackBudget {
                grace_ms: 0,
                ..Default::default()
            };
            crate::maintenance::repack_with_budget(&repo, "m", &budget)
                .await
                .unwrap();
            let state = repo.load_state().await.unwrap().state;
            assert!(state.inline.is_empty());
            assert!(
                state.retired.is_empty(),
                "inline ids leave nothing to sweep"
            );
            assert_eq!(state.packs.len(), 1);
            assert!(store
                .get(&pack_key("r", &state.packs[0].id))
                .await
                .unwrap()
                .is_some());
            let bare = Repo {
                store: &store,
                states: &states,
                name: "r",
            };
            let odb = bare.odb(&state).await.unwrap();
            for oid in oids {
                assert!(odb.read(oid).await.unwrap().is_some(), "R2 alone serves it");
            }
        });
    }
}
