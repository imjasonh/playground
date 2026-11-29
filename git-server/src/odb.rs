//! The object database: oid → object across all of a repo's packs.
//!
//! Reads are index-guided ranged gets against R2: look the oid up in the pack
//! indexes (loaded once per request and cached), fetch exactly the compressed
//! payload bytes, inflate, and — for deltas — recurse to the recorded base
//! oid. A per-instance content cache keeps tree walks (file API, blame,
//! reachability) from re-reading hot objects.

use crate::cache::ByteBudgetCache;
use crate::object::{Commit, ObjType, Oid, TreeEntry};
use crate::pack::delta::apply_delta;
use crate::pack::write::{inflate, inflate_unchecked};
use crate::pack::{EntryRecord, PackIndex};
use crate::storage::Store;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

/// Where a pack and its index live in the byte store.
pub fn pack_key(repo: &str, pack_id: &str) -> String {
    format!("{repo}/pack/{pack_id}.pack")
}

pub fn index_key(repo: &str, pack_id: &str) -> String {
    format!("{repo}/pack/{pack_id}.idx")
}

/// Cross-request pack-index cache for one isolate. Indexes are immutable
/// once written, so a hit is always safe. Eviction is LRU by approximate
/// GSIX byte size so a backlog of small indexes is not wiped by one large
/// pack. Avoids re-reading the same GSIX from R2 on every push/pull against
/// a hot repo.
const INDEX_CACHE_BUDGET: usize = 8 * 1024 * 1024;

thread_local! {
    static INDEX_CACHE: RefCell<IndexCache> = RefCell::new(IndexCache::new());
}

struct IndexCache {
    map: HashMap<String, PackIndex>,
    /// Front = least recently used.
    order: std::collections::VecDeque<String>,
    bytes: usize,
}

impl IndexCache {
    fn new() -> Self {
        Self {
            map: HashMap::new(),
            order: std::collections::VecDeque::new(),
            bytes: 0,
        }
    }

    fn index_bytes(index: &PackIndex) -> usize {
        // GSIX records are fixed-width (~82 B); match on-disk size closely.
        index.records.len() * 82
    }

    fn touch(&mut self, key: &str) {
        if let Some(i) = self.order.iter().position(|k| k == key) {
            if let Some(k) = self.order.remove(i) {
                self.order.push_back(k);
            }
        }
    }

    fn get(&mut self, key: &str) -> Option<PackIndex> {
        let hit = self.map.get(key).cloned()?;
        self.touch(key);
        Some(hit)
    }

    fn put(&mut self, key: String, index: &PackIndex) {
        // Replace on hit: pack ids can be reused after deferred deletion, and
        // keeping the stale GSIX poisons every later open of that id (lookups
        // miss; pushes fail with "object … not found").
        if let Some(old) = self.map.remove(&key) {
            self.bytes = self.bytes.saturating_sub(Self::index_bytes(&old));
            if let Some(i) = self.order.iter().position(|k| k == &key) {
                self.order.remove(i);
            }
        }
        let n = Self::index_bytes(index);
        while self.bytes + n > INDEX_CACHE_BUDGET && !self.order.is_empty() {
            if let Some(old) = self.order.pop_front() {
                if let Some(evicted) = self.map.remove(&old) {
                    self.bytes = self.bytes.saturating_sub(Self::index_bytes(&evicted));
                }
            }
        }
        // Still too big (single index > budget): skip caching rather than
        // thrashing every other entry.
        if n > INDEX_CACHE_BUDGET {
            return;
        }
        self.bytes += n;
        self.map.insert(key.clone(), index.clone());
        self.order.push_back(key);
    }

    fn forget(&mut self, key: &str) {
        if let Some(old) = self.map.remove(key) {
            self.bytes = self.bytes.saturating_sub(Self::index_bytes(&old));
        }
        if let Some(i) = self.order.iter().position(|k| k == key) {
            self.order.remove(i);
        }
    }
}

fn cached_index(key: &str) -> Option<PackIndex> {
    INDEX_CACHE.with(|c| c.borrow_mut().get(key))
}

/// Remember a pack index (call after writing it to R2, or on a cache miss).
pub fn remember_index(repo: &str, pack_id: &str, index: &PackIndex) {
    INDEX_CACHE.with(|c| c.borrow_mut().put(index_key(repo, pack_id), index));
}

/// Drop a cached index (call when the pack is deleted after the retire grace).
pub fn forget_index(repo: &str, pack_id: &str) {
    INDEX_CACHE.with(|c| c.borrow_mut().forget(&index_key(repo, pack_id)));
}

/// Test helper: drop the isolate pack-index cache.
pub fn clear_index_cache_for_test() {
    INDEX_CACHE.with(|c| {
        let mut c = c.borrow_mut();
        c.map.clear();
        c.order.clear();
        c.bytes = 0;
    });
}

/// One pack the odb can read from.
struct PackHandle {
    pack_id: String,
    index: PackIndex,
    /// Block-cached reader over the pack: turns clustered per-object reads
    /// into a handful of 4 MiB ranged gets (see [`crate::storage::BlockReader`]).
    reader: crate::storage::BlockReader,
}

/// Object database over a fixed set of packs (the repo state's pack manifest
/// at the time the request began — a consistent snapshot).
pub struct Odb<'a> {
    store: &'a dyn Store,
    packs: Vec<PackHandle>,
    cache: RefCell<ByteBudgetCache<Oid>>,
    /// Parsed-tree cache: tree walks (filelog build, fetch selection, file
    /// API) revisit the same trees; parsing entries once per oid instead of
    /// per visit is a large win on big pushes.
    tree_cache: RefCell<HashMap<Oid, Rc<Vec<TreeEntry>>>>,
}

/// Cache budget for materialized objects, sized for tree walks / blame /
/// fetch-set collection over big repos: large enough to keep hot objects
/// resident across a walk, bounded well under the 128 MiB isolate
/// (enforced by `tests/memory.rs`). Smaller budgets just trade memory
/// headroom for repeat R2 reads on the read paths.
const CONTENT_CACHE_BUDGET: usize = 48 * 1024 * 1024;

/// Parsed-tree cache entry cap (see `read_tree`).
const TREE_CACHE_MAX_ENTRIES: usize = 100_000;

impl<'a> Odb<'a> {
    /// Workers allow only a handful of simultaneous outbound connections;
    /// loading many pack indexes with one `try_join_all` overflows that and
    /// fails the request. Batch to stay under the concurrent-connection cap.
    const INDEX_LOAD_BATCH: usize = 6;

    /// Load the indexes for `pack_ids` (one Class B read per pack on cache
    /// miss). Loads run in small concurrent batches.
    pub async fn open(
        store: &'a dyn Store,
        repo: &'a str,
        pack_ids: &[String],
    ) -> Result<Odb<'a>, String> {
        use futures::future::try_join_all;
        let mut packs = Vec::with_capacity(pack_ids.len());
        for chunk in pack_ids.chunks(Self::INDEX_LOAD_BATCH) {
            let batch = try_join_all(chunk.iter().map(|id| {
                let id = id.clone();
                async move {
                    let key = index_key(repo, &id);
                    let index = if let Some(hit) = cached_index(&key) {
                        hit
                    } else {
                        let bytes = store
                            .get(&key)
                            .await
                            .map_err(|e| e.to_string())?
                            .ok_or_else(|| format!("missing pack index for {id}"))?;
                        let index = PackIndex::from_bytes(&bytes)?;
                        remember_index(repo, &id, &index);
                        index
                    };
                    Ok::<_, String>(PackHandle {
                        pack_id: id.clone(),
                        index,
                        reader: crate::storage::BlockReader::new(&pack_key(repo, &id)),
                    })
                }
            }))
            .await?;
            packs.extend(batch);
        }
        Ok(Odb {
            store,
            packs,
            cache: RefCell::new(ByteBudgetCache::new(CONTENT_CACHE_BUDGET)),
            tree_cache: RefCell::new(HashMap::new()),
        })
    }

    /// Append an already-built pack index without re-fetching it from R2.
    /// Used on the push path so we do not reload every prior pack's index
    /// just to include the pack we indexed moments ago.
    pub fn push_pack(&mut self, repo: &str, pack_id: String, index: PackIndex) {
        remember_index(repo, &pack_id, &index);
        self.packs.push(PackHandle {
            reader: crate::storage::BlockReader::new(&pack_key(repo, &pack_id)),
            pack_id,
            index,
        });
    }

    /// True if `oid` is present in any pack other than `pack_id`.
    pub fn contains_excluding(&self, oid: Oid, pack_id: &str) -> bool {
        for p in &self.packs {
            if p.pack_id == pack_id {
                continue;
            }
            if p.index.lookup(oid).is_some() {
                return true;
            }
        }
        false
    }

    /// Index for a pack already open in this odb (None if unknown).
    pub fn pack_index(&self, pack_id: &str) -> Option<&PackIndex> {
        self.packs
            .iter()
            .find(|p| p.pack_id == pack_id)
            .map(|p| &p.index)
    }

    /// Locate an oid: (pack_id, record).
    pub fn locate(&self, oid: Oid) -> Option<(&str, &EntryRecord)> {
        // Oldest pack first: Git objects are immutable by oid, and packs are
        // ordered chronologically so a pack can only delta against bases in
        // itself or earlier packs. Picking the earliest copy guarantees that
        // cross-pack REF_DELTA chains (and repack deduplication) are strictly
        // acyclic — a later thin pack re-encoding an existing object as a
        // REF_DELTA cannot shadow the earlier copy into a cycle.
        for p in &self.packs {
            if let Some(rec) = p.index.lookup(oid) {
                return Some((&p.pack_id, rec));
            }
        }
        None
    }

    pub fn contains(&self, oid: Oid) -> bool {
        self.locate(oid).is_some()
    }

    /// Final type and inflated size from the pack index, without reading
    /// content. Used by partial-clone filters (`blob:limit=…`) to decide
    /// omission without materializing the object.
    pub fn meta(&self, oid: Oid) -> Option<(ObjType, u64)> {
        self.locate(oid).map(|(_, rec)| (rec.final_type, rec.size))
    }

    /// All oids across all packs (deduplicated), for clone reachability.
    pub fn all_oids(&self) -> Vec<Oid> {
        let mut seen = std::collections::HashSet::new();
        let mut out = Vec::new();
        for p in self.packs.iter().rev() {
            for r in &p.index.records {
                if seen.insert(r.oid) {
                    out.push(r.oid);
                }
            }
        }
        out
    }

    /// Read an object's compressed payload verbatim (for pack-copy reuse),
    /// through the pack's block cache.
    async fn read_compressed(&self, pack_id: &str, rec: &EntryRecord) -> Result<Vec<u8>, String> {
        self.read_compressed_range(pack_id, rec, 0, rec.data_end - rec.data_start)
            .await
    }

    /// Read `len` bytes of an entry's compressed payload starting at
    /// `offset` (streamed pack emission copies huge payloads in pieces so
    /// they are never fully resident).
    pub async fn read_compressed_range(
        &self,
        pack_id: &str,
        rec: &EntryRecord,
        offset: u64,
        len: u64,
    ) -> Result<Vec<u8>, String> {
        let handle = self
            .packs
            .iter()
            .find(|p| p.pack_id == pack_id)
            .ok_or_else(|| format!("pack {pack_id} not open"))?;
        let start = rec.data_start + offset;
        let end = (start + len).min(rec.data_end);
        handle
            .reader
            .read(self.store, start, end)
            .await
            .map_err(|e| e.to_string())
    }

    /// Read and fully materialize an object.
    pub async fn read(&self, oid: Oid) -> Result<Option<(ObjType, Rc<Vec<u8>>)>, String> {
        if let Some(hit) = self.cache.borrow().get(&oid) {
            return Ok(Some(hit));
        }
        // Collect the delta chain (root last), then apply downward.
        let mut chain: Vec<(String, EntryRecord)> = Vec::new();
        let mut cursor = oid;
        let (ty, mut content) = loop {
            if let Some(hit) = self.cache.borrow().get(&cursor) {
                break hit;
            }
            let (pack_id, rec) = match self.locate(cursor) {
                Some((p, r)) => (p.to_string(), r.clone()),
                None => {
                    return if chain.is_empty() {
                        Ok(None)
                    } else {
                        Err(format!("dangling delta base {cursor}"))
                    }
                }
            };
            match rec.base_oid {
                None => {
                    let raw = self.read_compressed(&pack_id, &rec).await?;
                    let data = Rc::new(inflate(&raw, rec.size)?);
                    let ty = rec.final_type;
                    self.cache_put(cursor, ty, data.clone());
                    break (ty, data);
                }
                Some(base) => {
                    chain.push((pack_id, rec));
                    cursor = base;
                    if chain.len() > crate::pack::MAX_DELTA_CHAIN {
                        return Err("delta chain too long".into());
                    }
                }
            }
        };
        for (pack_id, rec) in chain.iter().rev() {
            let raw = self.read_compressed(pack_id, rec).await?;
            // rec.size is the *final* object size; the delta payload's own
            // inflated size is unknown here, so inflate without a hard check.
            let delta = inflate_unchecked(&raw)?;
            let applied = apply_delta(&content, &delta)?;
            content = Rc::new(applied);
            let key = rec.oid;
            self.cache_put(key, ty, content.clone());
        }
        Ok(Some((ty, content)))
    }

    /// Read an object, verifying the expected type.
    pub async fn read_typed(&self, oid: Oid, want: ObjType) -> Result<Rc<Vec<u8>>, String> {
        match self.read(oid).await? {
            Some((ty, data)) if ty == want => Ok(data),
            Some((ty, _)) => Err(format!(
                "object {oid} is a {}, expected {}",
                ty.name(),
                want.name()
            )),
            None => Err(format!("object {oid} not found")),
        }
    }

    pub async fn read_commit(&self, oid: Oid) -> Result<Commit, String> {
        let data = self.read_typed(oid, ObjType::Commit).await?;
        crate::object::parse_commit(&data)
    }

    pub async fn read_tree(&self, oid: Oid) -> Result<Rc<Vec<TreeEntry>>, String> {
        if let Some(hit) = self.tree_cache.borrow().get(&oid) {
            return Ok(hit.clone());
        }
        let data = self.read_typed(oid, ObjType::Tree).await?;
        let parsed = Rc::new(crate::object::parse_tree(&data)?);
        // Entry-count cap (not byte-budgeted like the content cache): parsed
        // trees are small, so a generous count bound keeps memory modest
        // while letting big tree walks stay fully cached.
        if self.tree_cache.borrow().len() > TREE_CACHE_MAX_ENTRIES {
            self.tree_cache.borrow_mut().clear();
        }
        self.tree_cache.borrow_mut().insert(oid, parsed.clone());
        Ok(parsed)
    }

    /// Peel an object to a commit: commits pass through, annotated tags are
    /// dereferenced (possibly repeatedly).
    pub async fn peel_to_commit(&self, oid: Oid) -> Result<Oid, String> {
        let mut cursor = oid;
        for _ in 0..16 {
            match self.read(cursor).await? {
                Some((ObjType::Commit, _)) => return Ok(cursor),
                Some((ObjType::Tag, data)) => {
                    let text = String::from_utf8_lossy(&data);
                    let target = text
                        .lines()
                        .find_map(|l| l.strip_prefix("object "))
                        .and_then(Oid::from_hex)
                        .ok_or("tag object missing target")?;
                    cursor = target;
                }
                Some((ty, _)) => return Err(format!("{oid} peels to a {}", ty.name())),
                None => return Err(format!("object {cursor} not found")),
            }
        }
        Err("tag chain too deep".into())
    }

    fn cache_put(&self, oid: Oid, ty: ObjType, content: Rc<Vec<u8>>) {
        self.cache.borrow_mut().put(oid, ty, content);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::object::hash_object;
    use crate::pack::write::test_support::build_pack;
    use crate::storage::MemStore;
    use crate::testutil::install_pack;
    use futures::executor::block_on;

    #[test]
    fn index_cache_replaces_on_reused_pack_id() {
        clear_index_cache_for_test();
        block_on(async {
            let store = MemStore::new();
            let a = build_pack(&[(ObjType::Blob, b"alpha".to_vec())]);
            let b = build_pack(&[(ObjType::Blob, b"beta".to_vec())]);
            let id_a = install_pack(&store, "r", &a).await;
            let idx_a =
                PackIndex::from_bytes(&store.get(&index_key("r", &id_a)).await.unwrap().unwrap())
                    .unwrap();
            // Poison: remember A's index under a shared key that B will reuse.
            let shared = "shared-id".to_string();
            remember_index("r", &shared, &idx_a);
            // Install B under that same pack id (overwrite store objects).
            store
                .put(&pack_key("r", &shared), b.to_vec())
                .await
                .unwrap();
            let mut s = crate::pack::PackScanner::new();
            s.feed(&b).unwrap();
            let scanned = s.finish().unwrap();
            let recs = crate::pack::index::resolve_pack(
                &store,
                &pack_key("r", &shared),
                &scanned,
                &crate::pack::index::NoExternalBases,
                None,
            )
            .await
            .unwrap();
            let idx_b = PackIndex::new(recs);
            store
                .put(&index_key("r", &shared), idx_b.to_bytes())
                .await
                .unwrap();
            // put() must replace the poisoned A entry with B.
            remember_index("r", &shared, &idx_b);
            let odb = Odb::open(&store, "r", &[shared]).await.unwrap();
            let alpha = hash_object(ObjType::Blob, b"alpha");
            let beta = hash_object(ObjType::Blob, b"beta");
            assert!(odb.contains(beta), "replaced cache must serve new pack");
            assert!(!odb.contains(alpha), "stale index must not linger");
        });
        clear_index_cache_for_test();
    }

    #[test]
    fn index_cache_skips_repeat_r2_gets() {
        clear_index_cache_for_test();
        block_on(async {
            let store = MemStore::new();
            let pack = build_pack(&[(ObjType::Blob, b"x".to_vec())]);
            let id = install_pack(&store, "r", &pack).await;
            store.reset_op_counts();
            let _ = Odb::open(&store, "r", std::slice::from_ref(&id))
                .await
                .unwrap();
            assert_eq!(store.op_counts().class_b, 1, "cold open");
            store.reset_op_counts();
            let _ = Odb::open(&store, "r", &[id]).await.unwrap();
            assert_eq!(
                store.op_counts().class_b,
                0,
                "warm open hits isolate index cache"
            );
        });
        clear_index_cache_for_test();
    }

    #[test]
    fn reads_across_multiple_packs() {
        block_on(async {
            let store = MemStore::new();
            let a = build_pack(&[(ObjType::Blob, b"alpha".to_vec())]);
            let b = build_pack(&[(ObjType::Blob, b"beta".to_vec())]);
            let ida = install_pack(&store, "r", &a).await;
            let idb = install_pack(&store, "r", &b).await;
            let odb = Odb::open(&store, "r", &[ida, idb]).await.unwrap();

            let alpha = hash_object(ObjType::Blob, b"alpha");
            let beta = hash_object(ObjType::Blob, b"beta");
            assert_eq!(*odb.read(alpha).await.unwrap().unwrap().1, b"alpha");
            assert_eq!(*odb.read(beta).await.unwrap().unwrap().1, b"beta");
            assert!(odb.read(Oid::ZERO).await.unwrap().is_none());
            assert_eq!(odb.all_oids().len(), 2);
        });
    }

    #[test]
    fn read_typed_rejects_type_mismatch() {
        block_on(async {
            let store = MemStore::new();
            let pack = build_pack(&[(ObjType::Blob, b"data".to_vec())]);
            let id = install_pack(&store, "r", &pack).await;
            let odb = Odb::open(&store, "r", &[id]).await.unwrap();
            let blob = hash_object(ObjType::Blob, b"data");

            assert_eq!(*odb.read_typed(blob, ObjType::Blob).await.unwrap(), b"data");
            let err = odb.read_typed(blob, ObjType::Commit).await.unwrap_err();
            assert!(err.contains("is a blob, expected commit"), "{err}");
            let err = odb.read_typed(Oid::ZERO, ObjType::Blob).await.unwrap_err();
            assert!(err.contains("not found"), "{err}");
        });
    }

    #[test]
    fn peel_to_commit_rejects_non_commit() {
        block_on(async {
            let store = MemStore::new();
            let pack = build_pack(&[(ObjType::Blob, b"data".to_vec())]);
            let id = install_pack(&store, "r", &pack).await;
            let odb = Odb::open(&store, "r", &[id]).await.unwrap();
            let blob = hash_object(ObjType::Blob, b"data");

            let err = odb.peel_to_commit(blob).await.unwrap_err();
            assert!(err.contains("peels to a blob"), "{err}");
            let err = odb.peel_to_commit(Oid::ZERO).await.unwrap_err();
            assert!(err.contains("not found"), "{err}");
        });
    }

    #[test]
    fn self_ref_delta_in_newer_pack_does_not_cycle() {
        use crate::pack::index::resolve_pack;
        use crate::pack::scan::PackScanner;
        use crate::pack::write::{deflate, PackWriter};
        block_on(async {
            let store = MemStore::new();
            let content = b"hello world\n";
            let oid = hash_object(ObjType::Blob, content);

            // Pack 1 has the full blob.
            let p1 = build_pack(&[(ObjType::Blob, content.to_vec())]);
            let id1 = install_pack(&store, "r", &p1).await;

            // Pack 2 re-encodes the same blob as a 0-diff copy REF_DELTA of itself.
            let delta = vec![
                content.len() as u8,
                content.len() as u8,
                0x80 | 0x10, // copy from offset 0, 1-byte size
                content.len() as u8,
            ];
            let mut pw = PackWriter::new(1);
            pw.add_ref_delta_precompressed(oid, delta.len() as u64, &deflate(&delta));
            let (p2, _) = pw.finish();

            let mut sc = PackScanner::new();
            sc.feed(&p2).unwrap();
            let scanned = sc.finish().unwrap();
            let id2 = hex::encode(scanned.checksum);
            let key2 = pack_key("r", &id2);
            store.put(&key2, p2.clone()).await.unwrap();

            struct SingleBase(Oid, Vec<u8>);
            #[async_trait::async_trait(?Send)]
            impl crate::pack::index::ExternalBases for SingleBase {
                async fn get_object(
                    &self,
                    want: Oid,
                ) -> Result<Option<(ObjType, Rc<Vec<u8>>)>, String> {
                    if want == self.0 {
                        Ok(Some((ObjType::Blob, Rc::new(self.1.clone()))))
                    } else {
                        Ok(None)
                    }
                }
            }
            let ext = SingleBase(oid, content.to_vec());
            let recs = resolve_pack(&store, &key2, &scanned, &ext, Some(&p2))
                .await
                .unwrap();
            let idx2 = PackIndex::new(recs);
            store
                .put(&index_key("r", &id2), idx2.to_bytes())
                .await
                .unwrap();

            let odb = Odb::open(&store, "r", &[id1, id2]).await.unwrap();
            let (ty, got) = odb.read(oid).await.unwrap().unwrap();
            assert_eq!(ty, ObjType::Blob);
            assert_eq!(*got, content);
        });
    }
}
