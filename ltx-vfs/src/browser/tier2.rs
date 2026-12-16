//! A Tier 2 cache of segment byte ranges in front of an [`AsyncObjectStore`].
//!
//! [`Tier2Store`] serves `get_range` on `*.ltx` keys from a [`RangeCache`],
//! one cache entry per range, and fills the entry on a miss. Segments are
//! immutable and their keys are never reused, so the key and range name the
//! bytes for good. Every other key and call goes straight to the inner store.
//! The browser backend is [`crate::browser::opfs::OpfsRangeCache`].

use crate::store::AsyncObjectStore;
use crate::store::BoxFuture;
use crate::store::CasWriteOutcome;
use crate::store::ObjectMeta;
use crate::store::PutCondition;
use crate::store::StoreError;
use crate::store::StoredObjectOpt;
use serde::Serialize;
use std::collections::BTreeMap;
use std::collections::HashMap;
use std::sync::Mutex;

/// A flat namespace of named byte blobs.
pub trait RangeCache {
    /// Returns the blob `name`, or `None` if it doesn't exist.
    fn read<'a>(&'a self, name: &'a str) -> BoxFuture<'a, Result<Option<Vec<u8>>, StoreError>>;

    /// Creates or replaces the blob `name`. Readers see the old blob or the
    /// whole new one, never part of it.
    fn write<'a>(&'a self, name: &'a str, bytes: &'a [u8])
        -> BoxFuture<'a, Result<(), StoreError>>;

    /// Deletes the blob `name`. Deleting a missing blob succeeds.
    fn remove<'a>(&'a self, name: &'a str) -> BoxFuture<'a, Result<(), StoreError>>;

    /// Lists every blob's name and size.
    fn list(&self) -> BoxFuture<'_, Result<Vec<(String, u64)>, StoreError>>;
}

/// Longest entry name that [`entry_name`] produces. OPFS allows longer names,
/// but some file systems behind it don't.
pub const MAX_ENTRY_NAME_BYTES: usize = 200;

/// Returns the cache entry name for `len` bytes at `offset` in `key`, or
/// `None` when the name would be longer than [`MAX_ENTRY_NAME_BYTES`].
///
/// The name escapes `%`, `/`, and `\` in the key, so it holds no path
/// separator, and the range follows the last `@`.
pub fn entry_name(key: &str, offset: u64, len: u64) -> Option<String> {
    let name = format!("{}@{offset}-{len}", escape_key(key));
    (name.len() <= MAX_ENTRY_NAME_BYTES).then_some(name)
}

/// Parses an [`entry_name`] back into its key, offset, and length.
pub fn parse_entry_name(name: &str) -> Option<(String, u64, u64)> {
    let (escaped, range) = name.rsplit_once('@')?;
    let (offset, len) = range.split_once('-')?;
    let key = unescape_key(escaped)?;
    if escape_key(&key) != escaped {
        return None;
    }
    Some((key, offset.parse().ok()?, len.parse().ok()?))
}

fn escape_key(key: &str) -> String {
    key.replace('%', "%25")
        .replace('/', "%2F")
        .replace('\\', "%5C")
}

fn unescape_key(s: &str) -> Option<String> {
    let mut out = String::with_capacity(s.len());
    let mut rest = s;
    while let Some(i) = rest.find('%') {
        out.push_str(&rest[..i]);
        out.push(match rest.get(i + 1..i + 3)? {
            "25" => '%',
            "2F" => '/',
            "5C" => '\\',
            _ => return None,
        });
        rest = &rest[i + 3..];
    }
    out.push_str(rest);
    Some(out)
}

fn is_segment(key: &str) -> bool {
    key.ends_with(".ltx")
}

/// Counters that [`Tier2Store::stats`] reports.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct Tier2Stats {
    pub hits: u64,
    pub misses: u64,
    pub evictions: u64,
    pub write_errors: u64,
    pub entries: u64,
    pub bytes: u64,
    pub budget_bytes: u64,
}

#[derive(Default)]
struct Index {
    entries: HashMap<String, (u64, u64)>,
    by_use: BTreeMap<u64, String>,
    clock: u64,
    bytes: u64,
    stats: Tier2Stats,
}

impl Index {
    fn touch(&mut self, name: &str, size: u64) {
        self.clock += 1;
        if let Some((old_size, old_use)) = self.entries.insert(name.to_string(), (size, self.clock))
        {
            self.by_use.remove(&old_use);
            self.bytes -= old_size;
        }
        self.by_use.insert(self.clock, name.to_string());
        self.bytes += size;
    }

    fn forget(&mut self, name: &str) {
        if let Some((size, used)) = self.entries.remove(name) {
            self.by_use.remove(&used);
            self.bytes -= size;
        }
    }

    /// Removes least recently used entries from the index until `incoming`
    /// more bytes fit in `budget`, and returns their names.
    fn make_room(&mut self, incoming: u64, budget: u64) -> Vec<String> {
        let mut out = Vec::new();
        while self.bytes + incoming > budget {
            let Some((_, name)) = self.by_use.pop_first() else {
                break;
            };
            if let Some((size, _)) = self.entries.remove(&name) {
                self.bytes -= size;
            }
            self.stats.evictions += 1;
            out.push(name);
        }
        out
    }
}

/// An [`AsyncObjectStore`] that caches segment ranges in a [`RangeCache`] up
/// to a byte budget, evicting the least recently used ranges first.
///
/// The index of what the cache holds lives in memory and starts from
/// [`RangeCache::list`]. Another instance sharing the backend, such as another
/// tab, may add or remove entries behind this one's back: a range missing from
/// the index is still looked up in the cache before the inner store, and an
/// entry that vanished counts as a miss.
pub struct Tier2Store<S, C> {
    inner: S,
    cache: C,
    budget: u64,
    index: Mutex<Index>,
}

impl<S: AsyncObjectStore, C: RangeCache> Tier2Store<S, C> {
    /// Wraps `inner`, loading the index from `cache` and evicting entries past
    /// `budget_bytes`. Blobs whose names [`parse_entry_name`] rejects aren't
    /// touched.
    pub async fn open(inner: S, cache: C, budget_bytes: u64) -> Result<Self, StoreError> {
        let mut index = Index::default();
        let mut listed = cache.list().await?;
        listed.sort();
        for (name, size) in listed {
            if parse_entry_name(&name).is_some_and(|(_, _, len)| size <= len) {
                index.touch(&name, size);
            }
        }
        for name in index.make_room(0, budget_bytes) {
            if cache.remove(&name).await.is_err() {
                index.stats.write_errors += 1;
            }
        }
        index.stats.budget_bytes = budget_bytes;
        Ok(Self {
            inner,
            cache,
            budget: budget_bytes,
            index: Mutex::new(index),
        })
    }

    fn index(&self) -> std::sync::MutexGuard<'_, Index> {
        self.index.lock().expect("Tier2Store index mutex")
    }

    /// Returns the cache counters and current size.
    pub fn stats(&self) -> Tier2Stats {
        let idx = self.index();
        Tier2Stats {
            entries: idx.entries.len() as u64,
            bytes: idx.bytes,
            ..idx.stats.clone()
        }
    }

    async fn cached_range(
        &self,
        key: &str,
        offset: u64,
        len: u64,
    ) -> Result<Option<Vec<u8>>, StoreError> {
        let Some(name) = entry_name(key, offset, len) else {
            return self.inner.get_range(key, offset, len).await;
        };
        // A failed cache read is a miss, not an error: the inner store still
        // has the bytes.
        if let Ok(Some(bytes)) = self.cache.read(&name).await {
            if !bytes.is_empty() && bytes.len() as u64 <= len {
                let mut idx = self.index();
                idx.stats.hits += 1;
                idx.touch(&name, bytes.len() as u64);
                return Ok(Some(bytes));
            }
        }
        self.index().forget(&name);

        let fetched = self.inner.get_range(key, offset, len).await?;
        self.index().stats.misses += 1;
        let Some(bytes) = fetched else {
            return Ok(None);
        };
        let size = bytes.len() as u64;
        if size == 0 || size > self.budget {
            return Ok(Some(bytes));
        }
        let evicted = {
            let mut idx = self.index();
            let evicted = idx.make_room(size, self.budget);
            idx.touch(&name, size);
            evicted
        };
        let mut failed = false;
        for victim in &evicted {
            failed |= self.cache.remove(victim).await.is_err();
        }
        if self.cache.write(&name, &bytes).await.is_err() {
            self.index().forget(&name);
            failed = true;
        }
        if failed {
            self.index().stats.write_errors += 1;
        }
        Ok(Some(bytes))
    }

    async fn forget_segment(&self, key: &str) {
        let names: Vec<String> = {
            let mut idx = self.index();
            let names: Vec<String> = idx
                .entries
                .keys()
                .filter(|n| parse_entry_name(n).is_some_and(|(k, _, _)| k == key))
                .cloned()
                .collect();
            for n in &names {
                idx.forget(n);
            }
            names
        };
        for n in names {
            if self.cache.remove(&n).await.is_err() {
                self.index().stats.write_errors += 1;
            }
        }
    }
}

impl<S: AsyncObjectStore, C: RangeCache> AsyncObjectStore for Tier2Store<S, C> {
    fn get_with_meta<'a>(
        &'a self,
        key: &'a str,
    ) -> BoxFuture<'a, Result<StoredObjectOpt, StoreError>> {
        self.inner.get_with_meta(key)
    }

    fn get_range<'a>(
        &'a self,
        key: &'a str,
        offset: u64,
        len: u64,
    ) -> BoxFuture<'a, Result<Option<Vec<u8>>, StoreError>> {
        if !is_segment(key) || len == 0 {
            return self.inner.get_range(key, offset, len);
        }
        Box::pin(self.cached_range(key, offset, len))
    }

    fn head<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<Option<ObjectMeta>, StoreError>> {
        self.inner.head(key)
    }

    fn put_conditional<'a>(
        &'a self,
        key: &'a str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> BoxFuture<'a, Result<CasWriteOutcome, StoreError>> {
        self.inner.put_conditional(key, data, condition, now_ms)
    }

    fn delete<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<(), StoreError>> {
        Box::pin(async move {
            self.inner.delete(key).await?;
            if is_segment(key) {
                self.forget_segment(key).await;
            }
            Ok(())
        })
    }

    fn list_prefix<'a>(
        &'a self,
        prefix: &'a str,
    ) -> BoxFuture<'a, Result<Vec<ObjectMeta>, StoreError>> {
        self.inner.list_prefix(prefix)
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::store::poll_immediate;
    use crate::store::MemObjectStore;
    use crate::store::SyncAsAsyncStore;
    use crate::store::SyncObjectStore;
    use std::sync::Arc;

    /// A [`RangeCache`] in memory. Clones share their blobs.
    #[derive(Debug, Default, Clone)]
    pub(crate) struct MemRangeCache {
        blobs: Arc<Mutex<BTreeMap<String, Vec<u8>>>>,
    }

    impl MemRangeCache {
        fn blobs(&self) -> std::sync::MutexGuard<'_, BTreeMap<String, Vec<u8>>> {
            self.blobs.lock().expect("MemRangeCache mutex")
        }
    }

    impl RangeCache for MemRangeCache {
        fn read<'a>(&'a self, name: &'a str) -> BoxFuture<'a, Result<Option<Vec<u8>>, StoreError>> {
            Box::pin(async move { Ok(self.blobs().get(name).cloned()) })
        }

        fn write<'a>(
            &'a self,
            name: &'a str,
            bytes: &'a [u8],
        ) -> BoxFuture<'a, Result<(), StoreError>> {
            Box::pin(async move {
                self.blobs().insert(name.to_string(), bytes.to_vec());
                Ok(())
            })
        }

        fn remove<'a>(&'a self, name: &'a str) -> BoxFuture<'a, Result<(), StoreError>> {
            Box::pin(async move {
                self.blobs().remove(name);
                Ok(())
            })
        }

        fn list(&self) -> BoxFuture<'_, Result<Vec<(String, u64)>, StoreError>> {
            Box::pin(async move {
                Ok(self
                    .blobs()
                    .iter()
                    .map(|(k, v)| (k.clone(), v.len() as u64))
                    .collect())
            })
        }
    }

    fn seeded() -> MemObjectStore {
        let mem = MemObjectStore::new();
        let seg: Vec<u8> = (0..=255).collect();
        mem.put_conditional(
            "db/main/l0/1-1-e1-t.ltx",
            seg,
            PutCondition::Unconditional,
            0,
        )
        .unwrap();
        mem.put_conditional(
            "db/refs/main.json",
            b"{}".to_vec(),
            PutCondition::Unconditional,
            0,
        )
        .unwrap();
        mem
    }

    #[test]
    fn entry_names_round_trip_and_hold_no_separators() {
        let name = entry_name("db/a%b\\c/l0/x.ltx", 4096, 512).unwrap();
        assert_eq!(name, "db%2Fa%25b%5Cc%2Fl0%2Fx.ltx@4096-512");
        assert!(!name.contains('/') && !name.contains('\\'));
        assert_eq!(
            parse_entry_name(&name),
            Some(("db/a%b\\c/l0/x.ltx".to_string(), 4096, 512))
        );
        assert_eq!(parse_entry_name("x.ltx"), None);
        assert_eq!(parse_entry_name("a%2Gb@1-2"), None);
        assert_eq!(parse_entry_name("a/b@1-2"), None);
        assert_eq!(entry_name(&"k".repeat(MAX_ENTRY_NAME_BYTES), 0, 1), None);
    }

    #[test]
    fn serves_segment_ranges_from_the_cache_after_a_miss() {
        let mem = seeded();
        let cache = MemRangeCache::default();
        let inner = SyncAsAsyncStore(&mem);
        let store = poll_immediate(Tier2Store::open(inner, cache.clone(), 1 << 20)).unwrap();
        let key = "db/main/l0/1-1-e1-t.ltx";

        let first = poll_immediate(store.get_range(key, 10, 4))
            .unwrap()
            .unwrap();
        assert_eq!(first, vec![10, 11, 12, 13]);
        let gets_after_miss = mem.op_counts().0;
        let again = poll_immediate(store.get_range(key, 10, 4))
            .unwrap()
            .unwrap();
        assert_eq!(again, first);
        assert_eq!(mem.op_counts().0, gets_after_miss);

        let tail = poll_immediate(store.get_range(key, 250, 100))
            .unwrap()
            .unwrap();
        assert_eq!(tail.len(), 6);
        assert_eq!(
            poll_immediate(store.get_range(key, 250, 100))
                .unwrap()
                .unwrap(),
            tail
        );

        let stats = store.stats();
        assert_eq!((stats.hits, stats.misses, stats.entries), (2, 2, 2));
        assert_eq!(stats.bytes, 10);
        assert_eq!(cache.blobs().len(), 2);
    }

    #[test]
    fn never_caches_mutable_or_missing_objects() {
        let mem = seeded();
        let cache = MemRangeCache::default();
        let store = poll_immediate(Tier2Store::open(
            SyncAsAsyncStore(&mem),
            cache.clone(),
            1 << 20,
        ))
        .unwrap();
        poll_immediate(store.get_range("db/refs/main.json", 0, 2)).unwrap();
        assert_eq!(
            poll_immediate(store.get_range("db/gone.ltx", 0, 2)).unwrap(),
            None
        );
        assert!(cache.blobs().is_empty());
        assert_eq!(store.stats().misses, 1);
    }

    #[test]
    fn evicts_least_recently_used_ranges_to_fit_the_budget() {
        let mem = seeded();
        let cache = MemRangeCache::default();
        let store =
            poll_immediate(Tier2Store::open(SyncAsAsyncStore(&mem), cache.clone(), 100)).unwrap();
        let key = "db/main/l0/1-1-e1-t.ltx";
        for offset in [0, 40, 80] {
            poll_immediate(store.get_range(key, offset, 40)).unwrap();
        }
        // 120 bytes don't fit in 100, so the range at 0 went first.
        assert!(!cache.blobs().contains_key(&entry_name(key, 0, 40).unwrap()));
        poll_immediate(store.get_range(key, 40, 40)).unwrap();
        poll_immediate(store.get_range(key, 120, 40)).unwrap();
        let blobs = cache.blobs();
        assert!(blobs.contains_key(&entry_name(key, 40, 40).unwrap()));
        assert!(!blobs.contains_key(&entry_name(key, 80, 40).unwrap()));
        drop(blobs);
        let stats = store.stats();
        assert_eq!((stats.evictions, stats.entries, stats.bytes), (2, 2, 80));

        // A range bigger than the whole budget passes through uncached.
        poll_immediate(store.get_range(key, 0, 200)).unwrap();
        assert_eq!(store.stats().entries, 2);
    }

    #[test]
    fn reopening_loads_the_index_and_trims_to_a_smaller_budget() {
        let mem = seeded();
        let cache = MemRangeCache::default();
        let key = "db/main/l0/1-1-e1-t.ltx";
        {
            let store = poll_immediate(Tier2Store::open(
                SyncAsAsyncStore(&mem),
                cache.clone(),
                1000,
            ))
            .unwrap();
            for offset in [0, 50, 100] {
                poll_immediate(store.get_range(key, offset, 50)).unwrap();
            }
        }
        poll_immediate(cache.write("not-an-entry", b"keep me")).unwrap();
        let store =
            poll_immediate(Tier2Store::open(SyncAsAsyncStore(&mem), cache.clone(), 100)).unwrap();
        assert_eq!(store.stats().entries, 2);
        assert!(cache.blobs().contains_key("not-an-entry"));
        // The index starts in name order, so "@0-50" was the oldest entry.
        assert!(!cache.blobs().contains_key(&entry_name(key, 0, 50).unwrap()));
        let gets = mem.op_counts().0;
        poll_immediate(store.get_range(key, 50, 50)).unwrap();
        poll_immediate(store.get_range(key, 100, 50)).unwrap();
        assert_eq!(mem.op_counts().0, gets);
        assert_eq!(store.stats().hits, 2);
    }

    #[test]
    fn picks_up_entries_another_instance_wrote_and_survives_lost_ones() {
        let mem = seeded();
        let cache = MemRangeCache::default();
        let key = "db/main/l0/1-1-e1-t.ltx";
        let a = poll_immediate(Tier2Store::open(
            SyncAsAsyncStore(&mem),
            cache.clone(),
            1000,
        ))
        .unwrap();
        let b = poll_immediate(Tier2Store::open(
            SyncAsAsyncStore(&mem),
            cache.clone(),
            1000,
        ))
        .unwrap();
        poll_immediate(a.get_range(key, 0, 8)).unwrap();
        let gets = mem.op_counts().0;
        poll_immediate(b.get_range(key, 0, 8)).unwrap();
        assert_eq!(mem.op_counts().0, gets);
        assert_eq!(b.stats().hits, 1);

        poll_immediate(cache.remove(&entry_name(key, 0, 8).unwrap())).unwrap();
        assert_eq!(
            poll_immediate(a.get_range(key, 0, 8)).unwrap().unwrap(),
            (0..8).collect::<Vec<u8>>()
        );
        assert_eq!(a.stats().misses, 2);
    }

    #[test]
    fn deleting_a_segment_drops_its_ranges() {
        let mem = seeded();
        let cache = MemRangeCache::default();
        let store = poll_immediate(Tier2Store::open(
            SyncAsAsyncStore(&mem),
            cache.clone(),
            1000,
        ))
        .unwrap();
        let key = "db/main/l0/1-1-e1-t.ltx";
        poll_immediate(store.get_range(key, 0, 8)).unwrap();
        poll_immediate(store.get_range(key, 8, 8)).unwrap();
        poll_immediate(store.delete(key)).unwrap();
        assert!(cache.blobs().is_empty());
        assert_eq!(store.stats().entries, 0);
        assert_eq!(poll_immediate(store.get_range(key, 0, 8)).unwrap(), None);
    }

    /// A cache whose writes and removes fail, like OPFS over its quota.
    struct ReadOnly<C>(C);

    impl<C: RangeCache> RangeCache for ReadOnly<C> {
        fn read<'a>(&'a self, name: &'a str) -> BoxFuture<'a, Result<Option<Vec<u8>>, StoreError>> {
            self.0.read(name)
        }

        fn write<'a>(&'a self, _: &'a str, _: &'a [u8]) -> BoxFuture<'a, Result<(), StoreError>> {
            Box::pin(async { Err(StoreError::Transient("quota exceeded".to_string())) })
        }

        fn remove<'a>(&'a self, _: &'a str) -> BoxFuture<'a, Result<(), StoreError>> {
            Box::pin(async { Err(StoreError::Transient("locked".to_string())) })
        }

        fn list(&self) -> BoxFuture<'_, Result<Vec<(String, u64)>, StoreError>> {
            self.0.list()
        }
    }

    #[test]
    fn a_failed_cache_write_still_returns_the_bytes() {
        let mem = seeded();
        let cache = ReadOnly(MemRangeCache::default());
        let store = poll_immediate(Tier2Store::open(SyncAsAsyncStore(&mem), cache, 1000)).unwrap();
        let key = "db/main/l0/1-1-e1-t.ltx";
        assert_eq!(
            poll_immediate(store.get_range(key, 1, 2)).unwrap(),
            Some(vec![1, 2])
        );
        let stats = store.stats();
        assert_eq!((stats.write_errors, stats.entries, stats.bytes), (1, 0, 0));
    }

    #[test]
    fn opening_survives_entries_it_cannot_evict() {
        let mem = seeded();
        let cache = MemRangeCache::default();
        let key = "db/main/l0/1-1-e1-t.ltx";
        {
            let store = poll_immediate(Tier2Store::open(
                SyncAsAsyncStore(&mem),
                cache.clone(),
                1000,
            ))
            .unwrap();
            for offset in [0, 50, 100] {
                poll_immediate(store.get_range(key, offset, 50)).unwrap();
            }
        }
        let store = poll_immediate(Tier2Store::open(
            SyncAsAsyncStore(&mem),
            ReadOnly(cache.clone()),
            100,
        ))
        .unwrap();
        let stats = store.stats();
        assert_eq!(
            (stats.evictions, stats.write_errors, stats.entries),
            (1, 1, 2)
        );
    }
}
