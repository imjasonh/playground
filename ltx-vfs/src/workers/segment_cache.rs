//! A Tier 2 segment cache in front of any [`AsyncObjectStore`].
//!
//! [`SegmentCacheStore`] answers `get_range` on an `.ltx` segment from a
//! [`RangeCache`], such as the Workers Cache API (`caches.default`), and fills
//! the cache on a miss. A segment's key is never reused and its bytes never
//! change, so the key and the range alone name the bytes. Refs, leases,
//! manifests, and `gc_lock.json` are `.json` objects, and every call on them
//! goes to the store.

use crate::store::AsyncObjectStore;
use crate::store::BoxFuture;
use crate::store::CasWriteOutcome;
use crate::store::ObjectMeta;
use crate::store::PutCondition;
use crate::store::StoreError;
use crate::store::StoredObjectOpt;

/// A cache of byte strings keyed by URL.
///
/// A cache may drop an entry at any time. An error makes the store read
/// through to object storage, so it never fails a read.
pub trait RangeCache {
    fn lookup<'a>(&'a self, url: &'a str) -> BoxFuture<'a, Result<Option<Vec<u8>>, StoreError>>;
    fn insert<'a>(&'a self, url: &'a str, bytes: Vec<u8>) -> BoxFuture<'a, Result<(), StoreError>>;
}

/// Reports whether `key` names an immutable segment that a cache may hold.
pub fn is_cacheable_segment(key: &str) -> bool {
    key.ends_with(".ltx")
}

/// Returns the synthetic URL that caches bytes `offset..offset + len` of the
/// object `key`. `base_url` is a URL without a query, such as
/// `https://ltx-cache.example.com/my-bucket`.
pub fn segment_cache_url(base_url: &str, key: &str, offset: u64, len: u64) -> String {
    let mut url = base_url.trim_end_matches('/').to_string();
    url.push('/');
    for b in key.bytes() {
        if b.is_ascii_alphanumeric() || b"-._~/".contains(&b) {
            url.push(char::from(b));
        } else {
            url.push_str(&format!("%{b:02X}"));
        }
    }
    url.push_str(&format!("?offset={offset}&len={len}"));
    url
}

/// An [`AsyncObjectStore`] that serves segment ranges from a [`RangeCache`].
pub struct SegmentCacheStore<S, C> {
    inner: S,
    cache: C,
    base_url: String,
}

impl<S: AsyncObjectStore, C: RangeCache> SegmentCacheStore<S, C> {
    /// Wraps `inner`. `base_url` keeps one bucket's entries apart from
    /// another's in a shared cache.
    pub fn new(inner: S, cache: C, base_url: impl Into<String>) -> Self {
        Self {
            inner,
            cache,
            base_url: base_url.into(),
        }
    }

    #[cfg(test)]
    pub(crate) fn cache(&self) -> &C {
        &self.cache
    }
}

impl<S: AsyncObjectStore, C: RangeCache> AsyncObjectStore for SegmentCacheStore<S, C> {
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
        if !is_cacheable_segment(key) || len == 0 {
            return self.inner.get_range(key, offset, len);
        }
        Box::pin(async move {
            let url = segment_cache_url(&self.base_url, key, offset, len);
            if let Ok(Some(bytes)) = self.cache.lookup(&url).await {
                return Ok(Some(bytes));
            }
            let fetched = self.inner.get_range(key, offset, len).await?;
            if let Some(bytes) = &fetched {
                let _ = self.cache.insert(&url, bytes.clone()).await;
            }
            Ok(fetched)
        })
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
        self.inner.delete(key)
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
    use std::cell::Cell;
    use std::cell::RefCell;
    use std::collections::BTreeMap;

    #[derive(Debug, Default)]
    pub(crate) struct MemRangeCache {
        pub(crate) entries: RefCell<BTreeMap<String, Vec<u8>>>,
        pub(crate) hits: Cell<u64>,
        pub(crate) fail: Cell<bool>,
    }

    impl RangeCache for MemRangeCache {
        fn lookup<'a>(
            &'a self,
            url: &'a str,
        ) -> BoxFuture<'a, Result<Option<Vec<u8>>, StoreError>> {
            let found = if self.fail.get() {
                Err(StoreError::Transient("cache down".into()))
            } else {
                Ok(self.entries.borrow().get(url).cloned())
            };
            if matches!(found, Ok(Some(_))) {
                self.hits.set(self.hits.get() + 1);
            }
            Box::pin(async move { found })
        }

        fn insert<'a>(
            &'a self,
            url: &'a str,
            bytes: Vec<u8>,
        ) -> BoxFuture<'a, Result<(), StoreError>> {
            let result = if self.fail.get() {
                Err(StoreError::Transient("cache down".into()))
            } else {
                self.entries.borrow_mut().insert(url.to_string(), bytes);
                Ok(())
            };
            Box::pin(async move { result })
        }
    }

    #[test]
    fn cache_urls_escape_keys_and_name_the_range() {
        assert_eq!(
            segment_cache_url(
                "https://c.example/b/",
                "db/main/l0/000000001-000000002-e1-snode a-1.ltx",
                4096,
                128
            ),
            "https://c.example/b/db/main/l0/000000001-000000002-e1-snode%20a-1.ltx?offset=4096&len=128"
        );
        assert!(is_cacheable_segment("db/main/l1/1-9-e2-t.ltx"));
        assert!(!is_cacheable_segment("db/refs/main.json"));
        assert!(!is_cacheable_segment("db/leases/main.json"));
        assert!(!is_cacheable_segment("db/gc_lock.json"));
        assert!(!is_cacheable_segment(
            "db/manifests/000000001-e1-t-main.json"
        ));
    }

    #[test]
    fn segment_ranges_come_from_the_cache_after_the_first_read() {
        let mem = MemObjectStore::new();
        let seg = "db/main/l0/1-1-e1-t.ltx";
        mem.put_conditional(seg, b"abcdefgh".to_vec(), PutCondition::Unconditional, 0)
            .unwrap();
        mem.put_conditional(
            "db/refs/main.json",
            b"{}".to_vec(),
            PutCondition::Unconditional,
            0,
        )
        .unwrap();
        let store = SegmentCacheStore::new(
            SyncAsAsyncStore(&mem),
            MemRangeCache::default(),
            "https://c/b",
        );

        let (gets_before, _) = mem.op_counts();
        for _ in 0..3 {
            assert_eq!(
                poll_immediate(store.get_range(seg, 2, 4)).unwrap(),
                Some(b"cdef".to_vec())
            );
        }
        assert_eq!(mem.op_counts().0 - gets_before, 1);
        assert_eq!(store.cache().hits.get(), 2);

        // A different range of the same segment is a different entry.
        assert_eq!(
            poll_immediate(store.get_range(seg, 0, 2)).unwrap(),
            Some(b"ab".to_vec())
        );
        assert_eq!(store.cache().entries.borrow().len(), 2);

        // Mutable objects always go to the store.
        for _ in 0..2 {
            poll_immediate(store.get_range("db/refs/main.json", 0, 2)).unwrap();
        }
        assert_eq!(store.cache().entries.borrow().len(), 2);
        assert_eq!(mem.op_counts().0 - gets_before, 4);
    }

    #[test]
    fn missing_segments_and_cache_failures_read_through() {
        let mem = MemObjectStore::new();
        let store = SegmentCacheStore::new(
            SyncAsAsyncStore(&mem),
            MemRangeCache::default(),
            "https://c/b",
        );
        assert_eq!(
            poll_immediate(store.get_range("db/x.ltx", 0, 4)).unwrap(),
            None
        );
        assert!(store.cache().entries.borrow().is_empty());

        mem.put_conditional("db/x.ltx", b"wxyz".to_vec(), PutCondition::Unconditional, 0)
            .unwrap();
        store.cache().fail.set(true);
        assert_eq!(
            poll_immediate(store.get_range("db/x.ltx", 0, 4)).unwrap(),
            Some(b"wxyz".to_vec())
        );
    }
}
