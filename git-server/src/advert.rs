//! Cache for the receive-pack ref advertisement, so a push's `info/refs` GET
//! can skip the repo's Durable Object.
//!
//! A cached advertisement can be stale, and the client's first command then
//! names an old value. The Durable Object still checks each ref's current
//! value when it applies the push, so a stale advertisement costs the client
//! a rejected update and never moves a ref it shouldn't. The cache's job is to
//! bound how stale: an entry is served only for [`ADVERT_TTL_MS`] after it was
//! stored.

use async_trait::async_trait;
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

/// How long a stored advertisement may be served, in milliseconds.
///
/// Within this window, a push can be rejected because another push moved its
/// ref after the advertisement was stored. Pushes after the window always see
/// the Durable Object's current refs.
pub const ADVERT_TTL_MS: i64 = 250;

/// Response header that records when an advertisement was stored, in epoch
/// milliseconds. The Cache API keeps entries for whole seconds at least, so
/// the TTL is enforced from this header rather than from the entry's age.
pub const STORED_AT_HEADER: &str = "x-advert-stored-at-ms";

/// Whether an advertisement stored at `stored_at_ms` may be served at
/// `now_ms`. An entry stored in the future, which happens when two isolates'
/// clocks disagree, is never served.
pub fn is_fresh(stored_at_ms: i64, now_ms: i64) -> bool {
    now_ms >= stored_at_ms && now_ms - stored_at_ms < ADVERT_TTL_MS
}

/// Stores receive-pack advertisements by repo name.
///
/// `now_ms` is the request's start time. [`AdvertCache::put`] stores the
/// advertisement with that time, so an entry's age is never understated.
#[async_trait(?Send)]
pub trait AdvertCache {
    /// The advertisement stored for `repo` if it is still fresh at `now_ms`.
    async fn get(&self, repo: &str, now_ms: i64) -> Option<Vec<u8>>;

    /// Store `advert` for `repo`. A failed store is not an error: the caller
    /// already has the advertisement and serves it either way.
    async fn put(&self, repo: &str, advert: &[u8], now_ms: i64);
}

/// A cache that never stores anything. Every GET loads the state.
pub struct NoAdvertCache;

#[async_trait(?Send)]
impl AdvertCache for NoAdvertCache {
    async fn get(&self, _repo: &str, _now_ms: i64) -> Option<Vec<u8>> {
        None
    }

    async fn put(&self, _repo: &str, _advert: &[u8], _now_ms: i64) {}
}

/// An in-memory cache, shared by clones. Tests and the uatu guest use it;
/// production uses [`EdgeAdvertCache`].
#[derive(Clone, Default)]
pub struct MemAdvertCache {
    inner: Arc<Mutex<MemInner>>,
}

#[derive(Default)]
struct MemInner {
    entries: BTreeMap<String, (i64, Vec<u8>)>,
    hits: u64,
}

impl MemAdvertCache {
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of [`AdvertCache::get`] calls that returned an advertisement.
    pub fn hits(&self) -> u64 {
        self.inner.lock().unwrap().hits
    }
}

#[async_trait(?Send)]
impl AdvertCache for MemAdvertCache {
    async fn get(&self, repo: &str, now_ms: i64) -> Option<Vec<u8>> {
        let mut inner = self.inner.lock().unwrap();
        let (stored_at, advert) = inner.entries.get(repo)?;
        if !is_fresh(*stored_at, now_ms) {
            return None;
        }
        let advert = advert.clone();
        inner.hits += 1;
        Some(advert)
    }

    async fn put(&self, repo: &str, advert: &[u8], now_ms: i64) {
        self.inner
            .lock()
            .unwrap()
            .entries
            .insert(repo.to_string(), (now_ms, advert.to_vec()));
    }
}

/// The Cloudflare Workers Cache API, per colo, keyed by the request's host and
/// repo. The host keeps two deployments from sharing an entry.
#[cfg(all(target_arch = "wasm32", feature = "worker"))]
pub struct EdgeAdvertCache {
    host: String,
}

#[cfg(all(target_arch = "wasm32", feature = "worker"))]
impl EdgeAdvertCache {
    pub fn new(host: &str) -> Self {
        Self {
            host: host.to_string(),
        }
    }

    fn key(&self, repo: &str) -> String {
        format!("https://{}/__advert/{repo}", self.host)
    }
}

#[cfg(all(target_arch = "wasm32", feature = "worker"))]
#[async_trait(?Send)]
impl AdvertCache for EdgeAdvertCache {
    async fn get(&self, repo: &str, now_ms: i64) -> Option<Vec<u8>> {
        let cache = worker::Cache::default();
        let mut hit = match cache.get(self.key(repo).as_str(), true).await {
            Ok(Some(response)) => response,
            Ok(None) => return None,
            Err(e) => {
                worker::console_error!("advert cache get {repo}: {e}");
                return None;
            }
        };
        let stored_at: i64 = hit
            .headers()
            .get(STORED_AT_HEADER)
            .ok()
            .flatten()?
            .parse()
            .ok()?;
        if !is_fresh(stored_at, now_ms) {
            return None;
        }
        hit.bytes().await.ok()
    }

    async fn put(&self, repo: &str, advert: &[u8], now_ms: i64) {
        let mut response = match worker::Response::from_bytes(advert.to_vec()) {
            Ok(r) => r,
            Err(e) => {
                worker::console_error!("advert cache put {repo}: {e}");
                return;
            }
        };
        let headers = response.headers_mut();
        let _ = headers.set(
            "content-type",
            "application/x-git-receive-pack-advertisement",
        );
        let _ = headers.set("cache-control", "max-age=1");
        let _ = headers.set(STORED_AT_HEADER, &now_ms.to_string());
        let cache = worker::Cache::default();
        if let Err(e) = cache.put(self.key(repo).as_str(), response).await {
            worker::console_error!("advert cache put {repo}: {e}");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use futures::executor::block_on;

    #[test]
    fn freshness_window_is_half_open_and_rejects_future_stores() {
        assert!(is_fresh(1_000, 1_000));
        assert!(is_fresh(1_000, 1_000 + ADVERT_TTL_MS - 1));
        assert!(!is_fresh(1_000, 1_000 + ADVERT_TTL_MS));
        assert!(!is_fresh(1_000, 999));
    }

    #[test]
    fn mem_cache_serves_a_fresh_entry_and_counts_the_hit() {
        let cache = MemAdvertCache::new();
        block_on(cache.put("r", b"advert", 1_000));
        assert_eq!(
            block_on(cache.get("r", 1_000 + ADVERT_TTL_MS - 1)),
            Some(b"advert".to_vec())
        );
        assert_eq!(cache.hits(), 1);
    }

    #[test]
    fn mem_cache_misses_after_the_ttl_and_for_other_repos() {
        let cache = MemAdvertCache::new();
        block_on(cache.put("r", b"advert", 1_000));
        assert_eq!(block_on(cache.get("r", 1_000 + ADVERT_TTL_MS)), None);
        assert_eq!(block_on(cache.get("other", 1_000)), None);
        assert_eq!(cache.hits(), 0);
    }

    #[test]
    fn mem_cache_put_replaces_the_entry() {
        let cache = MemAdvertCache::new();
        block_on(cache.put("r", b"old", 1_000));
        block_on(cache.put("r", b"new", 1_100));
        assert_eq!(block_on(cache.get("r", 1_100)), Some(b"new".to_vec()));
    }

    #[test]
    fn no_cache_never_hits() {
        block_on(NoAdvertCache.put("r", b"advert", 1_000));
        assert_eq!(block_on(NoAdvertCache.get("r", 1_000)), None);
    }
}
