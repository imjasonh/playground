//! Sans-I/O object storage abstraction (`AsyncObjectStore` and `SyncObjectStore`),
//! conditional ETag CAS semantics, in-memory test bucket, and native filesystem bucket.

use serde::Deserialize;
use serde::Serialize;
use std::collections::BTreeMap;
use std::fmt;
use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use std::sync::Mutex;
use std::task::Context;
use std::task::Poll;
use std::task::RawWaker;
use std::task::RawWakerVTable;
use std::task::Waker;

/// Precondition for conditional object writes (`If-None-Match: *` or `If-Match: <etag>`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PutCondition {
    Unconditional,
    IfNoneMatchStar,
    IfMatch(String),
}

/// Stored object metadata returned by `GET`, `HEAD`, `PUT`, and `LIST`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObjectMeta {
    pub key: String,
    pub etag: String,
    pub size: u64,
    pub last_modified_ms: i64,
}

/// Result of a conditional `PUT` that reached the object store.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CasWriteOutcome {
    Committed(ObjectMeta),
    PreconditionFailed { current_etag: Option<String> },
}

/// Object-store operation errors.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum StoreError {
    Transient(String),
    Permanent(String),
}

impl fmt::Display for StoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Transient(msg) => write!(f, "transient object-store error: {msg}"),
            Self::Permanent(msg) => write!(f, "permanent object-store error: {msg}"),
        }
    }
}

impl std::error::Error for StoreError {}

pub type BoxFuture<'a, T> = Pin<Box<dyn Future<Output = T> + 'a>>;
pub type StoredObjectOpt = Option<(Vec<u8>, ObjectMeta)>;

/// Async object-store driver interface implemented by Uatu poll guests (and
/// future Cloudflare Workers R2 / S3 / Browser `fetch()` adapters).
pub trait AsyncObjectStore {
    fn get_with_meta<'a>(
        &'a self,
        key: &'a str,
    ) -> BoxFuture<'a, Result<StoredObjectOpt, StoreError>>;

    fn get_range<'a>(
        &'a self,
        key: &'a str,
        offset: u64,
        len: u64,
    ) -> BoxFuture<'a, Result<Option<Vec<u8>>, StoreError>>;

    fn head<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<Option<ObjectMeta>, StoreError>>;

    fn put_conditional<'a>(
        &'a self,
        key: &'a str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> BoxFuture<'a, Result<CasWriteOutcome, StoreError>>;

    fn delete<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<(), StoreError>>;

    fn list_prefix<'a>(
        &'a self,
        prefix: &'a str,
    ) -> BoxFuture<'a, Result<Vec<ObjectMeta>, StoreError>>;
}

/// Synchronous object-store interface used by native unit tests, the CLI, and
/// the loadable SQLite extension (`libltx_vfs`).
pub trait SyncObjectStore: Send + Sync {
    fn get_with_meta(&self, key: &str) -> Result<StoredObjectOpt, StoreError>;
    fn get_range(&self, key: &str, offset: u64, len: u64) -> Result<Option<Vec<u8>>, StoreError>;
    fn head(&self, key: &str) -> Result<Option<ObjectMeta>, StoreError>;
    fn put_conditional(
        &self,
        key: &str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> Result<CasWriteOutcome, StoreError>;
    fn delete(&self, key: &str) -> Result<(), StoreError>;
    fn list_prefix(&self, prefix: &str) -> Result<Vec<ObjectMeta>, StoreError>;
}

/// Wraps any [`SyncObjectStore`] as an [`AsyncObjectStore`] whose futures resolve immediately.
pub struct SyncAsAsyncStore<'a, S: SyncObjectStore + ?Sized>(pub &'a S);

impl<S: SyncObjectStore + ?Sized> AsyncObjectStore for SyncAsAsyncStore<'_, S> {
    fn get_with_meta<'a>(
        &'a self,
        key: &'a str,
    ) -> BoxFuture<'a, Result<StoredObjectOpt, StoreError>> {
        Box::pin(async move { self.0.get_with_meta(key) })
    }

    fn get_range<'a>(
        &'a self,
        key: &'a str,
        offset: u64,
        len: u64,
    ) -> BoxFuture<'a, Result<Option<Vec<u8>>, StoreError>> {
        Box::pin(async move { self.0.get_range(key, offset, len) })
    }

    fn head<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<Option<ObjectMeta>, StoreError>> {
        Box::pin(async move { self.0.head(key) })
    }

    fn put_conditional<'a>(
        &'a self,
        key: &'a str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> BoxFuture<'a, Result<CasWriteOutcome, StoreError>> {
        Box::pin(async move { self.0.put_conditional(key, data, condition, now_ms) })
    }

    fn delete<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<(), StoreError>> {
        Box::pin(async move { self.0.delete(key) })
    }

    fn list_prefix<'a>(
        &'a self,
        prefix: &'a str,
    ) -> BoxFuture<'a, Result<Vec<ObjectMeta>, StoreError>> {
        Box::pin(async move { self.0.list_prefix(prefix) })
    }
}

/// Evaluates an immediate Sans-I/O future backed by [`SyncAsAsyncStore`].
pub fn poll_immediate<F: Future>(fut: F) -> F::Output {
    fn noop_raw_waker() -> RawWaker {
        fn clone(_: *const ()) -> RawWaker {
            noop_raw_waker()
        }
        fn noop(_: *const ()) {}
        const VTABLE: RawWakerVTable = RawWakerVTable::new(clone, noop, noop, noop);
        RawWaker::new(std::ptr::null(), &VTABLE)
    }
    // SAFETY: No-op waker functions dereference nothing.
    let waker = unsafe { Waker::from_raw(noop_raw_waker()) };
    let mut cx = Context::from_waker(&waker);
    let mut pinned = Box::pin(fut);
    match pinned.as_mut().poll(&mut cx) {
        Poll::Ready(val) => val,
        Poll::Pending => panic!("SyncAsAsyncStore future returned Poll::Pending"),
    }
}

#[derive(Debug, Clone)]
struct MemEntry {
    bytes: Vec<u8>,
    meta: ObjectMeta,
}

#[derive(Debug, Default)]
struct MemInner {
    next_etag: u64,
    entries: BTreeMap<String, MemEntry>,
    gets: u64,
    puts: u64,
}

/// Thread-safe in-memory object store supporting ETag CAS and byte-range reads.
#[derive(Debug, Clone, Default)]
pub struct MemObjectStore {
    inner: Arc<Mutex<MemInner>>,
}

impl MemObjectStore {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn op_counts(&self) -> (u64, u64) {
        let g = self.inner.lock().expect("MemObjectStore mutex");
        (g.gets, g.puts)
    }

    pub fn keys(&self) -> Vec<String> {
        let g = self.inner.lock().expect("MemObjectStore mutex");
        g.entries.keys().cloned().collect()
    }
}

impl SyncObjectStore for MemObjectStore {
    fn get_with_meta(&self, key: &str) -> Result<Option<(Vec<u8>, ObjectMeta)>, StoreError> {
        let mut g = self.inner.lock().expect("MemObjectStore mutex");
        g.gets += 1;
        Ok(g.entries
            .get(key)
            .map(|e| (e.bytes.clone(), e.meta.clone())))
    }

    fn get_range(&self, key: &str, offset: u64, len: u64) -> Result<Option<Vec<u8>>, StoreError> {
        let mut g = self.inner.lock().expect("MemObjectStore mutex");
        g.gets += 1;
        let Some(entry) = g.entries.get(key) else {
            return Ok(None);
        };
        let start = (offset as usize).min(entry.bytes.len());
        let end = start.saturating_add(len as usize).min(entry.bytes.len());
        Ok(Some(entry.bytes[start..end].to_vec()))
    }

    fn head(&self, key: &str) -> Result<Option<ObjectMeta>, StoreError> {
        let g = self.inner.lock().expect("MemObjectStore mutex");
        Ok(g.entries.get(key).map(|e| e.meta.clone()))
    }

    fn put_conditional(
        &self,
        key: &str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> Result<CasWriteOutcome, StoreError> {
        let mut g = self.inner.lock().expect("MemObjectStore mutex");
        let cur_etag = g.entries.get(key).map(|e| e.meta.etag.clone());
        let ok = match &condition {
            PutCondition::Unconditional => true,
            PutCondition::IfNoneMatchStar => cur_etag.is_none(),
            PutCondition::IfMatch(exp) => cur_etag.as_deref() == Some(exp.as_str()),
        };
        if !ok {
            return Ok(CasWriteOutcome::PreconditionFailed {
                current_etag: cur_etag,
            });
        }
        g.puts += 1;
        g.next_etag += 1;
        let etag = format!("etag-{}", g.next_etag);
        let meta = ObjectMeta {
            key: key.to_string(),
            etag,
            size: data.len() as u64,
            last_modified_ms: now_ms,
        };
        g.entries.insert(
            key.to_string(),
            MemEntry {
                bytes: data,
                meta: meta.clone(),
            },
        );
        Ok(CasWriteOutcome::Committed(meta))
    }

    fn delete(&self, key: &str) -> Result<(), StoreError> {
        let mut g = self.inner.lock().expect("MemObjectStore mutex");
        g.entries.remove(key);
        Ok(())
    }

    fn list_prefix(&self, prefix: &str) -> Result<Vec<ObjectMeta>, StoreError> {
        let g = self.inner.lock().expect("MemObjectStore mutex");
        Ok(g.entries
            .iter()
            .filter(|(k, _)| k.starts_with(prefix))
            .map(|(_, e)| e.meta.clone())
            .collect())
    }
}

/// Directory-backed object store for the native CLI and loadable SQLite extension.
#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Clone)]
pub struct FsObjectStore {
    root: std::path::PathBuf,
    lock: Arc<Mutex<u64>>,
}

#[cfg(not(target_arch = "wasm32"))]
impl FsObjectStore {
    pub fn new(root: impl Into<std::path::PathBuf>) -> Result<Self, StoreError> {
        let root = root.into();
        std::fs::create_dir_all(&root).map_err(|e| StoreError::Permanent(e.to_string()))?;
        Ok(Self {
            root,
            lock: Arc::new(Mutex::new(0)),
        })
    }

    fn data_path(&self, key: &str) -> Result<std::path::PathBuf, StoreError> {
        if key.contains("..") || key.starts_with('/') {
            return Err(StoreError::Permanent(format!("invalid object key '{key}'")));
        }
        Ok(self.root.join(key))
    }

    fn meta_path(data_path: &std::path::Path) -> std::path::PathBuf {
        let mut os = data_path.as_os_str().to_os_string();
        os.push(".ltxmeta");
        std::path::PathBuf::from(os)
    }

    fn read_meta(&self, key: &str, data_path: &std::path::Path) -> Option<ObjectMeta> {
        if !data_path.is_file() {
            return None;
        }
        let meta_file = Self::meta_path(data_path);
        if let Ok(raw) = std::fs::read(&meta_file) {
            if let Ok(parsed) = serde_json::from_slice::<ObjectMeta>(&raw) {
                return Some(parsed);
            }
        }
        let md = std::fs::metadata(data_path).ok()?;
        Some(ObjectMeta {
            key: key.to_string(),
            etag: format!("fs-{}", md.len()),
            size: md.len(),
            last_modified_ms: 0,
        })
    }
}

#[cfg(not(target_arch = "wasm32"))]
impl SyncObjectStore for FsObjectStore {
    fn get_with_meta(&self, key: &str) -> Result<Option<(Vec<u8>, ObjectMeta)>, StoreError> {
        let _g = self.lock.lock().expect("FsObjectStore mutex");
        let path = self.data_path(key)?;
        let Some(meta) = self.read_meta(key, &path) else {
            return Ok(None);
        };
        let bytes = std::fs::read(&path).map_err(|e| StoreError::Transient(e.to_string()))?;
        Ok(Some((bytes, meta)))
    }

    fn get_range(&self, key: &str, offset: u64, len: u64) -> Result<Option<Vec<u8>>, StoreError> {
        use std::io::Read;
        use std::io::Seek;
        use std::io::SeekFrom;
        let _g = self.lock.lock().expect("FsObjectStore mutex");
        let path = self.data_path(key)?;
        if !path.is_file() {
            return Ok(None);
        }
        let mut f = std::fs::File::open(&path).map_err(|e| StoreError::Transient(e.to_string()))?;
        let size = f
            .metadata()
            .map_err(|e| StoreError::Transient(e.to_string()))?
            .len();
        if offset >= size {
            return Ok(Some(Vec::new()));
        }
        let to_read = len.min(size - offset) as usize;
        f.seek(SeekFrom::Start(offset))
            .map_err(|e| StoreError::Transient(e.to_string()))?;
        let mut buf = vec![0u8; to_read];
        f.read_exact(&mut buf)
            .map_err(|e| StoreError::Transient(e.to_string()))?;
        Ok(Some(buf))
    }

    fn head(&self, key: &str) -> Result<Option<ObjectMeta>, StoreError> {
        let _g = self.lock.lock().expect("FsObjectStore mutex");
        let path = self.data_path(key)?;
        Ok(self.read_meta(key, &path))
    }

    fn put_conditional(
        &self,
        key: &str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> Result<CasWriteOutcome, StoreError> {
        let mut seq = self.lock.lock().expect("FsObjectStore mutex");
        let path = self.data_path(key)?;
        let cur_meta = self.read_meta(key, &path);
        let cur_etag = cur_meta.map(|m| m.etag);
        let matches = match &condition {
            PutCondition::Unconditional => true,
            PutCondition::IfNoneMatchStar => cur_etag.is_none(),
            PutCondition::IfMatch(exp) => cur_etag.as_deref() == Some(exp.as_str()),
        };
        if !matches {
            return Ok(CasWriteOutcome::PreconditionFailed {
                current_etag: cur_etag,
            });
        }
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).map_err(|e| StoreError::Permanent(e.to_string()))?;
        }
        *seq += 1;
        let etag = format!("fsetag-{}-{now_ms}-{}", *seq, crate::ltx::crc64(&data));
        let meta = ObjectMeta {
            key: key.to_string(),
            etag,
            size: data.len() as u64,
            last_modified_ms: now_ms,
        };
        let tmp_data = path.with_extension(format!("tmp-{}", *seq));
        std::fs::write(&tmp_data, &data).map_err(|e| StoreError::Transient(e.to_string()))?;
        std::fs::rename(&tmp_data, &path).map_err(|e| StoreError::Transient(e.to_string()))?;

        let meta_path = Self::meta_path(&path);
        let meta_bytes =
            serde_json::to_vec(&meta).map_err(|e| StoreError::Permanent(e.to_string()))?;
        std::fs::write(&meta_path, meta_bytes).map_err(|e| StoreError::Transient(e.to_string()))?;
        Ok(CasWriteOutcome::Committed(meta))
    }

    fn delete(&self, key: &str) -> Result<(), StoreError> {
        let _g = self.lock.lock().expect("FsObjectStore mutex");
        let path = self.data_path(key)?;
        let meta_path = Self::meta_path(&path);
        let _ = std::fs::remove_file(&path);
        let _ = std::fs::remove_file(&meta_path);
        Ok(())
    }

    fn list_prefix(&self, prefix: &str) -> Result<Vec<ObjectMeta>, StoreError> {
        let _g = self.lock.lock().expect("FsObjectStore mutex");
        let mut out = Vec::new();
        let mut stack = vec![self.root.clone()];
        while let Some(dir) = stack.pop() {
            let Ok(rd) = std::fs::read_dir(&dir) else {
                continue;
            };
            for entry in rd.flatten() {
                let p = entry.path();
                if p.is_dir() {
                    stack.push(p);
                } else if p.is_file() {
                    let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
                    if name.ends_with(".ltxmeta") || name.contains(".tmp-") {
                        continue;
                    }
                    if let Ok(rel) = p.strip_prefix(&self.root) {
                        let key = rel.to_string_lossy().replace('\\', "/");
                        if key.starts_with(prefix) {
                            if let Some(meta) = self.read_meta(&key, &p) {
                                out.push(meta);
                            }
                        }
                    }
                }
            }
        }
        out.sort_by(|a, b| a.key.cmp(&b.key));
        Ok(out)
    }
}
