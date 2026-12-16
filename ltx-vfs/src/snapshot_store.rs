//! Read-only object store that serves one database snapshot from one HTTP(S)
//! URL through `Range` requests.
//!
//! The snapshot is either a plain SQLite database file or one LTX file that
//! holds every page of a database. The store presents it to the engine as
//! branch `main` of any database ID: a ref, a manifest, and a single segment.
//! For a SQLite file, the segment is an LTX file that the store synthesizes
//! around the file's pages: the header and index live in memory, and frame
//! reads become `Range` reads of the file. Building the index reads the file
//! once.
//!
//! Every read of the ref sends a `HEAD` request, so a new object at the URL
//! gives a new manifest and segment key. Reads of the old segment send
//! `If-Match` with the old ETag and fail. Writes fail with
//! [`StoreError::Permanent`].

use crate::auth::AuthProvider;
use crate::auth::HttpMethod;
use crate::auth::NoAuth;
use crate::auth::SignableRequest;
use crate::cloud_store::classify_http_error;
use crate::cloud_store::http_object_store_impls;
use crate::cloud_store::parse_http_date_ms;
use crate::cloud_store::range_header;
use crate::cloud_store::HttpResponse;
use crate::cloud_store::HttpTransport;
use crate::cloud_store::UreqTransport;
use crate::ltx::crc64;
use crate::ltx::decode_ltx_header;
use crate::ltx::decode_ltx_index_tail;
use crate::ltx::encode_ltx_header;
use crate::ltx::encode_ltx_index;
use crate::ltx::is_valid_page_size;
use crate::ltx::Crc64;
use crate::ltx::LtxHeader;
use crate::ltx::LtxIndexEntry;
use crate::ltx::PageKind;
use crate::ltx::LTX_HEADER_LEN;
use crate::ltx::LTX_MAGIC;
use crate::ltx::LTX_TRAILER_MAGIC;
use crate::ltx::LTX_VERSION;
use crate::pagemap::encode_metadata;
use crate::pagemap::BranchRef;
use crate::pagemap::Manifest;
use crate::pagemap::RefState;
use crate::pagemap::SegmentMeta;
use crate::store::CasWriteOutcome;
use crate::store::ObjectMeta;
use crate::store::PutCondition;
use crate::store::StoreError;
use std::sync::Arc;
use std::sync::Mutex;

const BRANCH: &str = "main";
const REF_REL: &str = "refs/main.json";
const SQLITE_MAGIC: &[u8; 16] = b"SQLite format 3\0";
const SQLITE_HEADER_LEN: u64 = 100;
/// Offsets of the SQLite header's write and read format versions, which are
/// 2 for a database in WAL mode.
const SQLITE_FORMAT_VERSION_OFFSETS: [u64; 2] = [18, 19];
const PROBE_CHUNK_BYTES: u64 = 1 << 20;

/// Read-only store over the snapshot at one URL.
pub struct SnapshotStore<T = UreqTransport> {
    url: String,
    auth: Arc<dyn AuthProvider>,
    transport: T,
    snapshot: Mutex<Option<Arc<Snapshot>>>,
}

/// Blocking [`SnapshotStore`], a [`crate::store::SyncObjectStore`].
pub type SnapshotObjectStore = SnapshotStore<UreqTransport>;

impl SnapshotStore<UreqTransport> {
    /// Creates a store that reads `url` without credentials. A presigned URL
    /// or one with a SAS query string works as is.
    pub fn new(url: impl Into<String>) -> Self {
        Self::with_auth(url, Arc::new(NoAuth))
    }

    pub fn with_auth(url: impl Into<String>, auth: Arc<dyn AuthProvider>) -> Self {
        Self::with_transport(url, auth, UreqTransport::new())
    }
}

/// The object at the URL, as a `HEAD` request reported it.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Version {
    etag: Option<String>,
    size: u64,
    last_modified_ms: i64,
}

enum Layout {
    /// The URL holds an LTX file, served byte for byte.
    Ltx,
    /// The URL holds a SQLite file. The segment is `header`, the file, and
    /// `tail` (the index and trailer).
    Sqlite {
        header: [u8; LTX_HEADER_LEN],
        tail: Vec<u8>,
        patch_wal: bool,
    },
}

/// What the store learned about one version of the object.
struct Snapshot {
    version: Version,
    tag: String,
    layout: Layout,
    header: LtxHeader,
    segment_bytes: u64,
}

impl Snapshot {
    fn manifest_rel(&self) -> String {
        format!(
            "manifests/{:09}-e{}-s{}-{BRANCH}.json",
            self.header.max_txid, self.header.epoch, self.tag
        )
    }

    fn segment_rel(&self) -> String {
        format!(
            "{BRANCH}/l1/{:09}-{:09}-e{}-s{}.ltx",
            self.header.min_txid, self.header.max_txid, self.header.epoch, self.tag
        )
    }

    fn ref_doc(&self) -> Vec<u8> {
        encode_metadata(&BranchRef {
            branch: BRANCH.to_string(),
            parent_branch: None,
            fork_txid: 0,
            fork_manifest: None,
            head_manifest: self.manifest_rel(),
            lease_key: format!("leases/{BRANCH}.json"),
            protected: true,
            created_at_ms: self.version.last_modified_ms,
            expires_at_ms: None,
            state: RefState::Live,
        })
    }

    fn manifest_doc(&self) -> Vec<u8> {
        encode_metadata(&Manifest {
            branch: BRANCH.to_string(),
            epoch: self.header.epoch,
            tip_txid: self.header.max_txid,
            base_txid: 0,
            page_size: self.header.page_size,
            db_size_pages: self.header.db_size_pages,
            pre_deploy_manifest: None,
            segments: vec![SegmentMeta {
                level: 1,
                min_txid: self.header.min_txid,
                max_txid: self.header.max_txid,
                key: self.segment_rel(),
                bytes: self.segment_bytes,
                index_offset: self.header.index_offset,
            }],
        })
    }

    fn meta(&self, key: &str, size: u64) -> ObjectMeta {
        ObjectMeta {
            key: key.to_string(),
            etag: format!("s{}", self.tag),
            size,
            last_modified_ms: self.version.last_modified_ms,
        }
    }
}

/// A key the store serves, under the database ID that prefixes it.
enum Object {
    Ref,
    Manifest,
    Segment,
}

impl<T: HttpTransport> SnapshotStore<T> {
    pub fn with_transport(
        url: impl Into<String>,
        auth: Arc<dyn AuthProvider>,
        transport: T,
    ) -> Self {
        Self {
            url: url.into(),
            auth,
            transport,
            snapshot: Mutex::new(None),
        }
    }

    pub fn url(&self) -> &str {
        &self.url
    }

    /// Returns the snapshot's page size. The engine's
    /// [`crate::sequencer::NodeConfig::page_size`] must match it. The
    /// blocking store's future is ready at once, so
    /// [`crate::store::poll_immediate`] resolves it.
    pub async fn page_size(&self) -> Result<u32, StoreError> {
        Ok(self.current().await?.header.page_size)
    }

    fn read_only_error(&self) -> StoreError {
        StoreError::Permanent(format!("snapshot store {} is read-only", self.url))
    }

    fn changed_error(&self) -> StoreError {
        StoreError::Permanent(format!(
            "snapshot at {} changed while it was open; reopen the database",
            self.url
        ))
    }

    fn cached(&self) -> Option<Arc<Snapshot>> {
        self.snapshot.lock().expect("snapshot mutex").clone()
    }

    /// Returns the snapshot for the object at the URL now. It always sends a
    /// `HEAD` request, because the ref it backs must not be cached.
    async fn current(&self) -> Result<Arc<Snapshot>, StoreError> {
        let version = self.head_url().await?;
        if let Some(snap) = self.cached().filter(|s| s.version == version) {
            return Ok(snap);
        }
        let snap = Arc::new(self.probe(version).await?);
        *self.snapshot.lock().expect("snapshot mutex") = Some(Arc::clone(&snap));
        Ok(snap)
    }

    /// Returns the snapshot that the last ref read named, which identifies
    /// the immutable manifest and segment keys.
    async fn pinned(&self) -> Result<Arc<Snapshot>, StoreError> {
        match self.cached() {
            Some(snap) => Ok(snap),
            None => self.current().await,
        }
    }

    async fn head_url(&self) -> Result<Version, StoreError> {
        let resp = self
            .transport
            .send(
                &self.auth,
                SignableRequest::new(HttpMethod::Head, self.url.clone()),
            )
            .await?;
        if resp.status == 404 {
            return Err(StoreError::Permanent(format!(
                "no snapshot at {}",
                self.url
            )));
        }
        if !resp.is_success() {
            return Err(classify_http_error(
                "snapshot HEAD",
                resp.status,
                &resp.body,
            ));
        }
        let size = resp
            .header("content-length")
            .and_then(|s| s.trim().parse::<u64>().ok())
            .ok_or_else(|| {
                StoreError::Permanent(format!(
                    "snapshot HEAD {} returned no Content-Length",
                    self.url
                ))
            })?;
        Ok(Version {
            etag: resp.etag().filter(|e| !e.is_empty()),
            size,
            last_modified_ms: resp
                .header("last-modified")
                .and_then(parse_http_date_ms)
                .unwrap_or(0),
        })
    }

    /// Reads `len` bytes of the object at `offset`, failing if the object is
    /// no longer `version`.
    async fn read_url(
        &self,
        version: &Version,
        offset: u64,
        len: u64,
    ) -> Result<Vec<u8>, StoreError> {
        let len = len.min(version.size.saturating_sub(offset));
        if len == 0 {
            return Ok(Vec::new());
        }
        let mut req = SignableRequest::new(HttpMethod::Get, self.url.clone());
        req.set_header("Range", range_header(offset, len));
        if let Some(etag) = &version.etag {
            req.set_header("If-Match", format!("\"{etag}\""));
        }
        let resp = self.transport.send(&self.auth, req).await?;
        let body = match resp.status {
            206 => resp.body,
            200 => slice_full_body(resp, offset, len)?,
            404 | 412 => return Err(self.changed_error()),
            status => {
                return Err(classify_http_error(
                    "snapshot GET Range",
                    status,
                    &resp.body,
                ))
            }
        };
        if body.len() as u64 != len {
            return Err(StoreError::Transient(format!(
                "snapshot GET Range {}: wanted {len} bytes at {offset}, got {}",
                self.url,
                body.len()
            )));
        }
        Ok(body)
    }

    async fn probe(&self, version: Version) -> Result<Snapshot, StoreError> {
        let first = self
            .read_url(&version, 0, SQLITE_HEADER_LEN.max(LTX_HEADER_LEN as u64))
            .await?;
        let mut tag_source = format!("{}|{}", version.size, version.last_modified_ms);
        if let Some(etag) = &version.etag {
            tag_source.push('|');
            tag_source.push_str(etag);
        }
        let tag = format!("{:016x}", crc64(tag_source.as_bytes()));
        if first.starts_with(&LTX_MAGIC) {
            self.probe_ltx(version, tag, &first).await
        } else if first.starts_with(SQLITE_MAGIC) {
            self.probe_sqlite(version, tag, &first).await
        } else {
            Err(StoreError::Permanent(format!(
                "{} is neither a SQLite database nor an LTX file",
                self.url
            )))
        }
    }

    async fn probe_ltx(
        &self,
        version: Version,
        tag: String,
        first: &[u8],
    ) -> Result<Snapshot, StoreError> {
        let corrupt =
            |msg: String| StoreError::Permanent(format!("LTX snapshot {}: {msg}", self.url));
        let header = decode_ltx_header(first).map_err(|e| corrupt(e.to_string()))?;
        if header.db_size_pages == 0 || header.page_count != header.db_size_pages {
            return Err(corrupt(format!(
                "holds {} of {} pages; a snapshot needs every page",
                header.page_count, header.db_size_pages
            )));
        }
        if header.index_offset >= version.size {
            return Err(corrupt(format!(
                "index offset {} is past the end of the {}-byte file",
                header.index_offset, version.size
            )));
        }
        let tail = self
            .read_url(
                &version,
                header.index_offset,
                version.size - header.index_offset,
            )
            .await?;
        let entries = decode_ltx_index_tail(&tail, header.index_offset, header.page_size)
            .map_err(|e| corrupt(e.to_string()))?;
        if entries.last().map(|e| e.pgno) != Some(header.db_size_pages) {
            return Err(corrupt("index does not end at the last page".to_string()));
        }
        Ok(Snapshot {
            segment_bytes: version.size,
            version,
            tag,
            layout: Layout::Ltx,
            header,
        })
    }

    async fn probe_sqlite(
        &self,
        version: Version,
        tag: String,
        first: &[u8],
    ) -> Result<Snapshot, StoreError> {
        let corrupt =
            |msg: String| StoreError::Permanent(format!("SQLite snapshot {}: {msg}", self.url));
        if first.len() < SQLITE_HEADER_LEN as usize {
            return Err(corrupt(format!(
                "{} bytes is shorter than the database header",
                first.len()
            )));
        }
        let raw_page_size = u16::from_be_bytes([first[16], first[17]]);
        let page_size = if raw_page_size == 1 {
            65_536
        } else {
            u32::from(raw_page_size)
        };
        if !is_valid_page_size(page_size) {
            return Err(corrupt(format!("invalid page size {raw_page_size}")));
        }
        let page_len = u64::from(page_size);
        if !version.size.is_multiple_of(page_len) {
            return Err(corrupt(format!(
                "{} bytes is not a whole number of {page_size}-byte pages",
                version.size
            )));
        }
        let db_size_pages = u32::try_from(version.size / page_len)
            .map_err(|_| corrupt(format!("{} pages is too many", version.size / page_len)))?;
        let patch_wal = SQLITE_FORMAT_VERSION_OFFSETS
            .iter()
            .any(|&off| first[off as usize] == 2);

        let mut header = LtxHeader {
            version: LTX_VERSION,
            flags: 0,
            page_size,
            min_txid: 1,
            max_txid: 1,
            epoch: 0,
            db_size_pages,
            page_count: db_size_pages,
            index_offset: LTX_HEADER_LEN as u64 + version.size,
            header_crc64: 0,
        };
        let header_bytes = encode_ltx_header(&header);
        header.header_crc64 =
            u64::from_le_bytes(header_bytes[56..].try_into().expect("8-byte CRC"));
        let mut file_crc = Crc64::new();
        file_crc.update(&header_bytes);

        let chunk = (PROBE_CHUNK_BYTES / page_len).max(1) * page_len;
        let mut entries = Vec::with_capacity(db_size_pages as usize);
        let mut offset = 0u64;
        while offset < version.size {
            let mut buf = self.read_url(&version, offset, chunk).await?;
            if patch_wal {
                patch_wal_bytes(offset, &mut buf);
            }
            file_crc.update(&buf);
            for (i, page) in buf.chunks_exact(page_size as usize).enumerate() {
                let file_offset = offset + i as u64 * page_len;
                let pgno = (file_offset / page_len) as u32 + 1;
                entries.push(LtxIndexEntry {
                    pgno,
                    page_kind: PageKind::classify(pgno, page),
                    frame_offset: LTX_HEADER_LEN as u64 + file_offset,
                    frame_len: page_size,
                    frame_crc64: crc64(page),
                });
            }
            offset += buf.len() as u64;
        }

        let mut tail = encode_ltx_index(&entries);
        tail.extend_from_slice(&LTX_TRAILER_MAGIC);
        file_crc.update(&tail);
        tail.extend_from_slice(&file_crc.finish().to_le_bytes());
        Ok(Snapshot {
            segment_bytes: header.index_offset + tail.len() as u64,
            version,
            tag,
            layout: Layout::Sqlite {
                header: header_bytes,
                tail,
                patch_wal,
            },
            header,
        })
    }

    /// Reads `len` bytes of the segment at `offset`.
    async fn read_segment(
        &self,
        snap: &Snapshot,
        offset: u64,
        len: u64,
    ) -> Result<Vec<u8>, StoreError> {
        let end = offset.saturating_add(len).min(snap.segment_bytes);
        if offset >= end {
            return Ok(Vec::new());
        }
        let Layout::Sqlite {
            header,
            tail,
            patch_wal,
        } = &snap.layout
        else {
            return self.read_url(&snap.version, offset, end - offset).await;
        };
        let header_end = LTX_HEADER_LEN as u64;
        let file_end = snap.header.index_offset;
        let mut out = Vec::with_capacity((end - offset) as usize);
        if offset < header_end {
            out.extend_from_slice(&header[offset as usize..end.min(header_end) as usize]);
        }
        let file_start = offset.max(header_end);
        let file_stop = end.min(file_end);
        if file_start < file_stop {
            let at = file_start - header_end;
            let mut buf = self
                .read_url(&snap.version, at, file_stop - file_start)
                .await?;
            if *patch_wal {
                patch_wal_bytes(at, &mut buf);
            }
            out.extend_from_slice(&buf);
        }
        let tail_start = offset.max(file_end);
        if tail_start < end {
            out.extend_from_slice(
                &tail[(tail_start - file_end) as usize..(end - file_end) as usize],
            );
        }
        Ok(out)
    }

    /// Finds the object `key` names in `snap`. A manifest or segment key from
    /// another version of the object is an error, because the engine only
    /// asks for those keys after reading a ref that named them.
    fn classify(&self, snap: &Snapshot, key: &str) -> Result<Option<Object>, StoreError> {
        let Some((_, rel)) = split_db(key) else {
            return Ok(None);
        };
        if rel == REF_REL {
            return Ok(Some(Object::Ref));
        }
        if rel == snap.manifest_rel() {
            return Ok(Some(Object::Manifest));
        }
        if rel == snap.segment_rel() {
            return Ok(Some(Object::Segment));
        }
        let stale = (rel.starts_with("manifests/") && rel.ends_with(&format!("-{BRANCH}.json")))
            || (rel.starts_with(&format!("{BRANCH}/l1/")) && rel.ends_with(".ltx"));
        if stale && rel.contains("-s") {
            return Err(self.changed_error());
        }
        Ok(None)
    }

    async fn snapshot_for(&self, key: &str) -> Result<Option<(Arc<Snapshot>, Object)>, StoreError> {
        if split_db(key).is_none_or(|(_, rel)| rel != REF_REL) {
            let snap = self.pinned().await?;
            return Ok(self.classify(&snap, key)?.map(|obj| (snap, obj)));
        }
        let snap = self.current().await?;
        Ok(Some((snap, Object::Ref)))
    }

    async fn op_get_with_meta(
        &self,
        key: &str,
    ) -> Result<Option<(Vec<u8>, ObjectMeta)>, StoreError> {
        let Some((snap, obj)) = self.snapshot_for(key).await? else {
            return Ok(None);
        };
        let bytes = match obj {
            Object::Ref => snap.ref_doc(),
            Object::Manifest => snap.manifest_doc(),
            Object::Segment => self.read_segment(&snap, 0, snap.segment_bytes).await?,
        };
        let meta = snap.meta(key, bytes.len() as u64);
        Ok(Some((bytes, meta)))
    }

    async fn op_get_range(
        &self,
        key: &str,
        offset: u64,
        len: u64,
    ) -> Result<Option<Vec<u8>>, StoreError> {
        let Some((snap, obj)) = self.snapshot_for(key).await? else {
            return Ok(None);
        };
        let slice = |doc: Vec<u8>| {
            let start = (offset.min(doc.len() as u64)) as usize;
            let end = (offset.saturating_add(len).min(doc.len() as u64)) as usize;
            doc[start..end].to_vec()
        };
        Ok(Some(match obj {
            Object::Ref => slice(snap.ref_doc()),
            Object::Manifest => slice(snap.manifest_doc()),
            Object::Segment => self.read_segment(&snap, offset, len).await?,
        }))
    }

    async fn op_head(&self, key: &str) -> Result<Option<ObjectMeta>, StoreError> {
        let Some((snap, obj)) = self.snapshot_for(key).await? else {
            return Ok(None);
        };
        let size = match obj {
            Object::Ref => snap.ref_doc().len() as u64,
            Object::Manifest => snap.manifest_doc().len() as u64,
            Object::Segment => snap.segment_bytes,
        };
        Ok(Some(snap.meta(key, size)))
    }

    async fn op_put(
        &self,
        _key: &str,
        _data: Vec<u8>,
        _condition: PutCondition,
        _now_ms: i64,
    ) -> Result<CasWriteOutcome, StoreError> {
        Err(self.read_only_error())
    }

    async fn op_delete(&self, _key: &str) -> Result<(), StoreError> {
        Err(self.read_only_error())
    }

    /// Lists the ref, manifest, and segment under the database ID that
    /// `prefix` starts with, the text before its first `/`.
    async fn op_list(&self, prefix: &str) -> Result<Vec<ObjectMeta>, StoreError> {
        let Some((db, _)) = prefix.split_once('/') else {
            return Ok(Vec::new());
        };
        let snap = self.current().await?;
        let objects = [
            (REF_REL.to_string(), snap.ref_doc().len() as u64),
            (snap.manifest_rel(), snap.manifest_doc().len() as u64),
            (snap.segment_rel(), snap.segment_bytes),
        ];
        let mut out: Vec<ObjectMeta> = objects
            .into_iter()
            .map(|(rel, size)| snap.meta(&format!("{db}/{rel}"), size))
            .filter(|m| m.key.starts_with(prefix))
            .collect();
        out.sort_by(|a, b| a.key.cmp(&b.key));
        Ok(out)
    }
}

http_object_store_impls!(SnapshotStore);

/// Splits `<db_id>/<rel>` at the first `/`.
fn split_db(key: &str) -> Option<(&str, &str)> {
    key.split_once('/').filter(|(db, _)| !db.is_empty())
}

/// Takes `len` bytes at `offset` from a `200` response to a `Range` request,
/// from a server that sent the whole object.
fn slice_full_body(resp: HttpResponse, offset: u64, len: u64) -> Result<Vec<u8>, StoreError> {
    let start = offset as usize;
    let end = offset.saturating_add(len) as usize;
    let mut body = resp.body;
    if body.len() < end {
        return Err(StoreError::Transient(format!(
            "snapshot GET returned {} bytes, wanted bytes {start}..{end}",
            body.len()
        )));
    }
    body.truncate(end);
    Ok(body.split_off(start))
}

/// Rewrites the SQLite header's format versions from 2 (WAL) to 1 (rollback
/// journal) in `buf`, which holds the file's bytes from `file_offset`. The
/// snapshot has no WAL file beside it, and the VFS serves rollback-journal
/// databases.
fn patch_wal_bytes(file_offset: u64, buf: &mut [u8]) {
    for off in SQLITE_FORMAT_VERSION_OFFSETS {
        if let Some(i) = off.checked_sub(file_offset) {
            if let Some(b) = buf.get_mut(i as usize) {
                *b = 1;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::LtxDatabase;
    use crate::engine::SqlValue;
    use crate::ltx::decode_ltx_segment;
    use crate::ltx::encode_ltx_segment;
    use crate::sequencer::NodeConfig;
    use crate::store::poll_immediate;
    use crate::store::SyncObjectStore;
    use crate::test_http;
    use crate::test_http::MockResponse;
    use std::collections::BTreeMap;
    use std::ffi::CString;
    use std::sync::atomic::AtomicUsize;
    use std::sync::atomic::Ordering;

    /// Serves `object` at `/snap` with an ETag that changes with its bytes,
    /// honoring `Range` and `If-Match`, and counts the requests.
    fn serve(object: Arc<Mutex<Vec<u8>>>, requests: Arc<AtomicUsize>) -> test_http::MockServer {
        test_http::spawn(move |req| {
            requests.fetch_add(1, Ordering::Relaxed);
            if req.path() != "/snap" {
                return MockResponse::new(404, Vec::new());
            }
            let bytes = object.lock().expect("object").clone();
            let etag = format!("\"{:016x}\"", crc64(&bytes));
            if req.header("if-match").is_some_and(|m| m != etag) {
                return MockResponse::new(412, Vec::new());
            }
            let resp = match req.method.as_str() {
                "HEAD" => MockResponse::new(200, Vec::new())
                    .with_header("Content-Length", bytes.len().to_string()),
                "GET" => test_http::range_response(&bytes, req.header("range")),
                _ => MockResponse::new(405, Vec::new()),
            };
            resp.with_header("ETag", etag)
                .with_header("Last-Modified", "Tue, 15 Dec 2026 12:00:00 GMT")
        })
    }

    /// Writes a SQLite database file with the default VFS and returns its bytes.
    fn sqlite_file(sql: &str) -> Vec<u8> {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("snap.db");
        let c_path = CString::new(path.to_str().expect("utf-8 path")).expect("path");
        let c_sql = CString::new(sql).expect("sql");
        let mut db: *mut libsqlite3_sys::sqlite3 = std::ptr::null_mut();
        // SAFETY: `c_path` and `c_sql` are NUL-terminated and outlive the
        // calls; `db` is closed before return.
        unsafe {
            let flags = libsqlite3_sys::SQLITE_OPEN_READWRITE | libsqlite3_sys::SQLITE_OPEN_CREATE;
            let rc =
                libsqlite3_sys::sqlite3_open_v2(c_path.as_ptr(), &mut db, flags, c"unix".as_ptr());
            assert_eq!(rc, libsqlite3_sys::SQLITE_OK, "open");
            let rc = libsqlite3_sys::sqlite3_exec(
                db,
                c_sql.as_ptr(),
                None,
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            );
            assert_eq!(rc, libsqlite3_sys::SQLITE_OK, "exec");
            assert_eq!(libsqlite3_sys::sqlite3_close(db), libsqlite3_sys::SQLITE_OK);
        }
        std::fs::read(&path).expect("read db")
    }

    fn open(store: Arc<dyn SyncObjectStore>) -> LtxDatabase {
        LtxDatabase::open_sync(
            "snapshot-test.db",
            NodeConfig {
                node_id: "snapshot-reader".to_string(),
                db_id: "snap".to_string(),
                ..NodeConfig::default()
            },
            store,
            "main",
            1_000,
        )
        .expect("open db")
    }

    fn count(db: &mut LtxDatabase) -> Vec<Vec<SqlValue>> {
        db.execute_sync("SELECT count(*), max(name) FROM items;", 1_010)
            .expect("select")
            .rows
    }

    const ITEMS: &str = "CREATE TABLE items(id INTEGER PRIMARY KEY, name TEXT); \
         WITH RECURSIVE n(i) AS (SELECT 1 UNION ALL SELECT i + 1 FROM n WHERE i < 2000) \
         INSERT INTO items SELECT i, printf('item-%05d', i) FROM n;";

    #[test]
    fn engine_reads_a_plain_sqlite_snapshot_in_wal_mode() {
        let file = sqlite_file(&format!("PRAGMA journal_mode=WAL; {ITEMS}"));
        assert_eq!(file[18], 2, "the fixture should be in WAL mode");
        let server = serve(Arc::new(Mutex::new(file.clone())), Arc::default());
        let store = Arc::new(SnapshotStore::new(format!("{}/snap", server.url)));
        let mut db = open(store.clone());
        assert_eq!(
            count(&mut db),
            vec![vec![
                SqlValue::Integer(2000),
                SqlValue::Text("item-02000".to_string())
            ]]
        );

        let listed = store.list_prefix("snap/").expect("list");
        assert_eq!(listed.len(), 3);
        let segment = listed
            .iter()
            .find(|m| m.key.ends_with(".ltx"))
            .expect("segment");
        let (bytes, _) = store
            .get_with_meta(&segment.key)
            .expect("get")
            .expect("segment exists");
        let decoded = decode_ltx_segment(&bytes).expect("synthesized segment verifies");
        assert_eq!(decoded.header.db_size_pages as usize, file.len() / 4096);
        let mut page1 = file[..4096].to_vec();
        page1[18] = 1;
        page1[19] = 1;
        assert_eq!(decoded.pages[&1], page1);
        assert_eq!(decoded.pages[&2], file[4096..8192]);

        let err = store
            .put_conditional(
                "snap/refs/main.json",
                b"{}".to_vec(),
                PutCondition::Unconditional,
                1,
            )
            .expect_err("read-only");
        assert!(matches!(err, StoreError::Permanent(ref m) if m.contains("read-only")));
        assert!(store.delete("snap/refs/main.json").is_err());
        assert!(store
            .get_with_meta("snap/leases/main.json")
            .expect("lease")
            .is_none());
    }

    #[test]
    fn engine_reads_a_snapshot_with_another_page_size() {
        let file = sqlite_file(&format!("PRAGMA page_size=8192; {ITEMS}"));
        assert_eq!(u16::from_be_bytes([file[16], file[17]]), 8192);
        let server = serve(Arc::new(Mutex::new(file)), Arc::default());
        let store = Arc::new(SnapshotStore::new(format!("{}/snap", server.url)));
        let page_size = poll_immediate(store.page_size()).expect("page size");
        assert_eq!(page_size, 8192);
        let mut db = LtxDatabase::open_sync(
            "snapshot-8k.db",
            NodeConfig {
                db_id: "snap".to_string(),
                page_size,
                ..NodeConfig::default()
            },
            store,
            "main",
            1_000,
        )
        .expect("open db");
        assert_eq!(
            count(&mut db),
            vec![vec![
                SqlValue::Integer(2000),
                SqlValue::Text("item-02000".to_string())
            ]]
        );
    }

    #[test]
    fn engine_reads_an_ltx_snapshot() {
        let file = sqlite_file(ITEMS);
        let pages: BTreeMap<u32, Vec<u8>> = file
            .chunks(4096)
            .enumerate()
            .map(|(i, p)| (i as u32 + 1, p.to_vec()))
            .collect();
        let ltx = encode_ltx_segment(4096, 1, 7, 3, pages.len() as u32, &pages)
            .expect("encode")
            .bytes;
        let server = serve(Arc::new(Mutex::new(ltx.clone())), Arc::default());
        let store = Arc::new(SnapshotStore::new(format!("{}/snap", server.url)));
        let mut db = open(store.clone());
        assert_eq!(
            count(&mut db),
            vec![vec![
                SqlValue::Integer(2000),
                SqlValue::Text("item-02000".to_string())
            ]]
        );
        let manifest = store
            .list_prefix("snap/manifests/")
            .expect("list")
            .remove(0);
        assert!(
            manifest.key.starts_with("snap/manifests/000000007-e3-s"),
            "{}",
            manifest.key
        );
        let segment = store.list_prefix("snap/main/").expect("list").remove(0);
        assert_eq!(segment.size, ltx.len() as u64);
        assert_eq!(
            store.get_range(&segment.key, 10, 6).expect("range"),
            Some(ltx[10..16].to_vec())
        );
    }

    #[test]
    fn ref_reads_see_a_replaced_snapshot_and_old_segments_fail() {
        let object = Arc::new(Mutex::new(sqlite_file(ITEMS)));
        let requests = Arc::new(AtomicUsize::new(0));
        let server = serve(Arc::clone(&object), Arc::clone(&requests));
        let store = SnapshotStore::new(format!("{}/snap", server.url));

        let (_, first) = store
            .get_with_meta("snap/refs/main.json")
            .expect("ref")
            .expect("exists");
        let old_segment = store.list_prefix("snap/main/").expect("list").remove(0);
        let before = requests.load(Ordering::Relaxed);
        store
            .get_with_meta("snap/refs/main.json")
            .expect("ref again");
        assert_eq!(
            requests.load(Ordering::Relaxed),
            before + 1,
            "an unchanged object costs one HEAD per ref read"
        );

        *object.lock().expect("object") = sqlite_file(&format!(
            "{ITEMS} INSERT INTO items VALUES (2001, 'item-02001');"
        ));
        let (_, second) = store
            .get_with_meta("snap/refs/main.json")
            .expect("ref")
            .expect("exists");
        assert_ne!(first.etag, second.etag);
        let err = store
            .get_range(&old_segment.key, 0, 64)
            .expect_err("old segment");
        assert!(
            matches!(err, StoreError::Permanent(ref m) if m.contains("changed")),
            "{err:?}"
        );

        let mut db = open(Arc::new(store));
        assert_eq!(
            count(&mut db),
            vec![vec![
                SqlValue::Integer(2001),
                SqlValue::Text("item-02001".to_string())
            ]]
        );
    }

    #[test]
    fn rejects_objects_that_are_not_snapshots() {
        let server = serve(
            Arc::new(Mutex::new(b"not a database".repeat(20))),
            Arc::default(),
        );
        let store = SnapshotStore::new(format!("{}/snap", server.url));
        let err = store
            .get_with_meta("snap/refs/main.json")
            .expect_err("garbage");
        assert!(
            matches!(err, StoreError::Permanent(ref m) if m.contains("neither")),
            "{err:?}"
        );

        let server = serve(Arc::new(Mutex::new(SQLITE_MAGIC.to_vec())), Arc::default());
        let store = SnapshotStore::new(format!("{}/snap", server.url));
        let err = store
            .get_with_meta("snap/refs/main.json")
            .expect_err("truncated header");
        assert!(
            matches!(err, StoreError::Permanent(ref m) if m.contains("shorter")),
            "{err:?}"
        );

        let missing = SnapshotStore::new(format!("{}/missing", server.url));
        let err = missing.head("snap/refs/main.json").expect_err("missing");
        assert!(
            matches!(err, StoreError::Permanent(ref m) if m.contains("no snapshot")),
            "{err:?}"
        );
    }

    #[test]
    fn wal_patch_touches_only_the_format_bytes() {
        let mut buf = vec![2u8; 8];
        patch_wal_bytes(16, &mut buf);
        assert_eq!(buf, [2, 2, 1, 1, 2, 2, 2, 2]);
        let mut late = vec![2u8; 4];
        patch_wal_bytes(19, &mut late);
        assert_eq!(late, [1, 2, 2, 2]);
        let mut early = vec![2u8; 4];
        patch_wal_bytes(0, &mut early);
        assert_eq!(early, [2, 2, 2, 2]);
    }
}
