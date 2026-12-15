//! Local HTTP/1.1 server that tests use to play metadata servers, token
//! services, and object-store APIs.

use crate::engine::LtxDatabase;
use crate::engine::SqlValue;
use crate::sequencer::NodeConfig;
use crate::store::poll_immediate;
use crate::store::AsyncObjectStore;
use crate::store::CasWriteOutcome;
use crate::store::PutCondition;
use crate::store::SyncAsAsyncStore;
use crate::store::SyncObjectStore;
use std::collections::BTreeMap;
use std::io::BufRead as _;
use std::io::BufReader;
use std::io::Read as _;
use std::io::Write as _;
use std::net::TcpListener;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering;
use std::sync::Arc;
use std::sync::Mutex;
use std::thread;
use std::time::Duration;

pub struct MockRequest {
    pub method: String,
    /// Path and query, as sent on the request line.
    pub target: String,
    /// Header names in lowercase.
    pub headers: BTreeMap<String, String>,
    pub body: Vec<u8>,
}

impl MockRequest {
    pub fn path(&self) -> &str {
        self.target.split_once('?').map_or(&self.target, |(p, _)| p)
    }

    pub fn query(&self) -> BTreeMap<String, String> {
        let q = self.target.split_once('?').map_or("", |(_, q)| q);
        url::form_urlencoded::parse(q.as_bytes())
            .map(|(k, v)| (k.into_owned(), v.into_owned()))
            .collect()
    }

    pub fn header(&self, name: &str) -> Option<&str> {
        self.headers
            .get(&name.to_ascii_lowercase())
            .map(String::as_str)
    }

    pub fn form(&self) -> BTreeMap<String, String> {
        url::form_urlencoded::parse(&self.body)
            .map(|(k, v)| (k.into_owned(), v.into_owned()))
            .collect()
    }
}

pub struct MockResponse {
    pub status: u16,
    pub headers: Vec<(String, String)>,
    pub body: Vec<u8>,
}

impl MockResponse {
    pub fn new(status: u16, body: impl Into<Vec<u8>>) -> Self {
        Self {
            status,
            headers: Vec::new(),
            body: body.into(),
        }
    }

    pub fn json(value: serde_json::Value) -> Self {
        Self::new(200, value.to_string()).with_header("Content-Type", "application/json")
    }

    pub fn with_header(mut self, name: &str, value: impl Into<String>) -> Self {
        self.headers.push((name.to_string(), value.into()));
        self
    }
}

/// A running server. Dropping it stops the accept loop.
pub struct MockServer {
    pub url: String,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl Drop for MockServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

/// Serves each connection with `handler`, one request per connection.
pub fn spawn<F>(handler: F) -> MockServer
where
    F: Fn(MockRequest) -> MockResponse + Send + Sync + 'static,
{
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind mock server");
    listener
        .set_nonblocking(true)
        .expect("set_nonblocking mock server");
    let addr = listener.local_addr().expect("local_addr");
    let stop = Arc::new(AtomicBool::new(false));
    let stop_bg = Arc::clone(&stop);
    let handle = thread::spawn(move || {
        while !stop_bg.load(Ordering::Relaxed) {
            match listener.accept() {
                Ok((mut stream, _)) => {
                    let _ = stream.set_nonblocking(false);
                    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                    let mut reader = BufReader::new(stream.try_clone().expect("clone stream"));
                    let mut request_line = String::new();
                    if reader.read_line(&mut request_line).unwrap_or(0) == 0 {
                        continue;
                    }
                    let mut parts = request_line.split_whitespace();
                    let method = parts.next().unwrap_or("GET").to_string();
                    let target = parts.next().unwrap_or("/").to_string();
                    let mut headers = BTreeMap::new();
                    let mut content_len = 0usize;
                    loop {
                        let mut line = String::new();
                        if reader.read_line(&mut line).unwrap_or(0) == 0 {
                            break;
                        }
                        let trimmed = line.trim_end_matches(&['\r', '\n'][..]);
                        if trimmed.is_empty() {
                            break;
                        }
                        if let Some((k, v)) = trimmed.split_once(':') {
                            let key = k.trim().to_ascii_lowercase();
                            let val = v.trim().to_string();
                            if key == "content-length" {
                                content_len = val.parse().unwrap_or(0);
                            }
                            headers.insert(key, val);
                        }
                    }
                    let mut body = vec![0u8; content_len];
                    if content_len > 0 {
                        let _ = reader.read_exact(&mut body);
                    }
                    let is_head = method == "HEAD";
                    let resp = handler(MockRequest {
                        method,
                        target,
                        headers,
                        body,
                    });
                    let mut raw =
                        format!("HTTP/1.1 {} Status\r\nConnection: close\r\n", resp.status);
                    if !resp
                        .headers
                        .iter()
                        .any(|(k, _)| k.eq_ignore_ascii_case("content-length"))
                    {
                        raw.push_str(&format!("Content-Length: {}\r\n", resp.body.len()));
                    }
                    for (k, v) in resp.headers {
                        raw.push_str(&format!("{k}: {v}\r\n"));
                    }
                    raw.push_str("\r\n");
                    let _ = stream.write_all(raw.as_bytes());
                    if !is_head {
                        let _ = stream.write_all(&resp.body);
                    }
                    let _ = stream.flush();
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(2));
                }
                Err(_) => break,
            }
        }
    });
    MockServer {
        url: format!("http://{addr}"),
        stop,
        handle: Some(handle),
    }
}

/// Version counter and stored objects with their version tokens.
type Objects<V> = (u64, BTreeMap<String, (Vec<u8>, V)>);

/// Fake GCS JSON API for bucket `test-bucket`. `POST /token` answers an
/// OAuth refresh with `bearer`; every other request must carry it.
pub fn fake_gcs(bearer: &'static str) -> MockServer {
    let objects: Mutex<Objects<u64>> = Mutex::new((0, BTreeMap::new()));
    spawn(move |req| {
        if req.method == "POST" && req.path() == "/token" {
            let form = req.form();
            assert_eq!(
                form.get("grant_type").map(String::as_str),
                Some("refresh_token")
            );
            return MockResponse::json(serde_json::json!({
                "access_token": bearer,
                "expires_in": 3600,
            }));
        }
        if req.header("authorization") != Some(&format!("Bearer {bearer}")) {
            return MockResponse::new(401, "unauthorized");
        }
        let q = req.query();
        let path = req.path().to_string();
        let resource = |name: &str, size: usize, gen: u64| {
            serde_json::json!({
                "name": name,
                "generation": gen.to_string(),
                "size": size.to_string(),
                "updated": "2026-12-15T12:00:00Z",
            })
        };
        let mut guard = objects.lock().expect("fake gcs mutex");
        if req.method == "POST" && path == "/upload/storage/v1/b/test-bucket/o" {
            let name = q.get("name").cloned().unwrap_or_default();
            let cur = guard.1.get(&name).map(|(_, g)| *g);
            if let Some(expected) = q.get("ifGenerationMatch") {
                let expected: u64 = expected.parse().unwrap_or(u64::MAX);
                if cur.unwrap_or(0) != expected {
                    return MockResponse::new(412, "precondition failed");
                }
            }
            guard.0 += 1;
            let gen = guard.0;
            let size = req.body.len();
            guard.1.insert(name.clone(), (req.body, gen));
            return MockResponse::json(resource(&name, size, gen));
        }
        if req.method == "GET" && path == "/storage/v1/b/test-bucket/o" {
            let prefix = q.get("prefix").cloned().unwrap_or_default();
            let items: Vec<_> = guard
                .1
                .iter()
                .filter(|(k, _)| k.starts_with(&prefix))
                .map(|(k, (b, g))| resource(k, b.len(), *g))
                .collect();
            return MockResponse::json(serde_json::json!({ "items": items }));
        }
        let Some(encoded) = path.strip_prefix("/storage/v1/b/test-bucket/o/") else {
            return MockResponse::new(404, "unknown route");
        };
        let name = percent_decode(encoded);
        if req.method == "DELETE" {
            guard.1.remove(&name);
            return MockResponse::new(204, "");
        }
        let Some((bytes, gen)) = guard.1.get(&name).cloned() else {
            return MockResponse::new(404, "not found");
        };
        if q.get("alt").map(String::as_str) == Some("media") {
            return range_response(&bytes, req.header("range"))
                .with_header("x-goog-generation", gen.to_string());
        }
        MockResponse::json(resource(&name, bytes.len(), gen))
    })
}

/// Fake path-style S3 API for bucket `my-bucket`. Requests must carry a SigV4
/// `Authorization` header for `access_key_id`.
pub fn fake_s3(access_key_id: &'static str) -> MockServer {
    let objects: Mutex<Objects<String>> = Mutex::new((0, BTreeMap::new()));
    spawn(move |req| {
        let auth = req.header("authorization").unwrap_or("");
        if !auth.starts_with(&format!("AWS4-HMAC-SHA256 Credential={access_key_id}/"))
            || req.header("x-amz-date").is_none()
            || req.header("x-amz-content-sha256").is_none()
        {
            return MockResponse::new(401, "missing sigv4");
        }
        let path = req.path().to_string();
        let mut guard = objects.lock().expect("fake s3 mutex");
        if req.method == "GET" && (path == "/my-bucket" || path == "/my-bucket/") {
            let prefix = req.query().get("prefix").cloned().unwrap_or_default();
            let mut xml = String::from("<ListBucketResult>");
            for (k, (b, etag)) in guard.1.iter().filter(|(k, _)| k.starts_with(&prefix)) {
                xml.push_str(&format!(
                    "<Contents><Key>{k}</Key><ETag>&quot;{etag}&quot;</ETag><Size>{}</Size>\
                     <LastModified>2026-12-15T12:00:00Z</LastModified></Contents>",
                    b.len()
                ));
            }
            xml.push_str("</ListBucketResult>");
            return MockResponse::new(200, xml).with_header("Content-Type", "application/xml");
        }
        let Some(key) = path.strip_prefix("/my-bucket/") else {
            return MockResponse::new(404, "unknown bucket");
        };
        let key = percent_decode(key);
        let quoted = |e: &str| format!("\"{e}\"");
        match req.method.as_str() {
            "PUT" => {
                let cur = guard.1.get(&key).map(|(_, e)| e.clone());
                if req.header("if-none-match") == Some("*") && cur.is_some() {
                    return MockResponse::new(412, "exists");
                }
                if let Some(if_match) = req.header("if-match") {
                    if cur.as_deref() != Some(if_match.trim_matches('"')) {
                        return MockResponse::new(412, "etag mismatch");
                    }
                }
                guard.0 += 1;
                let etag = format!("etag-{}", guard.0);
                guard.1.insert(key, (req.body, etag.clone()));
                MockResponse::new(200, "").with_header("ETag", quoted(&etag))
            }
            "GET" | "HEAD" => {
                let Some((bytes, etag)) = guard.1.get(&key).cloned() else {
                    return MockResponse::new(404, "not found");
                };
                let resp = if req.method == "HEAD" {
                    MockResponse::new(200, "")
                        .with_header("Content-Length", bytes.len().to_string())
                } else {
                    range_response(&bytes, req.header("range"))
                };
                resp.with_header("ETag", quoted(&etag))
            }
            "DELETE" => {
                guard.1.remove(&key);
                MockResponse::new(204, "")
            }
            _ => MockResponse::new(405, ""),
        }
    })
}

/// Fake Azure Blob service for container `test-container` at
/// `<url>/test-container/<blob>`. `authorized` decides whether a request's
/// SAS or presigned query is acceptable. List pages hold two blobs, so a
/// list of more than two follows `NextMarker`.
pub fn fake_azure<F>(authorized: F) -> MockServer
where
    F: Fn(&MockRequest) -> bool + Send + Sync + 'static,
{
    const LAST_MODIFIED: &str = "Tue, 15 Dec 2026 12:00:00 GMT";
    let objects: Mutex<Objects<String>> = Mutex::new((0, BTreeMap::new()));
    spawn(move |req| {
        if !authorized(&req) {
            return MockResponse::new(403, "AuthenticationFailed")
                .with_header("x-ms-error-code", "AuthenticationFailed");
        }
        if req.header("x-ms-version").is_none() {
            return MockResponse::new(400, "missing x-ms-version");
        }
        let path = req.path().to_string();
        let query = req.query();
        let mut guard = objects.lock().expect("fake azure mutex");
        if req.method == "GET" && path == "/test-container" {
            if query.get("restype").map(String::as_str) != Some("container")
                || query.get("comp").map(String::as_str) != Some("list")
            {
                return MockResponse::new(400, "bad container request");
            }
            let prefix = query.get("prefix").cloned().unwrap_or_default();
            let marker = query.get("marker").cloned().unwrap_or_default();
            let matching: Vec<_> = guard
                .1
                .iter()
                .filter(|(k, _)| k.starts_with(&prefix) && k.as_str() > marker.as_str())
                .collect();
            let mut xml = String::from(
                "<?xml version=\"1.0\" encoding=\"utf-8\"?>\
                 <EnumerationResults ServiceEndpoint=\"x\" ContainerName=\"test-container\"><Blobs>",
            );
            for (k, (b, etag)) in matching.iter().take(2) {
                let name = k.replace('&', "&amp;").replace('<', "&lt;");
                xml.push_str(&format!(
                    "<Blob><Name>{name}</Name><Properties><Last-Modified>{LAST_MODIFIED}</Last-Modified>\
                     <Etag>\"{etag}\"</Etag><Content-Length>{}</Content-Length>\
                     <BlobType>BlockBlob</BlobType></Properties></Blob>",
                    b.len()
                ));
            }
            xml.push_str("</Blobs>");
            match matching.get(1) {
                Some((last, _)) if matching.len() > 2 => {
                    xml.push_str(&format!("<NextMarker>{last}</NextMarker>"));
                }
                _ => xml.push_str("<NextMarker />"),
            }
            xml.push_str("</EnumerationResults>");
            return MockResponse::new(200, xml).with_header("Content-Type", "application/xml");
        }
        let Some(key) = path.strip_prefix("/test-container/") else {
            return MockResponse::new(404, "ContainerNotFound");
        };
        let key = percent_decode(key);
        let quoted = |e: &str| format!("\"{e}\"");
        match req.method.as_str() {
            "PUT" => {
                if req.header("x-ms-blob-type") != Some("BlockBlob") {
                    return MockResponse::new(400, "MissingRequiredHeader");
                }
                let cur = guard.1.get(&key).map(|(_, e)| e.clone());
                if req.header("if-none-match") == Some("*") && cur.is_some() {
                    return MockResponse::new(409, "BlobAlreadyExists")
                        .with_header("x-ms-error-code", "BlobAlreadyExists");
                }
                if let Some(if_match) = req.header("if-match") {
                    if cur.as_deref() != Some(if_match.trim_matches('"')) {
                        return MockResponse::new(412, "ConditionNotMet")
                            .with_header("x-ms-error-code", "ConditionNotMet");
                    }
                }
                guard.0 += 1;
                let etag = format!("0x8DD{:011X}", guard.0);
                guard.1.insert(key, (req.body, etag.clone()));
                MockResponse::new(201, "")
                    .with_header("ETag", quoted(&etag))
                    .with_header("Last-Modified", LAST_MODIFIED)
            }
            "GET" | "HEAD" => {
                let Some((bytes, etag)) = guard.1.get(&key).cloned() else {
                    return MockResponse::new(404, "BlobNotFound")
                        .with_header("x-ms-error-code", "BlobNotFound");
                };
                let resp = if req.method == "HEAD" {
                    MockResponse::new(200, "")
                        .with_header("Content-Length", bytes.len().to_string())
                } else {
                    range_response(&bytes, req.header("range"))
                };
                resp.with_header("ETag", quoted(&etag))
                    .with_header("Last-Modified", LAST_MODIFIED)
            }
            "DELETE" => match guard.1.remove(&key) {
                Some(_) => MockResponse::new(202, ""),
                None => MockResponse::new(404, "BlobNotFound")
                    .with_header("x-ms-error-code", "BlobNotFound"),
            },
            _ => MockResponse::new(405, ""),
        }
    })
}

/// Checks conditional writes, ranges, listing, and deletion on `store`, then
/// runs a SQLite transaction over it.
pub fn exercise_sync_store(store: Arc<dyn SyncObjectStore>) {
    poll_immediate(exercise_async_store(&SyncAsAsyncStore(&*store)));
}

/// [`exercise_sync_store`] for an [`AsyncObjectStore`].
pub async fn exercise_async_store<S: AsyncObjectStore + ?Sized>(store: &S) {
    let meta1 = match store
        .put_conditional("cas.txt", b"v1".to_vec(), PutCondition::IfNoneMatchStar, 10)
        .await
        .expect("put1")
    {
        CasWriteOutcome::Committed(m) => m,
        other => panic!("expected Committed, got {other:?}"),
    };
    let again = store
        .put_conditional("cas.txt", b"v2".to_vec(), PutCondition::IfNoneMatchStar, 11)
        .await
        .expect("put2");
    assert!(
        matches!(again, CasWriteOutcome::PreconditionFailed { current_etag: Some(ref e) } if *e == meta1.etag),
        "{again:?}"
    );
    let stale = store
        .put_conditional(
            "cas.txt",
            b"v3".to_vec(),
            PutCondition::IfMatch("stale".to_string()),
            12,
        )
        .await
        .expect("put3");
    assert!(matches!(stale, CasWriteOutcome::PreconditionFailed { .. }));
    let ok = store
        .put_conditional(
            "cas.txt",
            b"v2".to_vec(),
            PutCondition::IfMatch(meta1.etag),
            13,
        )
        .await
        .expect("put4");
    assert!(matches!(ok, CasWriteOutcome::Committed(_)));
    assert_eq!(
        store.get_range("cas.txt", 1, 1).await.expect("range"),
        Some(b"2".to_vec())
    );
    let (bytes, _) = store
        .get_with_meta("cas.txt")
        .await
        .expect("get")
        .expect("exists");
    assert_eq!(bytes, b"v2");
    let listed = store.list_prefix("cas").await.expect("list");
    assert_eq!(listed.len(), 1);
    assert_eq!(listed[0].key, "cas.txt");
    store.delete("cas.txt").await.expect("delete");
    assert!(store.head("cas.txt").await.expect("head").is_none());
    assert!(store
        .get_range("cas.txt", 0, 4)
        .await
        .expect("range")
        .is_none());

    let mut db = LtxDatabase::new_sans_io(
        "http-store-test.db",
        NodeConfig {
            node_id: "http-node".to_string(),
            db_id: "app".to_string(),
            ..NodeConfig::default()
        },
        1_000,
    );
    db.execute_async(
        store,
        Some("main"),
        None,
        "CREATE TABLE items(id INTEGER PRIMARY KEY, name TEXT); \
         INSERT INTO items VALUES (1, 'http-ok');",
        1_010,
    )
    .await
    .expect("insert");
    let qr = db
        .execute_async(
            store,
            Some("main"),
            None,
            "SELECT name FROM items WHERE id = 1;",
            1_020,
        )
        .await
        .expect("select");
    assert_eq!(qr.rows, vec![vec![SqlValue::Text("http-ok".to_string())]]);
}

pub fn percent_decode(s: &str) -> String {
    url::form_urlencoded::parse(format!("k={}", s.replace('+', "%2B")).as_bytes())
        .next()
        .map(|(_, v)| v.into_owned())
        .unwrap_or_else(|| s.to_string())
}

/// Serves `bytes[start..=end]` for a `bytes=start-end` range header, or the
/// whole body without one.
pub fn range_response(bytes: &[u8], range: Option<&str>) -> MockResponse {
    let Some(range) = range else {
        return MockResponse::new(200, bytes.to_vec());
    };
    let r = range.trim_start_matches("bytes=");
    let (s, e) = r.split_once('-').unwrap_or(("0", ""));
    let start: usize = s.parse().unwrap_or(0);
    if start >= bytes.len() {
        return MockResponse::new(416, Vec::new());
    }
    let end: usize = e.parse().unwrap_or(bytes.len() - 1).min(bytes.len() - 1);
    MockResponse::new(206, bytes[start..=end].to_vec()).with_header(
        "Content-Range",
        format!("bytes {start}-{end}/{}", bytes.len()),
    )
}
