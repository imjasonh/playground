//! An in-memory S3 endpoint for tests: object `GET`, `HEAD`, `PUT`, and
//! `DELETE` with `Range`, `If-Match`, and `If-None-Match: *`, and paginated
//! `ListObjectsV2`.

use crate::auth::HttpMethod;
use crate::auth::SignableRequest;
use crate::browser::http::HttpResponse;
use crate::browser::http::HttpTransport;
use crate::store::BoxFuture;
use crate::store::StoreError;
use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::Mutex;

#[derive(Default)]
struct State {
    objects: BTreeMap<String, (Vec<u8>, String)>,
    next_etag: u64,
    max_keys: usize,
    list_requests: usize,
    range_requests: usize,
    required_query: Option<String>,
}

#[derive(Clone)]
pub struct MockS3 {
    bucket: String,
    state: Arc<Mutex<State>>,
}

impl MockS3 {
    pub fn new(bucket: &str) -> Self {
        Self {
            bucket: bucket.to_string(),
            state: Arc::new(Mutex::new(State {
                max_keys: 1000,
                ..State::default()
            })),
        }
    }

    fn state(&self) -> std::sync::MutexGuard<'_, State> {
        self.state.lock().expect("MockS3 mutex")
    }

    pub fn keys(&self) -> Vec<String> {
        self.state().objects.keys().cloned().collect()
    }

    pub fn set_max_keys(&self, n: usize) {
        self.state().max_keys = n;
    }

    pub fn list_requests(&self) -> usize {
        self.state().list_requests
    }

    pub fn range_requests(&self) -> usize {
        self.state().range_requests
    }

    /// Makes every request without `query` in its URL fail with `403`.
    pub fn require_query(&self, query: &str) {
        self.state().required_query = Some(query.to_string());
    }

    pub fn handle(&self, req: &SignableRequest) -> HttpResponse {
        let mut st = self.state();
        if let Some(q) = &st.required_query {
            if !req.url.contains(q.as_str()) {
                return reply(403, vec![], b"SignatureDoesNotMatch");
            }
        }
        let after_scheme = req.url.split_once("://").map_or(req.url.as_str(), |x| x.1);
        let path_and_query = after_scheme.find('/').map_or("/", |i| &after_scheme[i..]);
        let (path, query) = path_and_query
            .split_once('?')
            .unwrap_or((path_and_query, ""));
        let path = percent_decode(path.trim_start_matches('/'));
        let Some(rest) = path.strip_prefix(&self.bucket) else {
            return reply(404, vec![], b"NoSuchBucket");
        };
        let params: BTreeMap<String, String> = query
            .split('&')
            .filter(|p| !p.is_empty())
            .map(|p| {
                let (k, v) = p.split_once('=').unwrap_or((p, ""));
                (percent_decode(k), percent_decode(v))
            })
            .collect();
        if rest.is_empty() || rest == "/" {
            return list(&mut st, &params, req.method);
        }
        let key = rest.trim_start_matches('/').to_string();
        match req.method {
            HttpMethod::Get | HttpMethod::Head => {
                let Some((body, etag)) = st.objects.get(&key).cloned() else {
                    return reply(404, vec![], b"NoSuchKey");
                };
                let mut headers = vec![
                    ("ETag".to_string(), etag),
                    (
                        "Last-Modified".to_string(),
                        "Sun, 06 Nov 1994 08:49:37 GMT".to_string(),
                    ),
                ];
                if req.method == HttpMethod::Head {
                    headers.push(("Content-Length".to_string(), body.len().to_string()));
                    return reply(200, headers, b"");
                }
                let Some(range) = req.header("Range") else {
                    return reply(200, headers, &body);
                };
                st.range_requests += 1;
                let (start, end) = range
                    .strip_prefix("bytes=")
                    .and_then(|r| r.split_once('-'))
                    .and_then(|(a, b)| Some((a.parse::<usize>().ok()?, b.parse::<usize>().ok()?)))
                    .expect("mock S3 accepts only bytes=a-b ranges");
                if start >= body.len() {
                    return reply(416, vec![], b"InvalidRange");
                }
                reply(206, headers, &body[start..(end + 1).min(body.len())])
            }
            HttpMethod::Put => {
                let current = st.objects.get(&key).map(|(_, e)| e.clone());
                let ok = match (req.header("If-None-Match"), req.header("If-Match")) {
                    (Some("*"), _) => current.is_none(),
                    (_, Some(want)) => current.as_deref() == Some(want),
                    _ => true,
                };
                if !ok {
                    return reply(412, vec![], b"PreconditionFailed");
                }
                st.next_etag += 1;
                let etag = format!("\"etag-{}\"", st.next_etag);
                st.objects.insert(key, (req.body.clone(), etag.clone()));
                reply(200, vec![("ETag".to_string(), etag)], b"")
            }
            HttpMethod::Delete => {
                st.objects.remove(&key);
                reply(204, vec![], b"")
            }
            HttpMethod::Post => reply(405, vec![], b"MethodNotAllowed"),
        }
    }
}

impl HttpTransport for MockS3 {
    fn send<'a>(&'a self, req: SignableRequest) -> BoxFuture<'a, Result<HttpResponse, StoreError>> {
        Box::pin(async move { Ok(self.handle(&req)) })
    }
}

fn list(st: &mut State, params: &BTreeMap<String, String>, method: HttpMethod) -> HttpResponse {
    if method != HttpMethod::Get || params.get("list-type").map(String::as_str) != Some("2") {
        return reply(400, vec![], b"InvalidRequest");
    }
    st.list_requests += 1;
    let prefix = params.get("prefix").cloned().unwrap_or_default();
    let after = params.get("continuation-token").cloned();
    let matching: Vec<_> = st
        .objects
        .iter()
        .filter(|(k, _)| k.starts_with(&prefix) && after.as_ref().is_none_or(|a| *k > a))
        .collect();
    let page = &matching[..matching.len().min(st.max_keys)];
    let truncated = matching.len() > page.len();
    let mut xml = String::from("<?xml version=\"1.0\"?><ListBucketResult>");
    xml.push_str(&format!("<IsTruncated>{truncated}</IsTruncated>"));
    if truncated {
        let last = page.last().map(|(k, _)| k.as_str()).unwrap_or_default();
        xml.push_str(&format!(
            "<NextContinuationToken>{}</NextContinuationToken>",
            escape(last)
        ));
    }
    for (key, (body, etag)) in page {
        xml.push_str(&format!(
            "<Contents><Key>{}</Key><LastModified>2024-01-02T03:04:05.000Z</LastModified>\
             <ETag>{}</ETag><Size>{}</Size></Contents>",
            escape(key),
            escape(etag),
            body.len()
        ));
    }
    xml.push_str("</ListBucketResult>");
    reply(200, vec![], xml.as_bytes())
}

fn reply(status: u16, headers: Vec<(String, String)>, body: &[u8]) -> HttpResponse {
    HttpResponse {
        status,
        headers,
        body: body.to_vec(),
    }
}

fn escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

fn percent_decode(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            let hex = std::str::from_utf8(&bytes[i + 1..i + 3]).unwrap_or("");
            if let Ok(b) = u8::from_str_radix(hex, 16) {
                out.push(b);
                i += 3;
                continue;
            }
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}
