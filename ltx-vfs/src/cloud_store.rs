//! HTTP object stores for Google Cloud Storage (GCS) and Amazon S3 /
//! S3-compatible object stores (R2, MinIO, Tigris), parameterized over
//! [`crate::auth::AuthProvider`] and an [`HttpTransport`].
//!
//! Each store builds requests and parses responses once, in async methods
//! that are generic over the transport. [`UreqTransport`] finishes every
//! request before it returns the future, so the [`SyncObjectStore`] impls run
//! those methods with [`crate::store::poll_immediate`]. The `async-http`
//! feature adds a transport that runs the same methods without blocking.

use crate::auth::AuthError;
use crate::auth::AuthProvider;
use crate::auth::GcsAdcAuth;
use crate::auth::HttpMethod;
use crate::auth::NoAuth;
use crate::auth::S3SigV4Auth;
use crate::auth::SignableRequest;
use crate::protocol::TRACEPARENT_HEADER;
use crate::snapshot_store::SnapshotStore;
use crate::store::BoxFuture;
use crate::store::CasWriteOutcome;
use crate::store::FsObjectStore;
use crate::store::MemObjectStore;
use crate::store::ObjectMeta;
use crate::store::PutCondition;
use crate::store::StoreError;
use crate::store::SyncObjectStore;
use crate::trace::RequestSpan;
use crate::trace::TraceScope;
use serde::Deserialize;
use std::io::Read as _;
use std::sync::Arc;
use std::time::Duration;
use std::time::SystemTime;
use std::time::UNIX_EPOCH;

const DEFAULT_GCS_ENDPOINT: &str = "https://storage.googleapis.com";
pub(crate) const DEFAULT_HTTP_TIMEOUT_SECS: u64 = 30;

pub(crate) fn now_unix_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

fn now_unix_micros() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_micros() as u64)
        .unwrap_or(0)
}

pub(crate) fn now_unix_ms() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as i64)
        .unwrap_or(0)
}

pub(crate) fn map_auth_err(err: AuthError) -> StoreError {
    match err {
        AuthError::TokenExchange(m) => StoreError::Transient(format!("auth: {m}")),
        other => StoreError::Permanent(format!("auth: {other}")),
    }
}

/// Response returned by an [`HttpTransport`].
#[derive(Debug, Clone)]
pub struct HttpResponse {
    pub status: u16,
    pub headers: Vec<(String, String)>,
    pub body: Vec<u8>,
}

impl HttpResponse {
    /// Returns the first header value matching `name` (ASCII case-insensitive).
    pub fn header(&self, name: &str) -> Option<&str> {
        self.headers
            .iter()
            .find(|(k, _)| k.eq_ignore_ascii_case(name))
            .map(|(_, v)| v.as_str())
    }

    pub fn is_success(&self) -> bool {
        (200..300).contains(&self.status)
    }

    /// Returns the `ETag` header without surrounding quotes.
    pub(crate) fn etag(&self) -> Option<String> {
        self.header("etag").map(|s| s.trim_matches('"').to_string())
    }

    pub(crate) fn text(&self) -> std::borrow::Cow<'_, str> {
        String::from_utf8_lossy(&self.body)
    }
}

/// Returns the start of a response body, for an error message.
pub(crate) fn body_snippet(body: &[u8]) -> std::borrow::Cow<'_, str> {
    String::from_utf8_lossy(&body[..body.len().min(256)])
}

/// Returns `url` without its query and fragment, which can hold a signature
/// or token.
pub(crate) fn redact_url(url: &str) -> &str {
    url.split(['?', '#']).next().unwrap_or(url)
}

/// Error from [`blocking_send`]. Messages name the URL without its query.
pub(crate) enum SendError {
    /// The host didn't answer: its name didn't resolve, or the connection
    /// was refused or timed out.
    Unreachable(String),
    Other(String),
}

impl SendError {
    pub(crate) fn into_message(self) -> String {
        match self {
            Self::Unreachable(m) | Self::Other(m) => m,
        }
    }
}

/// Sends one request on `agent` and returns the response for every status,
/// including errors. `timeout` overrides the agent's timeout.
pub(crate) fn blocking_send(
    agent: &ureq::Agent,
    method: HttpMethod,
    url: &str,
    headers: &[(String, String)],
    body: &[u8],
    timeout: Option<Duration>,
) -> Result<HttpResponse, SendError> {
    let mut req = agent.request(method.as_str(), url);
    if let Some(t) = timeout {
        req = req.timeout(t);
    }
    for (k, v) in headers {
        // `ureq` sets `Host` from the URL; a second Host header is invalid.
        if !k.eq_ignore_ascii_case("host") {
            req = req.set(k, v);
        }
    }
    let result = if body.is_empty() && !matches!(method, HttpMethod::Put | HttpMethod::Post) {
        req.call()
    } else {
        req.send_bytes(body)
    };
    let label = format!("{} {}", method.as_str(), redact_url(url));
    let resp = match result {
        Ok(r) | Err(ureq::Error::Status(_, r)) => r,
        // The transport error's own message starts with the full URL.
        Err(ureq::Error::Transport(t)) => {
            let mut msg = format!("{label}: {}", t.kind());
            if let Some(m) = t.message() {
                msg = format!("{msg}: {m}");
            }
            if let Some(source) = std::error::Error::source(&t) {
                msg = format!("{msg}: {source}");
            }
            return Err(match t.kind() {
                ureq::ErrorKind::Dns | ureq::ErrorKind::ConnectionFailed | ureq::ErrorKind::Io => {
                    SendError::Unreachable(msg)
                }
                _ => SendError::Other(msg),
            });
        }
    };
    let status = resp.status();
    let headers = resp
        .headers_names()
        .into_iter()
        .filter_map(|name| {
            let value = resp.header(&name)?.to_string();
            Some((name, value))
        })
        .collect();
    let mut body = Vec::new();
    if method != HttpMethod::Head {
        resp.into_reader()
            .read_to_end(&mut body)
            .map_err(|e| SendError::Other(format!("{label}: read body: {e}")))?;
    }
    Ok(HttpResponse {
        status,
        headers,
        body,
    })
}

/// Sends HTTP requests for the object stores in this module.
pub trait HttpTransport: Send + Sync {
    /// Authorizes `req` with `auth` at the current time and sends it.
    ///
    /// Every HTTP status, including errors, comes back as an
    /// [`HttpResponse`]. Connection failures are [`StoreError::Transient`].
    fn send<'a>(
        &'a self,
        auth: &'a Arc<dyn AuthProvider>,
        req: SignableRequest,
    ) -> BoxFuture<'a, Result<HttpResponse, StoreError>>;
}

/// Blocking [`HttpTransport`] built on `ureq`. Its futures are ready when
/// [`HttpTransport::send`] returns.
#[derive(Clone)]
pub struct UreqTransport {
    agent: ureq::Agent,
    trace: Option<TraceScope>,
}

impl UreqTransport {
    pub fn new() -> Self {
        Self::with_agent(
            ureq::AgentBuilder::new()
                .timeout(Duration::from_secs(DEFAULT_HTTP_TIMEOUT_SECS))
                .build(),
        )
    }

    pub fn with_agent(agent: ureq::Agent) -> Self {
        Self { agent, trace: None }
    }

    /// Sends a child `traceparent` of the query in progress in `scope` with
    /// each request, before auth signs it, and records the request with
    /// [`TraceScope::record_request`].
    pub fn with_trace(mut self, scope: TraceScope) -> Self {
        self.trace = Some(scope);
        self
    }

    fn execute(
        &self,
        auth: &dyn AuthProvider,
        mut req: SignableRequest,
    ) -> Result<HttpResponse, StoreError> {
        let Some((scope, context)) = self
            .trace
            .as_ref()
            .and_then(|scope| Some((scope, scope.request_context()?)))
        else {
            return self.send_once(auth, req);
        };
        req.set_header(TRACEPARENT_HEADER, context.to_string());
        let method = req.method.as_str().to_string();
        let url = req.url.split('?').next().unwrap_or_default().to_string();
        let start_micros = now_unix_micros();
        let result = self.send_once(auth, req);
        scope.record_request(RequestSpan {
            span_id: context.span_id_hex(),
            method,
            url,
            status: result.as_ref().ok().map(|r| r.status),
            error: result.as_ref().err().map(ToString::to_string),
            start_micros,
            end_micros: now_unix_micros(),
        });
        result
    }

    fn send_once(
        &self,
        auth: &dyn AuthProvider,
        mut req: SignableRequest,
    ) -> Result<HttpResponse, StoreError> {
        auth.authorize(&mut req, now_unix_secs())
            .map_err(map_auth_err)?;
        blocking_send(
            &self.agent,
            req.method,
            &req.url,
            &req.headers,
            &req.body,
            None,
        )
        .map_err(|e| StoreError::Transient(e.into_message()))
    }
}

impl Default for UreqTransport {
    fn default() -> Self {
        Self::new()
    }
}

impl HttpTransport for UreqTransport {
    fn send<'a>(
        &'a self,
        auth: &'a Arc<dyn AuthProvider>,
        req: SignableRequest,
    ) -> BoxFuture<'a, Result<HttpResponse, StoreError>> {
        Box::pin(std::future::ready(self.execute(auth.as_ref(), req)))
    }
}

/// Implements [`SyncObjectStore`] for `$store<UreqTransport>` and
/// [`crate::store::AsyncObjectStore`] for `$store<T>` over the store's
/// `op_*` methods.
macro_rules! http_object_store_impls {
    ($store:ident) => {
        impl $crate::store::SyncObjectStore for $store<$crate::cloud_store::UreqTransport> {
            fn get_with_meta(
                &self,
                key: &str,
            ) -> Result<$crate::store::StoredObjectOpt, $crate::store::StoreError> {
                $crate::store::poll_immediate(self.op_get_with_meta(key))
            }

            fn get_range(
                &self,
                key: &str,
                offset: u64,
                len: u64,
            ) -> Result<Option<Vec<u8>>, $crate::store::StoreError> {
                $crate::store::poll_immediate(self.op_get_range(key, offset, len))
            }

            fn head(
                &self,
                key: &str,
            ) -> Result<Option<$crate::store::ObjectMeta>, $crate::store::StoreError> {
                $crate::store::poll_immediate(self.op_head(key))
            }

            fn put_conditional(
                &self,
                key: &str,
                data: Vec<u8>,
                condition: $crate::store::PutCondition,
                now_ms: i64,
            ) -> Result<$crate::store::CasWriteOutcome, $crate::store::StoreError> {
                $crate::store::poll_immediate(self.op_put(key, data, condition, now_ms))
            }

            fn delete(&self, key: &str) -> Result<(), $crate::store::StoreError> {
                $crate::store::poll_immediate(self.op_delete(key))
            }

            fn list_prefix(
                &self,
                prefix: &str,
            ) -> Result<Vec<$crate::store::ObjectMeta>, $crate::store::StoreError> {
                $crate::store::poll_immediate(self.op_list(prefix))
            }
        }

        impl<T: $crate::cloud_store::HttpTransport> $crate::store::AsyncObjectStore for $store<T> {
            fn get_with_meta<'a>(
                &'a self,
                key: &'a str,
            ) -> $crate::store::BoxFuture<
                'a,
                Result<$crate::store::StoredObjectOpt, $crate::store::StoreError>,
            > {
                Box::pin(self.op_get_with_meta(key))
            }

            fn get_range<'a>(
                &'a self,
                key: &'a str,
                offset: u64,
                len: u64,
            ) -> $crate::store::BoxFuture<'a, Result<Option<Vec<u8>>, $crate::store::StoreError>>
            {
                Box::pin(self.op_get_range(key, offset, len))
            }

            fn head<'a>(
                &'a self,
                key: &'a str,
            ) -> $crate::store::BoxFuture<
                'a,
                Result<Option<$crate::store::ObjectMeta>, $crate::store::StoreError>,
            > {
                Box::pin(self.op_head(key))
            }

            fn put_conditional<'a>(
                &'a self,
                key: &'a str,
                data: Vec<u8>,
                condition: $crate::store::PutCondition,
                now_ms: i64,
            ) -> $crate::store::BoxFuture<
                'a,
                Result<$crate::store::CasWriteOutcome, $crate::store::StoreError>,
            > {
                Box::pin(self.op_put(key, data, condition, now_ms))
            }

            fn delete<'a>(
                &'a self,
                key: &'a str,
            ) -> $crate::store::BoxFuture<'a, Result<(), $crate::store::StoreError>> {
                Box::pin(self.op_delete(key))
            }

            fn list_prefix<'a>(
                &'a self,
                prefix: &'a str,
            ) -> $crate::store::BoxFuture<
                'a,
                Result<Vec<$crate::store::ObjectMeta>, $crate::store::StoreError>,
            > {
                Box::pin(self.op_list(prefix))
            }
        }
    };
}

pub(crate) use http_object_store_impls;

pub(crate) fn classify_http_error(op: &str, status: u16, body: &[u8]) -> StoreError {
    let msg = format!("{op} failed with HTTP {status}: {}", body_snippet(body));
    if status == 429 || status >= 500 || status == 408 {
        StoreError::Transient(msg)
    } else {
        StoreError::Permanent(msg)
    }
}

pub(crate) fn percent_encode_component(input: &str) -> String {
    const HEX: &[u8; 16] = b"0123456789ABCDEF";
    let mut out = String::with_capacity(input.len());
    for &b in input.as_bytes() {
        let unreserved = b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~');
        if unreserved {
            out.push(b as char);
        } else {
            out.push('%');
            out.push(HEX[(b >> 4) as usize] as char);
            out.push(HEX[(b & 0x0f) as usize] as char);
        }
    }
    out
}

pub(crate) fn percent_encode_path(input: &str) -> String {
    input
        .split('/')
        .map(percent_encode_component)
        .collect::<Vec<_>>()
        .join("/")
}

pub(crate) fn normalize_prefix(prefix: &str) -> String {
    let trimmed = prefix.trim_matches('/');
    if trimmed.is_empty() {
        String::new()
    } else {
        format!("{trimmed}/")
    }
}

/// Prepends a normalized store prefix (empty or ending in `/`) to `key`.
pub(crate) fn join_prefix(prefix: &str, key: &str) -> String {
    format!("{prefix}{key}")
}

/// Removes a normalized store prefix from a listed object name.
pub(crate) fn strip_key_prefix(prefix: &str, full_key: &str) -> String {
    full_key
        .strip_prefix(prefix)
        .unwrap_or(full_key)
        .to_string()
}

pub(crate) fn range_header(offset: u64, len: u64) -> String {
    let end = offset.saturating_add(len).saturating_sub(1);
    format!("bytes={offset}-{end}")
}

/// Returns `None` for a 404 and an error for any other failure status.
fn found(op: &str, resp: HttpResponse) -> Result<Option<HttpResponse>, StoreError> {
    match resp.status {
        404 => Ok(None),
        _ if resp.is_success() => Ok(Some(resp)),
        status => Err(classify_http_error(op, status, &resp.body)),
    }
}

/// Reads the answer to a GET with a [`range_header`]. A server or proxy that
/// ignores `Range` answers 200 with the whole object, so the range is cut
/// from it here.
fn range_body(
    op: &str,
    resp: HttpResponse,
    offset: u64,
    len: u64,
) -> Result<Option<Vec<u8>>, StoreError> {
    match resp.status {
        416 => Ok(Some(Vec::new())),
        200 => {
            let mut body = resp.body;
            let start = usize::try_from(offset).map_or(body.len(), |o| o.min(body.len()));
            let end = usize::try_from(len)
                .map_or(body.len(), |l| start.saturating_add(l).min(body.len()));
            body.truncate(end);
            body.drain(..start);
            Ok(Some(body))
        }
        _ => Ok(found(op, resp)?.map(|r| r.body)),
    }
}

/// Days since 1970-01-01 for a proleptic Gregorian date (Howard Hinnant's
/// days-from-civil algorithm).
pub(crate) fn days_from_civil(year: i64, month: u32, day: u32) -> i64 {
    let y = if month <= 2 { year - 1 } else { year };
    let era = if y >= 0 { y } else { y - 399 } / 400;
    let yoe = (y - era * 400) as u64;
    let m_adj = if month > 2 { month - 3 } else { month + 9 } as u64;
    let doy = (153 * m_adj + 2) / 5 + (day as u64) - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + (doe as i64) - 719_468
}

/// Parses an RFC 3339 timestamp (`YYYY-MM-DDTHH:MM:SS(.frac)?Z`) into Unix milliseconds.
pub(crate) fn parse_rfc3339_ms(input: &str) -> Option<i64> {
    let bytes = input.as_bytes();
    if bytes.len() < 20 || bytes[4] != b'-' || bytes[7] != b'-' || bytes[10] != b'T' {
        return None;
    }
    let year: i64 = input.get(0..4)?.parse().ok()?;
    let month: u32 = input.get(5..7)?.parse().ok()?;
    let day: u32 = input.get(8..10)?.parse().ok()?;
    let hour: i64 = input.get(11..13)?.parse().ok()?;
    let minute: i64 = input.get(14..16)?.parse().ok()?;
    let second: i64 = input.get(17..19)?.parse().ok()?;
    let days = days_from_civil(year, month, day);
    let secs = days * 86_400 + hour * 3_600 + minute * 60 + second;
    Some(secs * 1_000)
}

/// Parses an HTTP date (RFC 1123, `Tue, 15 Dec 2026 12:00:00 GMT`) into Unix
/// milliseconds.
pub(crate) fn parse_http_date_ms(input: &str) -> Option<i64> {
    const MONTHS: [&str; 12] = [
        "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
    ];
    let mut parts = input.split_whitespace();
    let _weekday = parts.next()?;
    let day: u32 = parts.next()?.parse().ok()?;
    let month_name = parts.next()?;
    let month = MONTHS.iter().position(|m| *m == month_name)? as u32 + 1;
    let year: i64 = parts.next()?.parse().ok()?;
    let mut hms = parts.next()?.split(':');
    let hour: i64 = hms.next()?.parse().ok()?;
    let minute: i64 = hms.next()?.parse().ok()?;
    let second: i64 = hms.next()?.parse().ok()?;
    if parts.next()? != "GMT" {
        return None;
    }
    let days = days_from_civil(year, month, day);
    Some((days * 86_400 + hour * 3_600 + minute * 60 + second) * 1_000)
}

pub(crate) fn xml_unescape(input: &str) -> String {
    input
        .replace("&quot;", "\"")
        .replace("&apos;", "'")
        .replace("&lt;", "<")
        .replace("&gt;", ">")
        .replace("&amp;", "&")
}

pub(crate) fn extract_xml_tag<'a>(xml: &'a str, tag: &str) -> Option<&'a str> {
    let open = format!("<{tag}>");
    let close = format!("</{tag}>");
    let start = xml.find(&open)? + open.len();
    let end = xml[start..].find(&close)? + start;
    Some(&xml[start..end])
}

/// Returns the contents of each `<tag>...</tag>` block in `xml`.
pub(crate) fn xml_blocks<'a>(xml: &'a str, tag: &str) -> Vec<&'a str> {
    let open = format!("<{tag}>");
    let close = format!("</{tag}>");
    let mut out = Vec::new();
    let mut rest = xml;
    while let Some(start) = rest.find(&open) {
        let after = &rest[start + open.len()..];
        let Some(end) = after.find(&close) else {
            break;
        };
        out.push(&after[..end]);
        rest = &after[end + close.len()..];
    }
    out
}

/// Configuration for [`GcsStore`].
#[derive(Debug, Clone)]
pub struct GcsConfig {
    pub bucket: String,
    pub prefix: String,
    pub endpoint: String,
}

impl GcsConfig {
    pub fn new(bucket: impl Into<String>, prefix: impl Into<String>) -> Self {
        let endpoint = gcs_emulator_host()
            .map(|h| {
                if h.starts_with("http://") || h.starts_with("https://") {
                    h
                } else {
                    format!("http://{h}")
                }
            })
            .unwrap_or_else(|| DEFAULT_GCS_ENDPOINT.to_string());
        Self {
            bucket: bucket.into(),
            prefix: normalize_prefix(&prefix.into()),
            endpoint: endpoint.trim_end_matches('/').to_string(),
        }
    }

    pub fn with_endpoint(mut self, endpoint: impl Into<String>) -> Self {
        self.endpoint = endpoint.into().trim_end_matches('/').to_string();
        self
    }
}

/// Google Cloud Storage store using the GCS JSON API and any [`AuthProvider`].
///
/// Uses GCS object `generation` as the conditional CAS token (`ObjectMeta.etag`)
/// with `ifGenerationMatch=0` for [`PutCondition::IfNoneMatchStar`] and
/// `ifGenerationMatch=<generation>` for [`PutCondition::IfMatch`].
pub struct GcsStore<T = UreqTransport> {
    cfg: GcsConfig,
    auth: Arc<dyn AuthProvider>,
    transport: T,
}

/// Blocking [`GcsStore`], a [`SyncObjectStore`].
pub type GcsObjectStore = GcsStore<UreqTransport>;

#[derive(Debug, Deserialize)]
struct GcsObjectResource {
    name: String,
    #[serde(default)]
    generation: Option<String>,
    #[serde(default)]
    etag: Option<String>,
    #[serde(default)]
    size: Option<String>,
    #[serde(default)]
    updated: Option<String>,
}

#[derive(Debug, Deserialize)]
struct GcsListResponse {
    #[serde(default)]
    items: Vec<GcsObjectResource>,
    #[serde(default, rename = "nextPageToken")]
    next_page_token: Option<String>,
}

/// Returns [`NoAuth`] when `STORAGE_EMULATOR_HOST` is set, otherwise
/// [`GcsAdcAuth::from_env`].
pub(crate) fn gcs_auth_from_env() -> Arc<dyn AuthProvider> {
    match gcs_emulator_host() {
        Some(_) => Arc::new(NoAuth),
        None => Arc::new(GcsAdcAuth::from_env()),
    }
}

fn gcs_emulator_host() -> Option<String> {
    std::env::var("STORAGE_EMULATOR_HOST")
        .ok()
        .filter(|v| !v.trim().is_empty())
}

impl GcsStore<UreqTransport> {
    pub fn new(cfg: GcsConfig, auth: Arc<dyn AuthProvider>) -> Self {
        Self::with_transport(cfg, auth, UreqTransport::new())
    }

    /// Creates a [`GcsObjectStore`] using `STORAGE_EMULATOR_HOST` (if set, with
    /// [`NoAuth`]) or [`GcsAdcAuth::from_env`].
    pub fn from_env(bucket: impl Into<String>, prefix: impl Into<String>) -> Self {
        Self::new(GcsConfig::new(bucket, prefix), gcs_auth_from_env())
    }
}

impl<T: HttpTransport> GcsStore<T> {
    pub fn with_transport(cfg: GcsConfig, auth: Arc<dyn AuthProvider>, transport: T) -> Self {
        Self {
            cfg,
            auth,
            transport,
        }
    }

    async fn send(&self, req: SignableRequest) -> Result<HttpResponse, StoreError> {
        self.transport.send(&self.auth, req).await
    }

    fn object_url(&self, full_key: &str, query: Option<&str>) -> String {
        let bucket = percent_encode_component(&self.cfg.bucket);
        let obj = percent_encode_component(full_key);
        match query {
            Some(q) => format!("{}/storage/v1/b/{bucket}/o/{obj}?{q}", self.cfg.endpoint),
            None => format!("{}/storage/v1/b/{bucket}/o/{obj}", self.cfg.endpoint),
        }
    }

    fn resource_to_meta(&self, res: GcsObjectResource) -> ObjectMeta {
        let etag = res
            .generation
            .or(res.etag)
            .unwrap_or_else(|| "0".to_string());
        let size = res
            .size
            .as_deref()
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(0);
        let last_modified_ms = res
            .updated
            .as_deref()
            .and_then(parse_rfc3339_ms)
            .unwrap_or_else(now_unix_ms);
        ObjectMeta {
            key: strip_key_prefix(&self.cfg.prefix, &res.name),
            etag,
            size,
            last_modified_ms,
        }
    }

    fn generation_header(resp: &HttpResponse) -> Option<String> {
        resp.header("x-goog-generation")
            .or_else(|| resp.header("etag"))
            .map(|s| s.trim_matches('"').to_string())
    }

    async fn op_get_with_meta(
        &self,
        key: &str,
    ) -> Result<Option<(Vec<u8>, ObjectMeta)>, StoreError> {
        let full = join_prefix(&self.cfg.prefix, key);
        let url = self.object_url(&full, Some("alt=media"));
        let req = SignableRequest::new(HttpMethod::Get, url);
        let Some(resp) = found("GCS GET", self.send(req).await?)? else {
            return Ok(None);
        };
        let etag = Self::generation_header(&resp).unwrap_or_else(|| "0".to_string());
        let meta = ObjectMeta {
            key: key.to_string(),
            etag,
            size: resp.body.len() as u64,
            last_modified_ms: now_unix_ms(),
        };
        Ok(Some((resp.body, meta)))
    }

    async fn op_get_range(
        &self,
        key: &str,
        offset: u64,
        len: u64,
    ) -> Result<Option<Vec<u8>>, StoreError> {
        if len == 0 {
            return Ok(self.op_head(key).await?.map(|_| Vec::new()));
        }
        let full = join_prefix(&self.cfg.prefix, key);
        let url = self.object_url(&full, Some("alt=media"));
        let mut req = SignableRequest::new(HttpMethod::Get, url);
        req.set_header("Range", range_header(offset, len));
        range_body("GCS GET Range", self.send(req).await?, offset, len)
    }

    async fn op_head(&self, key: &str) -> Result<Option<ObjectMeta>, StoreError> {
        let full = join_prefix(&self.cfg.prefix, key);
        let url = self.object_url(&full, None);
        let req = SignableRequest::new(HttpMethod::Get, url);
        let Some(resp) = found("GCS HEAD", self.send(req).await?)? else {
            return Ok(None);
        };
        let res: GcsObjectResource = serde_json::from_slice(&resp.body)
            .map_err(|e| StoreError::Permanent(format!("GCS metadata JSON parse: {e}")))?;
        Ok(Some(self.resource_to_meta(res)))
    }

    async fn op_put(
        &self,
        key: &str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> Result<CasWriteOutcome, StoreError> {
        let full = join_prefix(&self.cfg.prefix, key);
        let bucket = percent_encode_component(&self.cfg.bucket);
        let obj = percent_encode_component(&full);
        let mut url = format!(
            "{}/upload/storage/v1/b/{bucket}/o?uploadType=media&name={obj}",
            self.cfg.endpoint
        );
        match &condition {
            PutCondition::Unconditional => {}
            PutCondition::IfNoneMatchStar => url.push_str("&ifGenerationMatch=0"),
            PutCondition::IfMatch(gen) => {
                url.push_str("&ifGenerationMatch=");
                url.push_str(&percent_encode_component(gen.trim_matches('"')));
            }
        }
        let data_len = data.len() as u64;
        let mut req = SignableRequest::new(HttpMethod::Post, url).with_body(data);
        req.set_header("Content-Type", "application/octet-stream");
        let resp = self.send(req).await?;
        if resp.status == 412 {
            let current_etag = self.op_head(key).await.ok().flatten().map(|m| m.etag);
            return Ok(CasWriteOutcome::PreconditionFailed { current_etag });
        }
        if !resp.is_success() {
            return Err(classify_http_error("GCS PUT", resp.status, &resp.body));
        }
        let meta = if let Ok(res) = serde_json::from_slice::<GcsObjectResource>(&resp.body) {
            self.resource_to_meta(res)
        } else {
            ObjectMeta {
                key: key.to_string(),
                etag: Self::generation_header(&resp).unwrap_or_else(|| "1".to_string()),
                size: data_len,
                last_modified_ms: now_ms,
            }
        };
        Ok(CasWriteOutcome::Committed(meta))
    }

    async fn op_delete(&self, key: &str) -> Result<(), StoreError> {
        let full = join_prefix(&self.cfg.prefix, key);
        let url = self.object_url(&full, None);
        let req = SignableRequest::new(HttpMethod::Delete, url);
        found("GCS DELETE", self.send(req).await?).map(drop)
    }

    async fn op_list(&self, prefix: &str) -> Result<Vec<ObjectMeta>, StoreError> {
        let full_prefix = join_prefix(&self.cfg.prefix, prefix);
        let bucket = percent_encode_component(&self.cfg.bucket);
        let mut out = Vec::new();
        let mut page_token: Option<String> = None;
        loop {
            let mut url = format!(
                "{}/storage/v1/b/{bucket}/o?prefix={}",
                self.cfg.endpoint,
                percent_encode_component(&full_prefix)
            );
            if let Some(tok) = &page_token {
                url.push_str("&pageToken=");
                url.push_str(&percent_encode_component(tok));
            }
            let resp = self
                .send(SignableRequest::new(HttpMethod::Get, url))
                .await?;
            if !resp.is_success() {
                return Err(classify_http_error("GCS LIST", resp.status, &resp.body));
            }
            let page: GcsListResponse = serde_json::from_slice(&resp.body)
                .map_err(|e| StoreError::Permanent(format!("GCS list JSON parse: {e}")))?;
            for item in page.items {
                out.push(self.resource_to_meta(item));
            }
            match page.next_page_token {
                Some(tok) if !tok.is_empty() => page_token = Some(tok),
                _ => break,
            }
        }
        out.sort_by(|a, b| a.key.cmp(&b.key));
        Ok(out)
    }
}

http_object_store_impls!(GcsStore);

/// Configuration for [`S3Store`].
#[derive(Debug, Clone)]
pub struct S3Config {
    pub bucket: String,
    pub prefix: String,
    pub endpoint: String,
    /// When `true`, requests use `<endpoint>/<bucket>/<key>`.
    /// When `false`, requests use `https://<bucket>.<host>/<key>`.
    pub path_style: bool,
}

impl S3Config {
    pub fn from_env(bucket: impl Into<String>, prefix: impl Into<String>) -> Self {
        let bucket = bucket.into();
        let (endpoint, path_style) = match crate::auth::s3_endpoint_from_env() {
            Some(ep) => (ep.trim_end_matches('/').to_string(), true),
            None => (
                format!(
                    "https://s3.{}.amazonaws.com",
                    crate::auth::region_from_env()
                ),
                false,
            ),
        };
        Self {
            bucket,
            prefix: normalize_prefix(&prefix.into()),
            endpoint,
            path_style,
        }
    }

    pub fn with_endpoint(mut self, endpoint: impl Into<String>, path_style: bool) -> Self {
        self.endpoint = endpoint.into().trim_end_matches('/').to_string();
        self.path_style = path_style;
        self
    }
}

/// Amazon S3 / R2 / MinIO store parameterized over any [`AuthProvider`].
pub struct S3Store<T = UreqTransport> {
    cfg: S3Config,
    auth: Arc<dyn AuthProvider>,
    transport: T,
}

/// Blocking [`S3Store`], a [`SyncObjectStore`].
pub type S3ObjectStore = S3Store<UreqTransport>;

impl S3Store<UreqTransport> {
    pub fn new(cfg: S3Config, auth: Arc<dyn AuthProvider>) -> Self {
        Self::with_transport(cfg, auth, UreqTransport::new())
    }

    /// Creates an [`S3ObjectStore`] from standard AWS settings: `AWS_REGION`,
    /// `AWS_ENDPOINT_URL_S3` or `AWS_ENDPOINT_URL`, and credentials from
    /// [`S3SigV4Auth::from_env`].
    pub fn from_env(bucket: impl Into<String>, prefix: impl Into<String>) -> Self {
        let cfg = S3Config::from_env(bucket, prefix);
        let auth: Arc<dyn AuthProvider> = Arc::new(S3SigV4Auth::from_env());
        Self::new(cfg, auth)
    }
}

impl<T: HttpTransport> S3Store<T> {
    pub fn with_transport(cfg: S3Config, auth: Arc<dyn AuthProvider>, transport: T) -> Self {
        Self {
            cfg,
            auth,
            transport,
        }
    }

    async fn send(&self, req: SignableRequest) -> Result<HttpResponse, StoreError> {
        self.transport.send(&self.auth, req).await
    }

    fn bucket_base_url(&self) -> String {
        if self.cfg.path_style {
            format!(
                "{}/{}",
                self.cfg.endpoint,
                percent_encode_component(&self.cfg.bucket)
            )
        } else if let Some(rest) = self.cfg.endpoint.strip_prefix("https://") {
            format!("https://{}.{rest}", self.cfg.bucket)
        } else if let Some(rest) = self.cfg.endpoint.strip_prefix("http://") {
            format!("http://{}.{rest}", self.cfg.bucket)
        } else {
            format!(
                "{}/{}",
                self.cfg.endpoint,
                percent_encode_component(&self.cfg.bucket)
            )
        }
    }

    fn object_url(&self, key: &str) -> String {
        let full = join_prefix(&self.cfg.prefix, key);
        format!("{}/{}", self.bucket_base_url(), percent_encode_path(&full))
    }

    async fn op_get_with_meta(
        &self,
        key: &str,
    ) -> Result<Option<(Vec<u8>, ObjectMeta)>, StoreError> {
        let req = SignableRequest::new(HttpMethod::Get, self.object_url(key));
        let Some(resp) = found("S3 GET", self.send(req).await?)? else {
            return Ok(None);
        };
        let meta = ObjectMeta {
            key: key.to_string(),
            etag: resp.etag().unwrap_or_default(),
            size: resp.body.len() as u64,
            last_modified_ms: now_unix_ms(),
        };
        Ok(Some((resp.body, meta)))
    }

    async fn op_get_range(
        &self,
        key: &str,
        offset: u64,
        len: u64,
    ) -> Result<Option<Vec<u8>>, StoreError> {
        if len == 0 {
            return Ok(self.op_head(key).await?.map(|_| Vec::new()));
        }
        let mut req = SignableRequest::new(HttpMethod::Get, self.object_url(key));
        req.set_header("Range", range_header(offset, len));
        range_body("S3 GET Range", self.send(req).await?, offset, len)
    }

    async fn op_head(&self, key: &str) -> Result<Option<ObjectMeta>, StoreError> {
        let req = SignableRequest::new(HttpMethod::Head, self.object_url(key));
        let Some(resp) = found("S3 HEAD", self.send(req).await?)? else {
            return Ok(None);
        };
        let size = resp
            .header("content-length")
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(0);
        Ok(Some(ObjectMeta {
            key: key.to_string(),
            etag: resp.etag().unwrap_or_default(),
            size,
            last_modified_ms: now_unix_ms(),
        }))
    }

    async fn op_put(
        &self,
        key: &str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> Result<CasWriteOutcome, StoreError> {
        let size = data.len() as u64;
        let mut req = SignableRequest::new(HttpMethod::Put, self.object_url(key)).with_body(data);
        req.set_header("Content-Type", "application/octet-stream");
        match &condition {
            PutCondition::Unconditional => {}
            PutCondition::IfNoneMatchStar => req.set_header("If-None-Match", "*"),
            PutCondition::IfMatch(etag) => {
                req.set_header("If-Match", format!("\"{}\"", etag.trim_matches('"')));
            }
        }
        let resp = self.send(req).await?;
        if resp.status == 412 || resp.status == 409 {
            let current_etag = self.op_head(key).await.ok().flatten().map(|m| m.etag);
            return Ok(CasWriteOutcome::PreconditionFailed { current_etag });
        }
        if !resp.is_success() {
            return Err(classify_http_error("S3 PUT", resp.status, &resp.body));
        }
        Ok(CasWriteOutcome::Committed(ObjectMeta {
            key: key.to_string(),
            etag: resp.etag().unwrap_or_default(),
            size,
            last_modified_ms: now_ms,
        }))
    }

    async fn op_delete(&self, key: &str) -> Result<(), StoreError> {
        let req = SignableRequest::new(HttpMethod::Delete, self.object_url(key));
        found("S3 DELETE", self.send(req).await?).map(drop)
    }

    async fn op_list(&self, prefix: &str) -> Result<Vec<ObjectMeta>, StoreError> {
        let full_prefix = join_prefix(&self.cfg.prefix, prefix);
        let mut out = Vec::new();
        let mut token: Option<String> = None;
        loop {
            let mut url = format!(
                "{}/?list-type=2&prefix={}",
                self.bucket_base_url(),
                percent_encode_component(&full_prefix)
            );
            if let Some(tok) = &token {
                url.push_str("&continuation-token=");
                url.push_str(&percent_encode_component(tok));
            }
            let resp = self
                .send(SignableRequest::new(HttpMethod::Get, url))
                .await?;
            if !resp.is_success() {
                return Err(classify_http_error("S3 LIST", resp.status, &resp.body));
            }
            let xml = String::from_utf8_lossy(&resp.body);
            let (mut items, next_tok) = parse_s3_list_v2_xml(&xml);
            for item in &mut items {
                item.key = strip_key_prefix(&self.cfg.prefix, &item.key);
            }
            out.extend(items);
            match next_tok {
                Some(tok) if !tok.is_empty() => token = Some(tok),
                _ => break,
            }
        }
        out.sort_by(|a, b| a.key.cmp(&b.key));
        Ok(out)
    }
}

http_object_store_impls!(S3Store);

fn parse_s3_list_v2_xml(xml: &str) -> (Vec<ObjectMeta>, Option<String>) {
    let mut items = Vec::new();
    for block in xml_blocks(xml, "Contents") {
        let Some(key) = extract_xml_tag(block, "Key") else {
            continue;
        };
        let etag = extract_xml_tag(block, "ETag")
            .map(xml_unescape)
            .map(|s| s.trim_matches('"').to_string())
            .unwrap_or_default();
        let size = extract_xml_tag(block, "Size")
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(0);
        // An unknown time counts as new, so garbage collection keeps the object.
        let last_modified_ms = extract_xml_tag(block, "LastModified")
            .and_then(parse_rfc3339_ms)
            .unwrap_or_else(now_unix_ms);
        items.push(ObjectMeta {
            key: xml_unescape(key),
            etag,
            size,
            last_modified_ms,
        });
    }
    let next_token = extract_xml_tag(xml, "NextContinuationToken").map(xml_unescape);
    (items, next_token)
}

/// Opens a [`SyncObjectStore`] from a bucket URI or local directory path:
/// - `gs://<bucket>[/<prefix>]` -> [`GcsObjectStore::from_env`]
/// - `s3://<bucket>[/<prefix>]` -> [`S3ObjectStore::from_env`]
/// - any other `https://` or `http://` URL -> a read-only
///   [`crate::snapshot_store::SnapshotObjectStore`] over the SQLite or LTX
///   file at that URL
/// - `memory://` -> [`MemObjectStore`]
/// - `file://<path>` or any local path -> [`FsObjectStore`]
pub fn open_store_from_uri(uri: &str) -> Result<Arc<dyn SyncObjectStore>, StoreError> {
    open_store_over(uri, UreqTransport::new())
}

/// Like [`open_store_from_uri`], and an HTTP store's requests carry and
/// record the trace context of the query in progress in `scope`.
pub fn open_traced_store_from_uri(
    uri: &str,
    scope: TraceScope,
) -> Result<Arc<dyn SyncObjectStore>, StoreError> {
    open_store_over(uri, UreqTransport::new().with_trace(scope))
}

fn open_store_over(
    uri: &str,
    transport: UreqTransport,
) -> Result<Arc<dyn SyncObjectStore>, StoreError> {
    if let Some(remote) = open_remote_uri(uri, transport) {
        return Ok(match remote? {
            RemoteStore::Gcs(s) => Arc::new(s),
            RemoteStore::S3(s) => Arc::new(s),
            RemoteStore::Snapshot(s) => Arc::new(s),
        });
    }
    if uri == "memory://" {
        return Ok(Arc::new(MemObjectStore::new()));
    }
    let local_path = uri.strip_prefix("file://").unwrap_or(uri);
    Ok(Arc::new(FsObjectStore::new(local_path)?))
}

/// A store over HTTP that a URI names.
pub(crate) enum RemoteStore<T> {
    Gcs(GcsStore<T>),
    S3(S3Store<T>),
    Snapshot(SnapshotStore<T>),
}

/// Opens the HTTP store that `uri` names over `transport`, or returns `None`
/// for a URI that names no HTTP store, such as a local path.
pub(crate) fn open_remote_uri<T: HttpTransport>(
    uri: &str,
    transport: T,
) -> Option<Result<RemoteStore<T>, StoreError>> {
    if let Some(rest) = uri.strip_prefix("gs://") {
        return Some(
            split_bucket_and_prefix(rest, "gs://").map(|(bucket, prefix)| {
                RemoteStore::Gcs(GcsStore::with_transport(
                    GcsConfig::new(bucket, prefix),
                    gcs_auth_from_env(),
                    transport,
                ))
            }),
        );
    }
    if let Some(rest) = uri.strip_prefix("s3://") {
        return Some(
            split_bucket_and_prefix(rest, "s3://").map(|(bucket, prefix)| {
                RemoteStore::S3(S3Store::with_transport(
                    S3Config::from_env(bucket, prefix),
                    Arc::new(S3SigV4Auth::from_env()),
                    transport,
                ))
            }),
        );
    }
    if uri.starts_with("https://") || uri.starts_with("http://") {
        return Some(Ok(RemoteStore::Snapshot(SnapshotStore::with_transport(
            uri,
            Arc::new(NoAuth),
            transport,
        ))));
    }
    None
}

pub(crate) fn split_bucket_and_prefix<'a>(
    rest: &'a str,
    scheme: &str,
) -> Result<(&'a str, &'a str), StoreError> {
    let trimmed = rest.trim_start_matches('/');
    let (bucket, prefix) = match trimmed.find('/') {
        Some(idx) => (&trimmed[..idx], &trimmed[idx + 1..]),
        None => (trimmed, ""),
    };
    if bucket.is_empty() {
        return Err(StoreError::Permanent(format!(
            "missing bucket name in {scheme} URI"
        )));
    }
    Ok((bucket, prefix))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::auth::BearerTokenAuth;
    use crate::auth::S3Credentials;
    use crate::auth::StaticS3CredentialProvider;
    use crate::auth::StaticTokenProvider;
    use crate::store::poll_immediate;
    use crate::test_http;

    #[test]
    fn transport_errors_leave_out_the_url_query() {
        let auth: Arc<dyn AuthProvider> = Arc::new(BearerTokenAuth::new(Arc::new(
            StaticTokenProvider::new("t"),
        )));
        let req = SignableRequest::new(
            HttpMethod::Get,
            format!(
                "http://127.0.0.1:{}/obj?X-Amz-Signature=sekrit",
                test_http::closed_port()
            ),
        );
        let err = poll_immediate(UreqTransport::new().send(&auth, req)).expect_err("refused");
        let StoreError::Transient(msg) = err else {
            panic!("{err:?}");
        };
        assert!(msg.starts_with("GET http://127.0.0.1:"), "{msg}");
        assert!(!msg.contains("sekrit"), "{msg}");
    }

    #[test]
    fn range_reads_cut_the_range_from_a_server_that_ignores_it() {
        let server = test_http::spawn(|_| test_http::MockResponse::new(200, "0123456789"));
        let gcs = GcsObjectStore::new(
            GcsConfig::new("b", "").with_endpoint(&server.url),
            Arc::new(NoAuth),
        );
        let s3 = S3ObjectStore::new(
            S3Config::from_env("b", "").with_endpoint(&server.url, true),
            Arc::new(NoAuth),
        );
        for store in [&gcs as &dyn SyncObjectStore, &s3] {
            assert_eq!(
                store.get_range("k", 3, 4).expect("middle"),
                Some(b"3456".to_vec())
            );
            assert_eq!(
                store.get_range("k", 8, 10).expect("tail"),
                Some(b"89".to_vec())
            );
            assert_eq!(
                store.get_range("k", 20, 1).expect("past end"),
                Some(Vec::new())
            );
        }
    }

    #[test]
    fn gcs_object_store_with_adc_authorized_user_runs_full_sqlite_roundtrip() {
        let server = test_http::fake_gcs("gcs-adc-tok");
        let adc_json = serde_json::json!({
            "type": "authorized_user",
            "client_id": "cid",
            "client_secret": "csec",
            "refresh_token": "mock-refresh",
            "token_uri": format!("{}/token", server.url),
        })
        .to_string();
        let auth: Arc<dyn AuthProvider> = Arc::new(GcsAdcAuth::from_adc_json(adc_json));
        let store = GcsObjectStore::new(
            GcsConfig::new("test-bucket", "tenant-a").with_endpoint(&server.url),
            auth,
        );
        test_http::exercise_sync_store(Arc::new(store));
    }

    #[test]
    fn gcs_object_store_with_workload_identity_federation_runs_full_sqlite_roundtrip() {
        let server = test_http::fake_gcs("gcs-wif-tok");
        let sts = test_http::spawn(|req| {
            assert_eq!(
                req.form().get("subject_token").map(String::as_str),
                Some("oidc-subject")
            );
            test_http::MockResponse::json(serde_json::json!({
                "access_token": "gcs-wif-tok",
                "expires_in": 3600,
            }))
        });
        let dir = tempfile::tempdir().expect("tempdir");
        let subject = dir.path().join("subject");
        std::fs::write(&subject, "oidc-subject").expect("write subject token");
        let adc_json = serde_json::json!({
            "type": "external_account",
            "audience": "//iam.googleapis.com/projects/1/locations/global/workloadIdentityPools/p/providers/k",
            "subject_token_type": "urn:ietf:params:oauth:token-type:jwt",
            "token_url": format!("{}/v1/token", sts.url),
            "credential_source": { "file": subject.to_str().expect("utf8") },
        })
        .to_string();
        let auth: Arc<dyn AuthProvider> = Arc::new(GcsAdcAuth::from_adc_json(adc_json));
        let store = GcsObjectStore::new(
            GcsConfig::new("test-bucket", "tenant-wif").with_endpoint(&server.url),
            auth,
        );
        test_http::exercise_sync_store(Arc::new(store));
    }

    #[test]
    fn s3_object_store_with_sigv4_runs_full_sqlite_roundtrip() {
        let server = test_http::fake_s3("AKIA_TEST");
        let auth: Arc<dyn AuthProvider> = Arc::new(S3SigV4Auth::new(
            "us-east-1",
            "s3",
            Arc::new(StaticS3CredentialProvider::new(S3Credentials {
                access_key_id: "AKIA_TEST".to_string(),
                secret_access_key: "SECRET_TEST".to_string(),
                session_token: Some("SESSION_TOK".to_string()),
                expires_at_secs: None,
            })),
        ));
        let store = S3ObjectStore::new(
            S3Config::from_env("my-bucket", "db-prefix").with_endpoint(&server.url, true),
            auth,
        );
        test_http::exercise_sync_store(Arc::new(store));
    }

    #[test]
    fn s3_list_parser_unescapes_keys_and_reads_continuation_token() {
        let xml = "<ListBucketResult><Contents><Key>a&amp;b</Key><ETag>&quot;e1&quot;</ETag>\
                   <Size>3</Size><LastModified>1970-01-02T00:00:00.000Z</LastModified></Contents>\
                   <NextContinuationToken>t&amp;2</NextContinuationToken></ListBucketResult>";
        let (items, next) = parse_s3_list_v2_xml(xml);
        assert_eq!(items.len(), 1);
        assert_eq!(items[0].key, "a&b");
        assert_eq!(items[0].etag, "e1");
        assert_eq!(items[0].size, 3);
        assert_eq!(items[0].last_modified_ms, 86_400_000);
        assert_eq!(next.as_deref(), Some("t&2"));
    }

    #[test]
    fn s3_listed_object_with_unreadable_time_is_not_old() {
        let before = now_unix_ms();
        let xml = "<ListBucketResult><Contents><Key>seg.ltx</Key>\
                   <LastModified>yesterday</LastModified></Contents></ListBucketResult>";
        let (items, _) = parse_s3_list_v2_xml(xml);
        assert!(items[0].last_modified_ms >= before);
    }
}
