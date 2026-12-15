//! HTTP [`SyncObjectStore`] adapters for Google Cloud Storage (GCS) and
//! Amazon S3 / S3-compatible object stores (R2, MinIO, Tigris), parameterized
//! over [`crate::auth::AuthProvider`].

use crate::auth::AuthError;
use crate::auth::AuthProvider;
use crate::auth::GcsAdcAuth;
use crate::auth::HttpMethod;
use crate::auth::NoAuth;
use crate::auth::S3SigV4Auth;
use crate::auth::SignableRequest;
use crate::store::CasWriteOutcome;
use crate::store::FsObjectStore;
use crate::store::MemObjectStore;
use crate::store::ObjectMeta;
use crate::store::PutCondition;
use crate::store::StoreError;
use crate::store::SyncObjectStore;
use serde::Deserialize;
use std::io::Read as _;
use std::sync::Arc;
use std::time::Duration;
use std::time::SystemTime;
use std::time::UNIX_EPOCH;

const DEFAULT_GCS_ENDPOINT: &str = "https://storage.googleapis.com";
const DEFAULT_HTTP_TIMEOUT_SECS: u64 = 30;

fn now_unix_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

fn now_unix_ms() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as i64)
        .unwrap_or(0)
}

fn map_auth_err(err: AuthError) -> StoreError {
    match err {
        AuthError::TokenExchange(m) => StoreError::Transient(format!("auth: {m}")),
        other => StoreError::Permanent(format!("auth: {other}")),
    }
}

struct HttpResponse {
    status: u16,
    headers: Vec<(String, String)>,
    body: Vec<u8>,
}

impl HttpResponse {
    fn header(&self, name: &str) -> Option<&str> {
        self.headers
            .iter()
            .find(|(k, _)| k.eq_ignore_ascii_case(name))
            .map(|(_, v)| v.as_str())
    }
}

fn execute_http(
    agent: &ureq::Agent,
    auth: &dyn AuthProvider,
    mut req: SignableRequest,
) -> Result<HttpResponse, StoreError> {
    auth.authorize(&mut req, now_unix_secs())
        .map_err(map_auth_err)?;

    let mut ureq_req = agent.request(req.method.as_str(), &req.url);
    for (k, v) in &req.headers {
        // `ureq` sets `Host` automatically from the URL; avoid duplicate Host headers.
        if k.eq_ignore_ascii_case("host") {
            continue;
        }
        ureq_req = ureq_req.set(k, v);
    }

    let result = if req.body.is_empty() && !matches!(req.method, HttpMethod::Put | HttpMethod::Post)
    {
        ureq_req.call()
    } else {
        ureq_req.send_bytes(&req.body)
    };

    let resp = match result {
        Ok(r) => r,
        Err(ureq::Error::Status(_, r)) => r,
        Err(ureq::Error::Transport(t)) => {
            return Err(StoreError::Transient(format!(
                "{} {} transport error: {t}",
                req.method.as_str(),
                req.url
            )));
        }
    };

    let status = resp.status();
    let mut headers = Vec::new();
    for name in resp.headers_names() {
        if let Some(val) = resp.header(&name) {
            headers.push((name, val.to_string()));
        }
    }
    let mut body = Vec::new();
    if req.method != HttpMethod::Head {
        resp.into_reader()
            .read_to_end(&mut body)
            .map_err(|e| StoreError::Transient(format!("HTTP body read error: {e}")))?;
    }
    Ok(HttpResponse {
        status,
        headers,
        body,
    })
}

fn classify_http_error(op: &str, status: u16, body: &[u8]) -> StoreError {
    let snippet = String::from_utf8_lossy(&body[..body.len().min(256)]).into_owned();
    let msg = format!("{op} failed with HTTP {status}: {snippet}");
    if status == 429 || status >= 500 || status == 408 {
        StoreError::Transient(msg)
    } else {
        StoreError::Permanent(msg)
    }
}

fn percent_encode_component(input: &str) -> String {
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

fn percent_encode_path(input: &str) -> String {
    input
        .split('/')
        .map(percent_encode_component)
        .collect::<Vec<_>>()
        .join("/")
}

fn normalize_prefix(prefix: &str) -> String {
    let trimmed = prefix.trim_matches('/');
    if trimmed.is_empty() {
        String::new()
    } else {
        format!("{trimmed}/")
    }
}

/// Parses an RFC 3339 timestamp (`YYYY-MM-DDTHH:MM:SS(.frac)?Z`) into Unix milliseconds.
fn parse_rfc3339_ms(input: &str) -> Option<i64> {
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

    // Howard Hinnant's days-from-civil algorithm (days since 1970-01-01).
    let y = if month <= 2 { year - 1 } else { year };
    let era = if y >= 0 { y } else { y - 399 } / 400;
    let yoe = (y - era * 400) as u64;
    let m_adj = if month > 2 { month - 3 } else { month + 9 } as u64;
    let doy = (153 * m_adj + 2) / 5 + (day as u64) - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    let days = era * 146_097 + (doe as i64) - 719_468;
    let secs = days * 86_400 + hour * 3_600 + minute * 60 + second;
    Some(secs * 1_000)
}

// ============================================================================
// Google Cloud Storage (GCS) JSON API SyncObjectStore
// ============================================================================

/// Configuration for [`GcsObjectStore`].
#[derive(Debug, Clone)]
pub struct GcsConfig {
    pub bucket: String,
    pub prefix: String,
    pub endpoint: String,
}

impl GcsConfig {
    pub fn new(bucket: impl Into<String>, prefix: impl Into<String>) -> Self {
        let endpoint = std::env::var("STORAGE_EMULATOR_HOST")
            .ok()
            .filter(|v| !v.trim().is_empty())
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

/// Google Cloud Storage [`SyncObjectStore`] using the GCS JSON API and any [`AuthProvider`].
///
/// Uses GCS object `generation` as the conditional CAS token (`ObjectMeta.etag`)
/// with `ifGenerationMatch=0` for [`PutCondition::IfNoneMatchStar`] and
/// `ifGenerationMatch=<generation>` for [`PutCondition::IfMatch`].
pub struct GcsObjectStore {
    cfg: GcsConfig,
    auth: Arc<dyn AuthProvider>,
    agent: ureq::Agent,
}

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

impl GcsObjectStore {
    pub fn new(cfg: GcsConfig, auth: Arc<dyn AuthProvider>) -> Self {
        let agent = ureq::AgentBuilder::new()
            .timeout(Duration::from_secs(DEFAULT_HTTP_TIMEOUT_SECS))
            .build();
        Self { cfg, auth, agent }
    }

    /// Creates a [`GcsObjectStore`] using `STORAGE_EMULATOR_HOST` (if set, with
    /// [`NoAuth`]) or [`GcsAdcAuth::from_env`].
    pub fn from_env(bucket: impl Into<String>, prefix: impl Into<String>) -> Self {
        let emulator = std::env::var("STORAGE_EMULATOR_HOST")
            .ok()
            .filter(|v| !v.trim().is_empty())
            .is_some();
        let auth: Arc<dyn AuthProvider> = if emulator {
            Arc::new(NoAuth)
        } else {
            Arc::new(GcsAdcAuth::from_env())
        };
        Self::new(GcsConfig::new(bucket, prefix), auth)
    }

    fn full_key(&self, key: &str) -> String {
        if self.cfg.prefix.is_empty() {
            key.to_string()
        } else {
            format!("{}{key}", self.cfg.prefix)
        }
    }

    fn strip_prefix(&self, full_key: &str) -> String {
        if self.cfg.prefix.is_empty() {
            full_key.to_string()
        } else {
            full_key
                .strip_prefix(&self.cfg.prefix)
                .unwrap_or(full_key)
                .to_string()
        }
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
            key: self.strip_prefix(&res.name),
            etag,
            size,
            last_modified_ms,
        }
    }
}

impl SyncObjectStore for GcsObjectStore {
    fn get_with_meta(&self, key: &str) -> Result<Option<(Vec<u8>, ObjectMeta)>, StoreError> {
        let full = self.full_key(key);
        let url = self.object_url(&full, Some("alt=media"));
        let resp = execute_http(
            &self.agent,
            self.auth.as_ref(),
            SignableRequest::new(HttpMethod::Get, url),
        )?;
        if resp.status == 404 {
            return Ok(None);
        }
        if !(200..300).contains(&resp.status) {
            return Err(classify_http_error("GCS GET", resp.status, &resp.body));
        }
        let etag = resp
            .header("x-goog-generation")
            .or_else(|| resp.header("etag"))
            .map(|s| s.trim_matches('"').to_string())
            .unwrap_or_else(|| "0".to_string());
        let size = resp.body.len() as u64;
        let meta = ObjectMeta {
            key: key.to_string(),
            etag,
            size,
            last_modified_ms: now_unix_ms(),
        };
        Ok(Some((resp.body, meta)))
    }

    fn get_range(&self, key: &str, offset: u64, len: u64) -> Result<Option<Vec<u8>>, StoreError> {
        if len == 0 {
            return Ok(self.head(key)?.map(|_| Vec::new()));
        }
        let full = self.full_key(key);
        let url = self.object_url(&full, Some("alt=media"));
        let mut req = SignableRequest::new(HttpMethod::Get, url);
        let end = offset.saturating_add(len).saturating_sub(1);
        req.set_header("Range", format!("bytes={offset}-{end}"));
        let resp = execute_http(&self.agent, self.auth.as_ref(), req)?;
        if resp.status == 404 {
            return Ok(None);
        }
        if resp.status == 416 {
            return Ok(Some(Vec::new()));
        }
        if !(200..300).contains(&resp.status) {
            return Err(classify_http_error(
                "GCS GET Range",
                resp.status,
                &resp.body,
            ));
        }
        Ok(Some(resp.body))
    }

    fn head(&self, key: &str) -> Result<Option<ObjectMeta>, StoreError> {
        let full = self.full_key(key);
        let url = self.object_url(&full, None);
        let resp = execute_http(
            &self.agent,
            self.auth.as_ref(),
            SignableRequest::new(HttpMethod::Get, url),
        )?;
        if resp.status == 404 {
            return Ok(None);
        }
        if !(200..300).contains(&resp.status) {
            return Err(classify_http_error("GCS HEAD", resp.status, &resp.body));
        }
        let res: GcsObjectResource = serde_json::from_slice(&resp.body)
            .map_err(|e| StoreError::Permanent(format!("GCS metadata JSON parse: {e}")))?;
        Ok(Some(self.resource_to_meta(res)))
    }

    fn put_conditional(
        &self,
        key: &str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> Result<CasWriteOutcome, StoreError> {
        let full = self.full_key(key);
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
        let resp = execute_http(&self.agent, self.auth.as_ref(), req)?;
        if resp.status == 412 {
            let current_etag = self.head(key).ok().flatten().map(|m| m.etag);
            return Ok(CasWriteOutcome::PreconditionFailed { current_etag });
        }
        if !(200..300).contains(&resp.status) {
            return Err(classify_http_error("GCS PUT", resp.status, &resp.body));
        }
        let meta = if let Ok(res) = serde_json::from_slice::<GcsObjectResource>(&resp.body) {
            self.resource_to_meta(res)
        } else {
            let etag = resp
                .header("x-goog-generation")
                .or_else(|| resp.header("etag"))
                .map(|s| s.trim_matches('"').to_string())
                .unwrap_or_else(|| "1".to_string());
            ObjectMeta {
                key: key.to_string(),
                etag,
                size: data_len,
                last_modified_ms: now_ms,
            }
        };
        Ok(CasWriteOutcome::Committed(meta))
    }

    fn delete(&self, key: &str) -> Result<(), StoreError> {
        let full = self.full_key(key);
        let url = self.object_url(&full, None);
        let resp = execute_http(
            &self.agent,
            self.auth.as_ref(),
            SignableRequest::new(HttpMethod::Delete, url),
        )?;
        if resp.status == 404 || (200..300).contains(&resp.status) {
            return Ok(());
        }
        Err(classify_http_error("GCS DELETE", resp.status, &resp.body))
    }

    fn list_prefix(&self, prefix: &str) -> Result<Vec<ObjectMeta>, StoreError> {
        let full_prefix = self.full_key(prefix);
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
            let resp = execute_http(
                &self.agent,
                self.auth.as_ref(),
                SignableRequest::new(HttpMethod::Get, url),
            )?;
            if !(200..300).contains(&resp.status) {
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

// ============================================================================
// Amazon S3 / S3-compatible REST API SyncObjectStore
// ============================================================================

/// Configuration for [`S3ObjectStore`].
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
        let region = std::env::var("AWS_REGION")
            .or_else(|_| std::env::var("AWS_DEFAULT_REGION"))
            .ok()
            .filter(|v| !v.trim().is_empty())
            .unwrap_or_else(|| "us-east-1".to_string());
        let custom_endpoint = std::env::var("AWS_ENDPOINT_URL")
            .or_else(|_| std::env::var("AWS_ENDPOINT_URL_S3"))
            .ok()
            .filter(|v| !v.trim().is_empty());
        let (endpoint, path_style) = match custom_endpoint {
            Some(ep) => (ep.trim_end_matches('/').to_string(), true),
            None => (format!("https://s3.{region}.amazonaws.com"), false),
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

/// Amazon S3 / R2 / MinIO [`SyncObjectStore`] parameterized over any [`AuthProvider`].
pub struct S3ObjectStore {
    cfg: S3Config,
    auth: Arc<dyn AuthProvider>,
    agent: ureq::Agent,
}

impl S3ObjectStore {
    pub fn new(cfg: S3Config, auth: Arc<dyn AuthProvider>) -> Self {
        let agent = ureq::AgentBuilder::new()
            .timeout(Duration::from_secs(DEFAULT_HTTP_TIMEOUT_SECS))
            .build();
        Self { cfg, auth, agent }
    }

    /// Creates an [`S3ObjectStore`] using standard AWS env vars (`AWS_REGION`,
    /// `AWS_ENDPOINT_URL`, `AWS_ACCESS_KEY_ID`, `AWS_SECRET_ACCESS_KEY`,
    /// `AWS_SESSION_TOKEN`).
    pub fn from_env(bucket: impl Into<String>, prefix: impl Into<String>) -> Self {
        let cfg = S3Config::from_env(bucket, prefix);
        let auth: Arc<dyn AuthProvider> = Arc::new(S3SigV4Auth::from_env());
        Self::new(cfg, auth)
    }

    fn full_key(&self, key: &str) -> String {
        if self.cfg.prefix.is_empty() {
            key.to_string()
        } else {
            format!("{}{key}", self.cfg.prefix)
        }
    }

    fn strip_prefix(&self, full_key: &str) -> String {
        if self.cfg.prefix.is_empty() {
            full_key.to_string()
        } else {
            full_key
                .strip_prefix(&self.cfg.prefix)
                .unwrap_or(full_key)
                .to_string()
        }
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

    fn object_url(&self, full_key: &str) -> String {
        format!(
            "{}/{}",
            self.bucket_base_url(),
            percent_encode_path(full_key)
        )
    }
}

impl SyncObjectStore for S3ObjectStore {
    fn get_with_meta(&self, key: &str) -> Result<Option<(Vec<u8>, ObjectMeta)>, StoreError> {
        let full = self.full_key(key);
        let resp = execute_http(
            &self.agent,
            self.auth.as_ref(),
            SignableRequest::new(HttpMethod::Get, self.object_url(&full)),
        )?;
        if resp.status == 404 {
            return Ok(None);
        }
        if !(200..300).contains(&resp.status) {
            return Err(classify_http_error("S3 GET", resp.status, &resp.body));
        }
        let etag = resp
            .header("etag")
            .map(|s| s.trim_matches('"').to_string())
            .unwrap_or_default();
        let meta = ObjectMeta {
            key: key.to_string(),
            etag,
            size: resp.body.len() as u64,
            last_modified_ms: now_unix_ms(),
        };
        Ok(Some((resp.body, meta)))
    }

    fn get_range(&self, key: &str, offset: u64, len: u64) -> Result<Option<Vec<u8>>, StoreError> {
        if len == 0 {
            return Ok(self.head(key)?.map(|_| Vec::new()));
        }
        let full = self.full_key(key);
        let mut req = SignableRequest::new(HttpMethod::Get, self.object_url(&full));
        let end = offset.saturating_add(len).saturating_sub(1);
        req.set_header("Range", format!("bytes={offset}-{end}"));
        let resp = execute_http(&self.agent, self.auth.as_ref(), req)?;
        if resp.status == 404 {
            return Ok(None);
        }
        if resp.status == 416 {
            return Ok(Some(Vec::new()));
        }
        if !(200..300).contains(&resp.status) {
            return Err(classify_http_error("S3 GET Range", resp.status, &resp.body));
        }
        Ok(Some(resp.body))
    }

    fn head(&self, key: &str) -> Result<Option<ObjectMeta>, StoreError> {
        let full = self.full_key(key);
        let resp = execute_http(
            &self.agent,
            self.auth.as_ref(),
            SignableRequest::new(HttpMethod::Head, self.object_url(&full)),
        )?;
        if resp.status == 404 {
            return Ok(None);
        }
        if !(200..300).contains(&resp.status) {
            return Err(classify_http_error("S3 HEAD", resp.status, &resp.body));
        }
        let etag = resp
            .header("etag")
            .map(|s| s.trim_matches('"').to_string())
            .unwrap_or_default();
        let size = resp
            .header("content-length")
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(0);
        Ok(Some(ObjectMeta {
            key: key.to_string(),
            etag,
            size,
            last_modified_ms: now_unix_ms(),
        }))
    }

    fn put_conditional(
        &self,
        key: &str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> Result<CasWriteOutcome, StoreError> {
        let full = self.full_key(key);
        let size = data.len() as u64;
        let mut req = SignableRequest::new(HttpMethod::Put, self.object_url(&full)).with_body(data);
        req.set_header("Content-Type", "application/octet-stream");
        match &condition {
            PutCondition::Unconditional => {}
            PutCondition::IfNoneMatchStar => req.set_header("If-None-Match", "*"),
            PutCondition::IfMatch(etag) => {
                let quoted = format!("\"{}\"", etag.trim_matches('"'));
                req.set_header("If-Match", quoted);
            }
        }
        let resp = execute_http(&self.agent, self.auth.as_ref(), req)?;
        if resp.status == 412 || resp.status == 409 {
            let current_etag = self.head(key).ok().flatten().map(|m| m.etag);
            return Ok(CasWriteOutcome::PreconditionFailed { current_etag });
        }
        if !(200..300).contains(&resp.status) {
            return Err(classify_http_error("S3 PUT", resp.status, &resp.body));
        }
        let etag = resp
            .header("etag")
            .map(|s| s.trim_matches('"').to_string())
            .unwrap_or_default();
        Ok(CasWriteOutcome::Committed(ObjectMeta {
            key: key.to_string(),
            etag,
            size,
            last_modified_ms: now_ms,
        }))
    }

    fn delete(&self, key: &str) -> Result<(), StoreError> {
        let full = self.full_key(key);
        let resp = execute_http(
            &self.agent,
            self.auth.as_ref(),
            SignableRequest::new(HttpMethod::Delete, self.object_url(&full)),
        )?;
        if resp.status == 404 || (200..300).contains(&resp.status) {
            return Ok(());
        }
        Err(classify_http_error("S3 DELETE", resp.status, &resp.body))
    }

    fn list_prefix(&self, prefix: &str) -> Result<Vec<ObjectMeta>, StoreError> {
        let full_prefix = self.full_key(prefix);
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
            let resp = execute_http(
                &self.agent,
                self.auth.as_ref(),
                SignableRequest::new(HttpMethod::Get, url),
            )?;
            if !(200..300).contains(&resp.status) {
                return Err(classify_http_error("S3 LIST", resp.status, &resp.body));
            }
            let xml = String::from_utf8_lossy(&resp.body);
            let (mut items, next_tok) = parse_s3_list_v2_xml(&xml);
            for item in &mut items {
                item.key = self.strip_prefix(&item.key);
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

fn xml_unescape(input: &str) -> String {
    input
        .replace("&quot;", "\"")
        .replace("&apos;", "'")
        .replace("&lt;", "<")
        .replace("&gt;", ">")
        .replace("&amp;", "&")
}

fn extract_xml_tag<'a>(xml: &'a str, tag: &str) -> Option<&'a str> {
    let open = format!("<{tag}>");
    let close = format!("</{tag}>");
    let start = xml.find(&open)? + open.len();
    let end = xml[start..].find(&close)? + start;
    Some(&xml[start..end])
}

fn parse_s3_list_v2_xml(xml: &str) -> (Vec<ObjectMeta>, Option<String>) {
    let mut items = Vec::new();
    let mut rest = xml;
    while let Some(start) = rest.find("<Contents>") {
        let after_start = &rest[start + "<Contents>".len()..];
        let Some(end) = after_start.find("</Contents>") else {
            break;
        };
        let block = &after_start[..end];
        if let Some(key) = extract_xml_tag(block, "Key") {
            let etag = extract_xml_tag(block, "ETag")
                .map(xml_unescape)
                .map(|s| s.trim_matches('"').to_string())
                .unwrap_or_default();
            let size = extract_xml_tag(block, "Size")
                .and_then(|s| s.parse::<u64>().ok())
                .unwrap_or(0);
            let last_modified_ms = extract_xml_tag(block, "LastModified")
                .and_then(parse_rfc3339_ms)
                .unwrap_or(0);
            items.push(ObjectMeta {
                key: xml_unescape(key),
                etag,
                size,
                last_modified_ms,
            });
        }
        rest = &after_start[end + "</Contents>".len()..];
    }
    let next_token = extract_xml_tag(xml, "NextContinuationToken").map(xml_unescape);
    (items, next_token)
}

// ============================================================================
// URI Factory
// ============================================================================

/// Opens a [`SyncObjectStore`] from a bucket URI or local directory path:
/// - `gs://<bucket>[/<prefix>]` -> [`GcsObjectStore::from_env`]
/// - `s3://<bucket>[/<prefix>]` -> [`S3ObjectStore::from_env`]
/// - `memory://` -> [`MemObjectStore`]
/// - `file://<path>` or any local path -> [`FsObjectStore`]
pub fn open_store_from_uri(uri: &str) -> Result<Arc<dyn SyncObjectStore>, StoreError> {
    if let Some(rest) = uri.strip_prefix("gs://") {
        let (bucket, prefix) = split_bucket_and_prefix(rest, "gs://")?;
        return Ok(Arc::new(GcsObjectStore::from_env(bucket, prefix)));
    }
    if let Some(rest) = uri.strip_prefix("s3://") {
        let (bucket, prefix) = split_bucket_and_prefix(rest, "s3://")?;
        return Ok(Arc::new(S3ObjectStore::from_env(bucket, prefix)));
    }
    if uri == "memory://" {
        return Ok(Arc::new(MemObjectStore::new()));
    }
    let local_path = uri.strip_prefix("file://").unwrap_or(uri);
    Ok(Arc::new(FsObjectStore::new(local_path)?))
}

fn split_bucket_and_prefix<'a>(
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
    use crate::auth::S3Credentials;
    use crate::auth::StaticS3CredentialProvider;
    use crate::engine::LtxDatabase;
    use crate::engine::SqlValue;
    use crate::sequencer::NodeConfig;
    use std::collections::BTreeMap;
    use std::io::BufRead as _;
    use std::io::BufReader;
    use std::io::Write as _;
    use std::net::TcpListener;
    use std::sync::atomic::AtomicBool;
    use std::sync::atomic::Ordering;
    use std::sync::Mutex;
    use std::thread;

    struct MockRequest {
        method: String,
        target: String,
        headers: BTreeMap<String, String>,
        body: Vec<u8>,
    }

    struct MockResponse {
        status: u16,
        headers: Vec<(String, String)>,
        body: Vec<u8>,
    }

    fn spawn_mock_server<F>(handler: F) -> (String, Arc<AtomicBool>, thread::JoinHandle<()>)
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
                        let reason = match resp.status {
                            200 => "OK",
                            204 => "No Content",
                            206 => "Partial Content",
                            401 => "Unauthorized",
                            404 => "Not Found",
                            412 => "Precondition Failed",
                            _ => "Status",
                        };
                        let mut raw = format!(
                            "HTTP/1.1 {} {reason}\r\nContent-Length: {}\r\nConnection: close\r\n",
                            resp.status,
                            resp.body.len()
                        );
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
        (format!("http://{addr}"), stop, handle)
    }

    fn percent_decode_test(s: &str) -> String {
        url::form_urlencoded::parse(format!("k={s}").as_bytes())
            .next()
            .map(|(_, v)| v.into_owned())
            .unwrap_or_else(|| s.to_string())
    }

    #[test]
    fn gcs_object_store_with_adc_authorized_user_runs_full_sqlite_roundtrip() {
        type MockGcsState = Arc<Mutex<(u64, BTreeMap<String, (Vec<u8>, u64)>)>>;
        let state: MockGcsState = Arc::new(Mutex::new((0, BTreeMap::new())));
        let state_bg = Arc::clone(&state);

        let (base_url, stop, handle) = spawn_mock_server(move |req| {
            // Mock OAuth2 token exchange endpoint for ADC `authorized_user`.
            if req.method == "POST" && req.target == "/token" {
                let body = String::from_utf8_lossy(&req.body);
                assert!(body.contains("grant_type=refresh_token"));
                assert!(body.contains("refresh_token=mock-refresh"));
                return MockResponse {
                    status: 200,
                    headers: vec![("Content-Type".to_string(), "application/json".to_string())],
                    body: br#"{"access_token":"gcs-adc-tok","expires_in":3600}"#.to_vec(),
                };
            }

            // Verify every GCS API request carries the ADC Bearer token.
            if req.headers.get("authorization").map(String::as_str) != Some("Bearer gcs-adc-tok") {
                return MockResponse {
                    status: 401,
                    headers: vec![],
                    body: b"unauthorized".to_vec(),
                };
            }

            let (path, query) = req
                .target
                .split_once('?')
                .unwrap_or((req.target.as_str(), ""));
            let mut qmap = BTreeMap::new();
            for (k, v) in url::form_urlencoded::parse(query.as_bytes()) {
                qmap.insert(k.into_owned(), v.into_owned());
            }

            let mut guard = state_bg.lock().expect("mock gcs mutex");
            if req.method == "POST" && path == "/upload/storage/v1/b/test-bucket/o" {
                let name = qmap.get("name").cloned().unwrap_or_default();
                let cur_gen = guard.1.get(&name).map(|(_, g)| *g);
                if let Some(expected) = qmap.get("ifGenerationMatch") {
                    let expected_num: u64 = expected.parse().unwrap_or(u64::MAX);
                    let ok = match cur_gen {
                        None => expected_num == 0,
                        Some(g) => g == expected_num,
                    };
                    if !ok {
                        return MockResponse {
                            status: 412,
                            headers: vec![],
                            body: b"precondition failed".to_vec(),
                        };
                    }
                }
                guard.0 += 1;
                let new_gen = guard.0;
                let size = req.body.len();
                guard.1.insert(name.clone(), (req.body, new_gen));
                let json = serde_json::json!({
                    "name": name,
                    "generation": new_gen.to_string(),
                    "size": size.to_string(),
                    "updated": "2026-12-15T12:00:00Z"
                });
                return MockResponse {
                    status: 200,
                    headers: vec![("Content-Type".to_string(), "application/json".to_string())],
                    body: json.to_string().into_bytes(),
                };
            }

            if req.method == "GET" && path == "/storage/v1/b/test-bucket/o" {
                let prefix = qmap.get("prefix").cloned().unwrap_or_default();
                let items: Vec<serde_json::Value> = guard
                    .1
                    .iter()
                    .filter(|(k, _)| k.starts_with(&prefix))
                    .map(|(k, (b, g))| {
                        serde_json::json!({
                            "name": k,
                            "generation": g.to_string(),
                            "size": b.len().to_string(),
                            "updated": "2026-12-15T12:00:00Z"
                        })
                    })
                    .collect();
                let json = serde_json::json!({ "items": items });
                return MockResponse {
                    status: 200,
                    headers: vec![("Content-Type".to_string(), "application/json".to_string())],
                    body: json.to_string().into_bytes(),
                };
            }

            if let Some(encoded_name) = path.strip_prefix("/storage/v1/b/test-bucket/o/") {
                let name = percent_decode_test(encoded_name);
                if req.method == "DELETE" {
                    guard.1.remove(&name);
                    return MockResponse {
                        status: 204,
                        headers: vec![],
                        body: vec![],
                    };
                }
                let Some((bytes, gen)) = guard.1.get(&name).cloned() else {
                    return MockResponse {
                        status: 404,
                        headers: vec![],
                        body: b"not found".to_vec(),
                    };
                };
                if qmap.get("alt").map(String::as_str) == Some("media") {
                    if let Some(range) = req.headers.get("range") {
                        let r = range.trim_start_matches("bytes=");
                        let (s, e) = r.split_once('-').unwrap_or(("0", "0"));
                        let start: usize = s.parse().unwrap_or(0);
                        let end: usize = e.parse().unwrap_or(bytes.len().saturating_sub(1));
                        let end_clamped = end.min(bytes.len().saturating_sub(1));
                        let slice = if start <= end_clamped && start < bytes.len() {
                            bytes[start..=end_clamped].to_vec()
                        } else {
                            Vec::new()
                        };
                        return MockResponse {
                            status: 206,
                            headers: vec![("x-goog-generation".to_string(), gen.to_string())],
                            body: slice,
                        };
                    }
                    return MockResponse {
                        status: 200,
                        headers: vec![("x-goog-generation".to_string(), gen.to_string())],
                        body: bytes,
                    };
                }
                let json = serde_json::json!({
                    "name": name,
                    "generation": gen.to_string(),
                    "size": bytes.len().to_string(),
                    "updated": "2026-12-15T12:00:00Z"
                });
                return MockResponse {
                    status: 200,
                    headers: vec![("Content-Type".to_string(), "application/json".to_string())],
                    body: json.to_string().into_bytes(),
                };
            }

            MockResponse {
                status: 404,
                headers: vec![],
                body: b"unknown route".to_vec(),
            }
        });

        let adc_json = serde_json::json!({
            "type": "authorized_user",
            "client_id": "cid",
            "client_secret": "csec",
            "refresh_token": "mock-refresh",
            "token_uri": format!("{base_url}/token"),
        })
        .to_string();
        let auth: Arc<dyn AuthProvider> = Arc::new(GcsAdcAuth::from_adc_json(adc_json));
        let store = Arc::new(GcsObjectStore::new(
            GcsConfig::new("test-bucket", "tenant-a").with_endpoint(&base_url),
            auth,
        ));

        // Verify CAS conflict detection directly.
        let c1 = store
            .put_conditional("cas.txt", b"v1".to_vec(), PutCondition::IfNoneMatchStar, 10)
            .expect("put1");
        let meta1 = match c1 {
            CasWriteOutcome::Committed(m) => m,
            other => panic!("expected Committed, got {other:?}"),
        };
        let c2 = store
            .put_conditional("cas.txt", b"v2".to_vec(), PutCondition::IfNoneMatchStar, 11)
            .expect("put2");
        assert!(matches!(c2, CasWriteOutcome::PreconditionFailed { .. }));
        let c3 = store
            .put_conditional(
                "cas.txt",
                b"v2".to_vec(),
                PutCondition::IfMatch(meta1.etag),
                12,
            )
            .expect("put3");
        assert!(matches!(c3, CasWriteOutcome::Committed(_)));
        assert_eq!(
            store.get_range("cas.txt", 1, 1).expect("range"),
            Some(b"2".to_vec())
        );
        assert_eq!(store.list_prefix("cas").expect("list").len(), 1);
        store.delete("cas.txt").expect("delete");
        assert!(store.head("cas.txt").expect("head").is_none());

        // Run a real SQLite transaction over GCS!
        let mut db = LtxDatabase::open_sync(
            "gcs-test.db",
            NodeConfig {
                node_id: "gcs-node".to_string(),
                db_id: "app".to_string(),
                ..NodeConfig::default()
            },
            store.clone() as Arc<dyn SyncObjectStore>,
            "main",
            1_000,
        )
        .expect("open gcs db");
        db.execute_sync(
            "CREATE TABLE items(id INTEGER PRIMARY KEY, name TEXT); \
             INSERT INTO items VALUES (1, 'gcs-ok');",
            1_010,
        )
        .expect("insert");
        let qr = db
            .execute_sync("SELECT name FROM items WHERE id = 1;", 1_020)
            .expect("select");
        assert_eq!(qr.rows, vec![vec![SqlValue::Text("gcs-ok".to_string())]]);

        stop.store(true, Ordering::Relaxed);
        let _ = handle.join();
    }

    #[test]
    fn s3_object_store_with_sigv4_runs_full_sqlite_roundtrip() {
        type MockS3State = Arc<Mutex<(u64, BTreeMap<String, (Vec<u8>, String)>)>>;
        let state: MockS3State = Arc::new(Mutex::new((0, BTreeMap::new())));
        let state_bg = Arc::clone(&state);

        let (base_url, stop, handle) = spawn_mock_server(move |req| {
            // Verify every S3 request has a valid SigV4 Authorization header + x-amz-date.
            let auth_hdr = req
                .headers
                .get("authorization")
                .map(String::as_str)
                .unwrap_or("");
            if !auth_hdr.starts_with("AWS4-HMAC-SHA256 Credential=AKIA_TEST/")
                || !req.headers.contains_key("x-amz-date")
                || !req.headers.contains_key("x-amz-content-sha256")
            {
                return MockResponse {
                    status: 401,
                    headers: vec![],
                    body: b"missing sigv4".to_vec(),
                };
            }

            let (path, query) = req
                .target
                .split_once('?')
                .unwrap_or((req.target.as_str(), ""));
            let mut qmap = BTreeMap::new();
            for (k, v) in url::form_urlencoded::parse(query.as_bytes()) {
                qmap.insert(k.into_owned(), v.into_owned());
            }

            let mut guard = state_bg.lock().expect("mock s3 mutex");
            if req.method == "GET" && (path == "/my-bucket" || path == "/my-bucket/") {
                let prefix = qmap.get("prefix").cloned().unwrap_or_default();
                let mut xml = String::from("<ListBucketResult>");
                for (k, (b, etag)) in &guard.1 {
                    if k.starts_with(&prefix) {
                        xml.push_str(&format!(
                            "<Contents><Key>{k}</Key><ETag>\"{etag}\"</ETag><Size>{}</Size><LastModified>2026-12-15T12:00:00Z</LastModified></Contents>",
                            b.len()
                        ));
                    }
                }
                xml.push_str("</ListBucketResult>");
                return MockResponse {
                    status: 200,
                    headers: vec![("Content-Type".to_string(), "application/xml".to_string())],
                    body: xml.into_bytes(),
                };
            }

            let Some(key) = path.strip_prefix("/my-bucket/") else {
                return MockResponse {
                    status: 404,
                    headers: vec![],
                    body: b"unknown bucket".to_vec(),
                };
            };
            let key = key.to_string();

            match req.method.as_str() {
                "PUT" => {
                    let cur_etag = guard.1.get(&key).map(|(_, e)| e.clone());
                    if req.headers.get("if-none-match").map(String::as_str) == Some("*")
                        && cur_etag.is_some()
                    {
                        return MockResponse {
                            status: 412,
                            headers: vec![],
                            body: b"exists".to_vec(),
                        };
                    }
                    if let Some(if_match) = req.headers.get("if-match") {
                        let expected = if_match.trim_matches('"');
                        if cur_etag.as_deref() != Some(expected) {
                            return MockResponse {
                                status: 412,
                                headers: vec![],
                                body: b"etag mismatch".to_vec(),
                            };
                        }
                    }
                    guard.0 += 1;
                    let etag = format!("etag-{}", guard.0);
                    guard.1.insert(key, (req.body, etag.clone()));
                    MockResponse {
                        status: 200,
                        headers: vec![("ETag".to_string(), format!("\"{etag}\""))],
                        body: vec![],
                    }
                }
                "GET" | "HEAD" => {
                    let Some((bytes, etag)) = guard.1.get(&key).cloned() else {
                        return MockResponse {
                            status: 404,
                            headers: vec![],
                            body: b"not found".to_vec(),
                        };
                    };
                    if req.method == "HEAD" {
                        return MockResponse {
                            status: 200,
                            headers: vec![
                                ("ETag".to_string(), format!("\"{etag}\"")),
                                ("Content-Length".to_string(), bytes.len().to_string()),
                            ],
                            body: vec![],
                        };
                    }
                    if let Some(range) = req.headers.get("range") {
                        let r = range.trim_start_matches("bytes=");
                        let (s, e) = r.split_once('-').unwrap_or(("0", "0"));
                        let start: usize = s.parse().unwrap_or(0);
                        let end: usize = e.parse().unwrap_or(bytes.len().saturating_sub(1));
                        let end_clamped = end.min(bytes.len().saturating_sub(1));
                        let slice = if start <= end_clamped && start < bytes.len() {
                            bytes[start..=end_clamped].to_vec()
                        } else {
                            Vec::new()
                        };
                        return MockResponse {
                            status: 206,
                            headers: vec![("ETag".to_string(), format!("\"{etag}\""))],
                            body: slice,
                        };
                    }
                    MockResponse {
                        status: 200,
                        headers: vec![("ETag".to_string(), format!("\"{etag}\""))],
                        body: bytes,
                    }
                }
                "DELETE" => {
                    guard.1.remove(&key);
                    MockResponse {
                        status: 204,
                        headers: vec![],
                        body: vec![],
                    }
                }
                _ => MockResponse {
                    status: 404,
                    headers: vec![],
                    body: vec![],
                },
            }
        });

        let auth: Arc<dyn AuthProvider> = Arc::new(S3SigV4Auth::new(
            "us-east-1",
            "s3",
            Arc::new(StaticS3CredentialProvider::new(S3Credentials {
                access_key_id: "AKIA_TEST".to_string(),
                secret_access_key: "SECRET_TEST".to_string(),
                session_token: Some("SESSION_TOK".to_string()),
            })),
        ));
        let store = Arc::new(S3ObjectStore::new(
            S3Config::from_env("my-bucket", "db-prefix").with_endpoint(&base_url, true),
            auth,
        ));

        let c1 = store
            .put_conditional(
                "k.txt",
                b"hello".to_vec(),
                PutCondition::IfNoneMatchStar,
                10,
            )
            .expect("put1");
        let meta1 = match c1 {
            CasWriteOutcome::Committed(m) => m,
            other => panic!("expected Committed, got {other:?}"),
        };
        let c2 = store
            .put_conditional(
                "k.txt",
                b"world".to_vec(),
                PutCondition::IfNoneMatchStar,
                11,
            )
            .expect("put2");
        assert!(matches!(c2, CasWriteOutcome::PreconditionFailed { .. }));
        assert_eq!(
            store.get_range("k.txt", 1, 3).expect("range"),
            Some(b"ell".to_vec())
        );
        assert_eq!(store.list_prefix("k").expect("list").len(), 1);
        let c3 = store
            .put_conditional(
                "k.txt",
                b"world".to_vec(),
                PutCondition::IfMatch(meta1.etag),
                12,
            )
            .expect("put3");
        assert!(matches!(c3, CasWriteOutcome::Committed(_)));
        store.delete("k.txt").expect("delete");
        assert!(store.head("k.txt").expect("head").is_none());

        // Run a real SQLite transaction over S3!
        let mut db = LtxDatabase::open_sync(
            "s3-test.db",
            NodeConfig {
                node_id: "s3-node".to_string(),
                db_id: "app".to_string(),
                ..NodeConfig::default()
            },
            store.clone() as Arc<dyn SyncObjectStore>,
            "main",
            1_000,
        )
        .expect("open s3 db");
        db.execute_sync(
            "CREATE TABLE items(id INTEGER PRIMARY KEY, name TEXT); \
             INSERT INTO items VALUES (1, 's3-ok');",
            1_010,
        )
        .expect("insert");
        let qr = db
            .execute_sync("SELECT name FROM items WHERE id = 1;", 1_020)
            .expect("select");
        assert_eq!(qr.rows, vec![vec![SqlValue::Text("s3-ok".to_string())]]);

        stop.store(true, Ordering::Relaxed);
        let _ = handle.join();
    }
}
