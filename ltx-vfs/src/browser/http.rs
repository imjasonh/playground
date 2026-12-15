//! An [`AsyncObjectStore`] over HTTP requests to an S3-compatible endpoint.
//!
//! [`FetchStore`] turns each store call into a [`SignableRequest`], passes it
//! through a [`RequestSigner`], sends it with an [`HttpTransport`], and parses
//! the [`HttpResponse`]. The browser transport is
//! [`crate::browser::fetch::FetchTransport`]; tests use an in-memory one.
//! [`ObjectUrls`] decides the URL of every request, so the same store works
//! against S3, R2, MinIO, or a proxy that maps keys to URLs its own way.

use crate::auth::AuthProvider;
use crate::auth::HttpMethod;
use crate::auth::SignableRequest;
use crate::store::AsyncObjectStore;
use crate::store::BoxFuture;
use crate::store::CasWriteOutcome;
use crate::store::ObjectMeta;
use crate::store::PutCondition;
use crate::store::StoreError;
use crate::store::StoredObjectOpt;
use std::sync::Arc;

/// An HTTP response with its whole body read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HttpResponse {
    pub status: u16,
    pub headers: Vec<(String, String)>,
    pub body: Vec<u8>,
}

impl HttpResponse {
    /// Returns the first header named `name`, compared ASCII case-insensitively.
    pub fn header(&self, name: &str) -> Option<&str> {
        self.headers
            .iter()
            .find(|(k, _)| k.eq_ignore_ascii_case(name))
            .map(|(_, v)| v.as_str())
    }
}

/// Sends one HTTP request.
pub trait HttpTransport {
    fn send<'a>(&'a self, req: SignableRequest) -> BoxFuture<'a, Result<HttpResponse, StoreError>>;
}

/// Maps object keys to request URLs.
pub trait ObjectUrls {
    /// Returns the URL of the object `key` for `GET`, `HEAD`, `PUT`, and `DELETE`.
    fn object_url(&self, key: &str) -> String;

    /// Returns the URL of one `ListObjectsV2` page of the keys under `prefix`.
    fn list_url(&self, prefix: &str, continuation_token: Option<&str>) -> String;

    /// Returns the store key for a `<Key>` in a list response, or `None` for a
    /// key outside this store.
    fn key_from_listed(&self, listed_key: &str) -> Option<String>;
}

/// Path-style S3 URLs: `<endpoint>/<bucket>/<prefix><key>`.
///
/// Path-style addressing works with S3, R2, MinIO, and the Cloud Storage XML
/// API (`https://storage.googleapis.com`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PathStyleUrls {
    endpoint: String,
    bucket: String,
    prefix: String,
}

impl PathStyleUrls {
    /// Creates path-style URLs. A non-empty `prefix` gets a trailing `/`.
    pub fn new(endpoint: &str, bucket: &str, prefix: &str) -> Self {
        let prefix = prefix.trim_matches('/');
        Self {
            endpoint: endpoint.trim_end_matches('/').to_string(),
            bucket: bucket.to_string(),
            prefix: if prefix.is_empty() {
                String::new()
            } else {
                format!("{prefix}/")
            },
        }
    }
}

impl ObjectUrls for PathStyleUrls {
    fn object_url(&self, key: &str) -> String {
        format!(
            "{}/{}/{}",
            self.endpoint,
            encode_path(&self.bucket),
            encode_path(&format!("{}{key}", self.prefix))
        )
    }

    fn list_url(&self, prefix: &str, continuation_token: Option<&str>) -> String {
        let mut url = format!(
            "{}/{}?list-type=2&prefix={}",
            self.endpoint,
            encode_path(&self.bucket),
            encode_component(&format!("{}{prefix}", self.prefix))
        );
        if let Some(token) = continuation_token {
            url.push_str("&continuation-token=");
            url.push_str(&encode_component(token));
        }
        url
    }

    fn key_from_listed(&self, listed_key: &str) -> Option<String> {
        listed_key.strip_prefix(&self.prefix).map(str::to_string)
    }
}

/// Signs or rewrites a request before it's sent. A signer may add headers,
/// append query parameters, or swap the URL for a presigned one.
pub trait RequestSigner {
    fn sign<'a>(
        &'a self,
        req: SignableRequest,
    ) -> BoxFuture<'a, Result<SignableRequest, StoreError>>;
}

/// Sends requests as they are, for a public bucket or a local emulator.
#[derive(Debug, Default, Clone, Copy)]
pub struct Unsigned;

impl RequestSigner for Unsigned {
    fn sign<'a>(
        &'a self,
        req: SignableRequest,
    ) -> BoxFuture<'a, Result<SignableRequest, StoreError>> {
        Box::pin(async move { Ok(req) })
    }
}

/// Signs with the inner signer when there is one, and sends requests as they
/// are otherwise.
impl<S: RequestSigner> RequestSigner for Option<S> {
    fn sign<'a>(
        &'a self,
        req: SignableRequest,
    ) -> BoxFuture<'a, Result<SignableRequest, StoreError>> {
        match self {
            Some(signer) => signer.sign(req),
            None => Box::pin(async move { Ok(req) }),
        }
    }
}

/// Signs requests with an [`AuthProvider`], such as a presigner callback.
pub struct AuthProviderSigner {
    auth: Arc<dyn AuthProvider>,
    now_secs: fn() -> u64,
}

impl AuthProviderSigner {
    /// Creates a signer that passes `now_secs()` to the provider as the time.
    pub fn new(auth: Arc<dyn AuthProvider>, now_secs: fn() -> u64) -> Self {
        Self { auth, now_secs }
    }
}

impl RequestSigner for AuthProviderSigner {
    fn sign<'a>(
        &'a self,
        mut req: SignableRequest,
    ) -> BoxFuture<'a, Result<SignableRequest, StoreError>> {
        Box::pin(async move {
            self.auth
                .authorize(&mut req, (self.now_secs)())
                .map_err(|e| StoreError::Permanent(format!("{}: {e}", self.auth.name())))?;
            Ok(req)
        })
    }
}

/// An [`AsyncObjectStore`] whose every call is one or more HTTP requests.
pub struct FetchStore<T, U, S> {
    transport: T,
    urls: U,
    signer: S,
}

impl<T: HttpTransport, U: ObjectUrls, S: RequestSigner> FetchStore<T, U, S> {
    pub fn new(transport: T, urls: U, signer: S) -> Self {
        Self {
            transport,
            urls,
            signer,
        }
    }

    async fn send(&self, req: SignableRequest) -> Result<HttpResponse, StoreError> {
        let req = self.signer.sign(req).await?;
        self.transport.send(req).await
    }
}

impl<T: HttpTransport, U: ObjectUrls, S: RequestSigner> AsyncObjectStore for FetchStore<T, U, S> {
    fn get_with_meta<'a>(
        &'a self,
        key: &'a str,
    ) -> BoxFuture<'a, Result<StoredObjectOpt, StoreError>> {
        Box::pin(async move {
            let resp = self
                .send(SignableRequest::new(
                    HttpMethod::Get,
                    self.urls.object_url(key),
                ))
                .await?;
            parse_get(key, resp)
        })
    }

    fn get_range<'a>(
        &'a self,
        key: &'a str,
        offset: u64,
        len: u64,
    ) -> BoxFuture<'a, Result<Option<Vec<u8>>, StoreError>> {
        Box::pin(async move {
            if len == 0 {
                return Ok(self.head(key).await?.map(|_| Vec::new()));
            }
            let resp = self
                .send(range_request(self.urls.object_url(key), offset, len))
                .await?;
            parse_range(resp, offset, len)
        })
    }

    fn head<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<Option<ObjectMeta>, StoreError>> {
        Box::pin(async move {
            let resp = self
                .send(SignableRequest::new(
                    HttpMethod::Head,
                    self.urls.object_url(key),
                ))
                .await?;
            parse_head(key, resp)
        })
    }

    fn put_conditional<'a>(
        &'a self,
        key: &'a str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> BoxFuture<'a, Result<CasWriteOutcome, StoreError>> {
        Box::pin(async move {
            let size = data.len() as u64;
            let conditional = condition != PutCondition::Unconditional;
            let resp = self
                .send(put_request(self.urls.object_url(key), data, &condition))
                .await?;
            parse_put(key, size, now_ms, conditional, resp)
        })
    }

    fn delete<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<(), StoreError>> {
        Box::pin(async move {
            let resp = self
                .send(SignableRequest::new(
                    HttpMethod::Delete,
                    self.urls.object_url(key),
                ))
                .await?;
            match resp.status {
                200..=299 | 404 => Ok(()),
                status => Err(status_error("DELETE", status, &resp.body)),
            }
        })
    }

    fn list_prefix<'a>(
        &'a self,
        prefix: &'a str,
    ) -> BoxFuture<'a, Result<Vec<ObjectMeta>, StoreError>> {
        Box::pin(async move {
            let mut out = Vec::new();
            let mut token: Option<String> = None;
            loop {
                let url = self.urls.list_url(prefix, token.as_deref());
                let resp = self
                    .send(SignableRequest::new(HttpMethod::Get, url))
                    .await?;
                if resp.status != 200 {
                    return Err(status_error("LIST", resp.status, &resp.body));
                }
                let page = parse_list_v2(&String::from_utf8_lossy(&resp.body))?;
                out.extend(page.objects.into_iter().filter_map(|mut meta| {
                    meta.key = self.urls.key_from_listed(&meta.key)?;
                    Some(meta)
                }));
                match page.next_token {
                    Some(next) if Some(&next) != token.as_ref() => token = Some(next),
                    Some(_) => {
                        return Err(StoreError::Permanent(
                            "LIST returned the same continuation token twice".to_string(),
                        ))
                    }
                    None => break,
                }
            }
            out.sort_by(|a, b| a.key.cmp(&b.key));
            Ok(out)
        })
    }
}

/// Builds a `GET` for `len` bytes at `offset`. `len` must be positive.
pub fn range_request(url: String, offset: u64, len: u64) -> SignableRequest {
    let mut req = SignableRequest::new(HttpMethod::Get, url);
    let last = offset.saturating_add(len - 1);
    req.set_header("Range", format!("bytes={offset}-{last}"));
    req
}

/// Builds a `PUT` carrying `condition` as `If-Match` or `If-None-Match: *`.
pub fn put_request(url: String, data: Vec<u8>, condition: &PutCondition) -> SignableRequest {
    let mut req = SignableRequest::new(HttpMethod::Put, url).with_body(data);
    req.set_header("Content-Type", "application/octet-stream");
    match condition {
        PutCondition::Unconditional => {}
        PutCondition::IfNoneMatchStar => req.set_header("If-None-Match", "*"),
        PutCondition::IfMatch(etag) => req.set_header("If-Match", etag.clone()),
    }
    req
}

/// Parses the response to a whole-object `GET`.
pub fn parse_get(key: &str, resp: HttpResponse) -> Result<StoredObjectOpt, StoreError> {
    match resp.status {
        200 => {
            let mut meta = meta_from_headers(key, &resp)?;
            meta.size = resp.body.len() as u64;
            Ok(Some((resp.body, meta)))
        }
        404 => Ok(None),
        status => Err(status_error("GET", status, &resp.body)),
    }
}

/// Parses the response to [`range_request`]. A server that ignores `Range` and
/// answers `200` gets its body sliced; `416` means `offset` is past the end.
pub fn parse_range(
    resp: HttpResponse,
    offset: u64,
    len: u64,
) -> Result<Option<Vec<u8>>, StoreError> {
    match resp.status {
        206 => {
            let mut body = resp.body;
            body.truncate(usize::try_from(len).unwrap_or(usize::MAX));
            Ok(Some(body))
        }
        200 => {
            let start = usize::try_from(offset)
                .unwrap_or(usize::MAX)
                .min(resp.body.len());
            let end = start
                .saturating_add(usize::try_from(len).unwrap_or(usize::MAX))
                .min(resp.body.len());
            Ok(Some(resp.body[start..end].to_vec()))
        }
        416 => Ok(Some(Vec::new())),
        404 => Ok(None),
        status => Err(status_error("GET range", status, &resp.body)),
    }
}

/// Parses the response to a `HEAD`.
pub fn parse_head(key: &str, resp: HttpResponse) -> Result<Option<ObjectMeta>, StoreError> {
    match resp.status {
        200 => {
            let mut meta = meta_from_headers(key, &resp)?;
            meta.size = resp
                .header("Content-Length")
                .and_then(|v| v.trim().parse().ok())
                .ok_or_else(|| {
                    StoreError::Permanent(format!("HEAD {key}: no readable Content-Length"))
                })?;
            Ok(Some(meta))
        }
        404 => Ok(None),
        status => Err(status_error("HEAD", status, &[])),
    }
}

/// Parses the response to [`put_request`]. `412`, and for a conditional put
/// `409` (S3's answer to a concurrent conditional write), mean the condition
/// failed.
pub fn parse_put(
    key: &str,
    size: u64,
    now_ms: i64,
    conditional: bool,
    resp: HttpResponse,
) -> Result<CasWriteOutcome, StoreError> {
    match resp.status {
        200..=299 => {
            let etag = resp
                .header("ETag")
                .ok_or_else(|| missing_etag("PUT", key))?;
            Ok(CasWriteOutcome::Committed(ObjectMeta {
                key: key.to_string(),
                etag: etag.to_string(),
                size,
                last_modified_ms: now_ms,
            }))
        }
        412 => Ok(CasWriteOutcome::PreconditionFailed { current_etag: None }),
        409 if conditional => Ok(CasWriteOutcome::PreconditionFailed { current_etag: None }),
        status => Err(status_error("PUT", status, &resp.body)),
    }
}

fn meta_from_headers(key: &str, resp: &HttpResponse) -> Result<ObjectMeta, StoreError> {
    let etag = resp
        .header("ETag")
        .ok_or_else(|| missing_etag("GET", key))?;
    Ok(ObjectMeta {
        key: key.to_string(),
        etag: etag.to_string(),
        size: 0,
        last_modified_ms: resp
            .header("Last-Modified")
            .and_then(parse_http_date_ms)
            .unwrap_or(0),
    })
}

fn missing_etag(op: &str, key: &str) -> StoreError {
    StoreError::Permanent(format!(
        "{op} {key}: response has no ETag header; a browser reads it only when the \
         bucket's CORS rule lists ETag in Access-Control-Expose-Headers"
    ))
}

/// Classifies a failed status: `408`, `429`, and `5xx` are worth retrying.
pub fn status_error(op: &str, status: u16, body: &[u8]) -> StoreError {
    let body = String::from_utf8_lossy(&body[..body.len().min(256)]);
    let msg = format!("{op} returned HTTP {status}: {body}");
    match status {
        408 | 429 | 500..=599 => StoreError::Transient(msg),
        _ => StoreError::Permanent(msg),
    }
}

/// One page of a `ListObjectsV2` response. Keys are as listed, prefix included.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ListPage {
    pub objects: Vec<ObjectMeta>,
    pub next_token: Option<String>,
}

/// Parses a `ListObjectsV2` XML response.
pub fn parse_list_v2(xml: &str) -> Result<ListPage, StoreError> {
    if !xml.contains("<ListBucketResult") {
        return Err(StoreError::Permanent(format!(
            "LIST response isn't a ListBucketResult: {}",
            &xml[..xml.len().min(128)]
        )));
    }
    let mut objects = Vec::new();
    let mut rest = xml;
    while let Some(start) = rest.find("<Contents>") {
        let after = &rest[start + "<Contents>".len()..];
        let end = after
            .find("</Contents>")
            .ok_or_else(|| StoreError::Permanent("LIST: unclosed <Contents>".to_string()))?;
        let block = &after[..end];
        rest = &after[end..];
        let key = xml_text(block, "Key")
            .ok_or_else(|| StoreError::Permanent("LIST: <Contents> without <Key>".to_string()))?;
        objects.push(ObjectMeta {
            key,
            etag: xml_text(block, "ETag").unwrap_or_default(),
            size: xml_text(block, "Size")
                .and_then(|s| s.trim().parse().ok())
                .unwrap_or(0),
            last_modified_ms: xml_text(block, "LastModified")
                .as_deref()
                .and_then(parse_iso8601_ms)
                .unwrap_or(0),
        });
    }
    let truncated = xml_text(xml, "IsTruncated").is_some_and(|v| v.trim() == "true");
    let next_token = xml_text(xml, "NextContinuationToken").filter(|t| !t.is_empty());
    if truncated && next_token.is_none() {
        return Err(StoreError::Permanent(
            "LIST is truncated but has no NextContinuationToken".to_string(),
        ));
    }
    Ok(ListPage {
        objects,
        next_token: next_token.filter(|_| truncated),
    })
}

fn xml_text(xml: &str, tag: &str) -> Option<String> {
    let open = format!("<{tag}>");
    let start = xml.find(&open)? + open.len();
    let end = xml[start..].find(&format!("</{tag}>"))? + start;
    Some(xml_unescape(&xml[start..end]))
}

fn xml_unescape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut rest = s;
    while let Some(amp) = rest.find('&') {
        out.push_str(&rest[..amp]);
        let tail = &rest[amp..];
        let Some(semi) = tail.find(';') else {
            out.push_str(tail);
            return out;
        };
        let entity = &tail[1..semi];
        let decoded = match entity {
            "amp" => Some('&'),
            "lt" => Some('<'),
            "gt" => Some('>'),
            "quot" => Some('"'),
            "apos" => Some('\''),
            _ => entity
                .strip_prefix("#x")
                .map(|hex| u32::from_str_radix(hex, 16))
                .or_else(|| entity.strip_prefix('#').map(str::parse))
                .and_then(Result::ok)
                .and_then(char::from_u32),
        };
        match decoded {
            Some(c) => {
                out.push(c);
                rest = &tail[semi + 1..];
            }
            None => {
                out.push('&');
                rest = &tail[1..];
            }
        }
    }
    out.push_str(rest);
    out
}

/// Percent-encodes everything but unreserved characters and `/`.
pub fn encode_path(s: &str) -> String {
    encode(s, true)
}

/// Percent-encodes everything but unreserved characters.
pub fn encode_component(s: &str) -> String {
    encode(s, false)
}

fn encode(s: &str, keep_slash: bool) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || b"-._~".contains(&b) || (keep_slash && b == b'/') {
            out.push(char::from(b));
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

/// Parses an IMF-fixdate such as `Sun, 06 Nov 1994 08:49:37 GMT`.
pub fn parse_http_date_ms(s: &str) -> Option<i64> {
    let mut parts = s.split_whitespace();
    let _weekday = parts.next()?;
    let day: u32 = parts.next()?.parse().ok()?;
    let month = match parts.next()? {
        "Jan" => 1,
        "Feb" => 2,
        "Mar" => 3,
        "Apr" => 4,
        "May" => 5,
        "Jun" => 6,
        "Jul" => 7,
        "Aug" => 8,
        "Sep" => 9,
        "Oct" => 10,
        "Nov" => 11,
        "Dec" => 12,
        _ => return None,
    };
    let year: i64 = parts.next()?.parse().ok()?;
    let (h, m, sec) = parse_hms(parts.next()?)?;
    if parts.next()? != "GMT" {
        return None;
    }
    unix_ms(year, month, day, h, m, sec, 0)
}

/// Parses an ISO 8601 UTC time such as `2009-10-12T17:50:30.000Z`.
pub fn parse_iso8601_ms(s: &str) -> Option<i64> {
    let s = s.trim().strip_suffix('Z')?;
    let (date, time) = s.split_once('T')?;
    let mut d = date.split('-');
    let year: i64 = d.next()?.parse().ok()?;
    let month: u32 = d.next()?.parse().ok()?;
    let day: u32 = d.next()?.parse().ok()?;
    let (hms, frac) = time.split_once('.').unwrap_or((time, ""));
    let (h, m, sec) = parse_hms(hms)?;
    if !frac.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let millis = format!("{frac:0<3}")[..3].parse().ok()?;
    unix_ms(year, month, day, h, m, sec, millis)
}

fn parse_hms(s: &str) -> Option<(u32, u32, u32)> {
    let mut t = s.split(':');
    let h = t.next()?.parse().ok()?;
    let m = t.next()?.parse().ok()?;
    let sec = t.next()?.parse().ok()?;
    t.next().is_none().then_some((h, m, sec))
}

fn unix_ms(year: i64, month: u32, day: u32, h: u32, m: u32, sec: u32, millis: i64) -> Option<i64> {
    if !(0..=9999).contains(&year)
        || !(1..=12).contains(&month)
        || !(1..=31).contains(&day)
        || h > 23
        || m > 59
        || sec > 60
    {
        return None;
    }
    // Howard Hinnant's days_from_civil.
    let y = if month <= 2 { year - 1 } else { year };
    let era = y.div_euclid(400);
    let yoe = y - era * 400;
    let mp = (i64::from(month) + 9) % 12;
    let doy = (153 * mp + 2) / 5 + i64::from(day) - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    let days = era * 146_097 + doe - 719_468;
    let secs = days * 86_400 + i64::from(h) * 3_600 + i64::from(m) * 60 + i64::from(sec);
    Some(secs * 1_000 + millis)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::auth::AuthError;
    use crate::browser::mock_s3::MockS3;
    use crate::store::poll_immediate;

    fn resp(status: u16, headers: &[(&str, &str)], body: &[u8]) -> HttpResponse {
        HttpResponse {
            status,
            headers: headers
                .iter()
                .map(|(k, v)| (k.to_string(), v.to_string()))
                .collect(),
            body: body.to_vec(),
        }
    }

    #[test]
    fn path_style_urls_encode_keys_and_strip_the_prefix() {
        let urls = PathStyleUrls::new("http://localhost:9000/", "my-bucket", "/dbs/");
        assert_eq!(
            urls.object_url("app/main/l0/a b+c.ltx"),
            "http://localhost:9000/my-bucket/dbs/app/main/l0/a%20b%2Bc.ltx"
        );
        assert_eq!(
            urls.list_url("app/refs/", Some("tok/=")),
            "http://localhost:9000/my-bucket?list-type=2&prefix=dbs%2Fapp%2Frefs%2F\
             &continuation-token=tok%2F%3D"
        );
        assert_eq!(
            urls.key_from_listed("dbs/app/refs/main.json").as_deref(),
            Some("app/refs/main.json")
        );
        assert_eq!(urls.key_from_listed("other/x"), None);
        let bare = PathStyleUrls::new("https://s3.example", "b", "");
        assert_eq!(bare.object_url("k"), "https://s3.example/b/k");
    }

    #[test]
    fn puts_carry_their_condition() {
        let req = put_request("u".to_string(), vec![1], &PutCondition::IfNoneMatchStar);
        assert_eq!(req.method, HttpMethod::Put);
        assert_eq!(req.header("if-none-match"), Some("*"));
        assert_eq!(req.header("If-Match"), None);
        let req = put_request(
            "u".to_string(),
            vec![],
            &PutCondition::IfMatch("\"e1\"".to_string()),
        );
        assert_eq!(req.header("If-Match"), Some("\"e1\""));
        let req = put_request("u".to_string(), vec![], &PutCondition::Unconditional);
        assert_eq!(req.header("If-Match"), None);
        assert_eq!(req.header("If-None-Match"), None);
    }

    #[test]
    fn put_responses_map_to_cas_outcomes() {
        let ok = parse_put("k", 3, 7, true, resp(200, &[("etag", "\"x\"")], b"")).unwrap();
        assert_eq!(
            ok,
            CasWriteOutcome::Committed(ObjectMeta {
                key: "k".to_string(),
                etag: "\"x\"".to_string(),
                size: 3,
                last_modified_ms: 7,
            })
        );
        for (status, conditional) in [(412, true), (412, false), (409, true)] {
            assert_eq!(
                parse_put("k", 0, 0, conditional, resp(status, &[], b"")).unwrap(),
                CasWriteOutcome::PreconditionFailed { current_etag: None },
                "{status}"
            );
        }
        assert!(matches!(
            parse_put("k", 0, 0, false, resp(409, &[], b"")),
            Err(StoreError::Permanent(_))
        ));
        assert!(matches!(
            parse_put("k", 0, 0, true, resp(503, &[], b"slow down")),
            Err(StoreError::Transient(m)) if m.contains("slow down")
        ));
        assert!(matches!(
            parse_put("k", 0, 0, true, resp(200, &[], b"")),
            Err(StoreError::Permanent(m)) if m.contains("Access-Control-Expose-Headers")
        ));
    }

    #[test]
    fn range_requests_and_responses() {
        let req = range_request("u".to_string(), 10, 5);
        assert_eq!(req.header("Range"), Some("bytes=10-14"));
        assert_eq!(
            parse_range(resp(206, &[], b"abcde"), 10, 5).unwrap(),
            Some(b"abcde".to_vec())
        );
        assert_eq!(
            parse_range(resp(200, &[], b"0123456789"), 3, 4).unwrap(),
            Some(b"3456".to_vec())
        );
        assert_eq!(
            parse_range(resp(200, &[], b"0123"), 9, 4).unwrap(),
            Some(vec![])
        );
        assert_eq!(
            parse_range(resp(416, &[], b""), 9, 4).unwrap(),
            Some(vec![])
        );
        assert_eq!(parse_range(resp(404, &[], b""), 0, 4).unwrap(), None);
        assert!(parse_range(resp(403, &[], b""), 0, 4).is_err());
    }

    #[test]
    fn get_and_head_read_metadata_headers() {
        let headers = [
            ("ETag", "\"abc\""),
            ("Content-Length", "4"),
            ("Last-Modified", "Sun, 06 Nov 1994 08:49:37 GMT"),
        ];
        let (body, meta) = parse_get("k", resp(200, &headers, b"data"))
            .unwrap()
            .unwrap();
        assert_eq!(body, b"data");
        assert_eq!(meta.etag, "\"abc\"");
        assert_eq!(meta.size, 4);
        assert_eq!(meta.last_modified_ms, 784_111_777_000);
        assert_eq!(parse_get("k", resp(404, &[], b"")).unwrap(), None);
        let head = parse_head("k", resp(200, &headers, b"")).unwrap().unwrap();
        assert_eq!(head.size, 4);
        assert_eq!(parse_head("k", resp(404, &[], b"")).unwrap(), None);
        assert!(parse_head("k", resp(200, &[("ETag", "e")], b"")).is_err());
    }

    #[test]
    fn list_v2_parses_pages_and_escapes() {
        let xml = r#"<?xml version="1.0" encoding="UTF-8"?>
<ListBucketResult xmlns="http://s3.amazonaws.com/doc/2006-03-01/">
  <Name>b</Name><Prefix>p/</Prefix><KeyCount>2</KeyCount>
  <IsTruncated>true</IsTruncated>
  <NextContinuationToken>1ueGcxLPRx1Tr/XYExHnhbYLgveDs2J/wm36Hy4vbOwM=</NextContinuationToken>
  <Contents><Key>p/a&amp;b.json</Key><LastModified>2009-10-12T17:50:30.000Z</LastModified>
    <ETag>&quot;fba9dede5f27731c9771645a39863328&quot;</ETag><Size>434234</Size></Contents>
  <Contents><Key>p/c&#x2F;d</Key><ETag>"e2"</ETag><Size>1</Size></Contents>
</ListBucketResult>"#;
        let page = parse_list_v2(xml).unwrap();
        assert_eq!(page.objects.len(), 2);
        assert_eq!(page.objects[0].key, "p/a&b.json");
        assert_eq!(page.objects[0].etag, "\"fba9dede5f27731c9771645a39863328\"");
        assert_eq!(page.objects[0].size, 434_234);
        assert_eq!(page.objects[0].last_modified_ms, 1_255_369_830_000);
        assert_eq!(page.objects[1].key, "p/c/d");
        assert_eq!(
            page.next_token.as_deref(),
            Some("1ueGcxLPRx1Tr/XYExHnhbYLgveDs2J/wm36Hy4vbOwM=")
        );

        let last =
            parse_list_v2("<ListBucketResult><IsTruncated>false</IsTruncated></ListBucketResult>")
                .unwrap();
        assert!(last.objects.is_empty());
        assert_eq!(last.next_token, None);
        assert!(parse_list_v2("<Error><Code>AccessDenied</Code></Error>").is_err());
        assert!(parse_list_v2(
            "<ListBucketResult><IsTruncated>true</IsTruncated></ListBucketResult>"
        )
        .is_err());
    }

    #[test]
    fn dates_parse() {
        assert_eq!(parse_iso8601_ms("1970-01-01T00:00:00Z"), Some(0));
        assert_eq!(
            parse_iso8601_ms("2024-02-29T23:59:59.5Z"),
            Some(1_709_251_199_500)
        );
        assert_eq!(parse_iso8601_ms("2024-02-29 23:59:59Z"), None);
        assert_eq!(parse_iso8601_ms("2024-02-29T23:59:59.ééZ"), None);
        assert_eq!(parse_iso8601_ms("2024-02-29T23:59:59.-5Z"), None);
        assert_eq!(
            parse_iso8601_ms("-9223372036854775808-01-01T00:00:00Z"),
            None
        );
        assert_eq!(
            parse_http_date_ms("Thu, 01 Jan 1970 00:00:01 GMT"),
            Some(1_000)
        );
        assert_eq!(parse_http_date_ms("Thu, 01 Foo 1970 00:00:01 GMT"), None);
        assert_eq!(
            parse_http_date_ms("Thu, 01 Jan 9223372036854775807 00:00:01 GMT"),
            None
        );
    }

    #[test]
    fn status_errors_classify_retries() {
        for status in [408, 429, 500, 503] {
            assert!(matches!(
                status_error("GET", status, b""),
                StoreError::Transient(_)
            ));
        }
        for status in [400, 403, 404] {
            assert!(matches!(
                status_error("GET", status, b""),
                StoreError::Permanent(_)
            ));
        }
    }

    fn store() -> (MockS3, FetchStore<MockS3, PathStyleUrls, Unsigned>) {
        let s3 = MockS3::new("bucket");
        let urls = PathStyleUrls::new("http://s3.test", "bucket", "pre");
        (s3.clone(), FetchStore::new(s3, urls, Unsigned))
    }

    #[test]
    fn fetch_store_round_trips_against_mock_s3() {
        let (s3, store) = store();
        let put = |key: &str, cond: PutCondition| {
            poll_immediate(store.put_conditional(key, key.as_bytes().to_vec(), cond, 5)).unwrap()
        };
        let CasWriteOutcome::Committed(meta) =
            put("db/refs/main.json", PutCondition::IfNoneMatchStar)
        else {
            panic!("first create must commit");
        };
        assert_eq!(
            put("db/refs/main.json", PutCondition::IfNoneMatchStar),
            CasWriteOutcome::PreconditionFailed { current_etag: None }
        );
        assert_eq!(
            put(
                "db/refs/main.json",
                PutCondition::IfMatch("\"stale\"".to_string())
            ),
            CasWriteOutcome::PreconditionFailed { current_etag: None }
        );
        assert!(matches!(
            put("db/refs/main.json", PutCondition::IfMatch(meta.etag.clone())),
            CasWriteOutcome::Committed(m) if m.etag != meta.etag
        ));
        assert!(s3.keys().contains(&"pre/db/refs/main.json".to_string()));

        let (body, got) = poll_immediate(store.get_with_meta("db/refs/main.json"))
            .unwrap()
            .unwrap();
        assert_eq!(body, b"db/refs/main.json");
        assert_eq!(got.size, body.len() as u64);
        assert_eq!(
            poll_immediate(store.get_range("db/refs/main.json", 3, 4)).unwrap(),
            Some(b"refs".to_vec())
        );
        assert_eq!(
            poll_immediate(store.get_range("db/refs/main.json", 100, 4)).unwrap(),
            Some(vec![])
        );
        let ranges = s3.range_requests();
        assert_eq!(
            poll_immediate(store.get_range("db/refs/main.json", 0, 0)).unwrap(),
            Some(vec![])
        );
        assert_eq!(s3.range_requests(), ranges, "an empty range is a HEAD");
        assert_eq!(
            poll_immediate(store.get_range("missing", 0, 4)).unwrap(),
            None
        );
        assert_eq!(
            poll_immediate(store.head("db/refs/main.json"))
                .unwrap()
                .unwrap()
                .size,
            17
        );
        assert_eq!(poll_immediate(store.head("missing")).unwrap(), None);

        poll_immediate(store.delete("db/refs/main.json")).unwrap();
        poll_immediate(store.delete("db/refs/main.json")).unwrap();
        assert_eq!(
            poll_immediate(store.head("db/refs/main.json")).unwrap(),
            None
        );
    }

    #[test]
    fn list_prefix_follows_continuation_tokens() {
        let (s3, store) = store();
        s3.set_max_keys(2);
        for i in 0..5 {
            let key = format!("db/refs/b{i}.json");
            poll_immediate(store.put_conditional(&key, vec![], PutCondition::Unconditional, 0))
                .unwrap();
        }
        poll_immediate(store.put_conditional("db/other", vec![], PutCondition::Unconditional, 0))
            .unwrap();
        let listed = poll_immediate(store.list_prefix("db/refs/")).unwrap();
        let keys: Vec<_> = listed.iter().map(|m| m.key.as_str()).collect();
        assert_eq!(
            keys,
            [
                "db/refs/b0.json",
                "db/refs/b1.json",
                "db/refs/b2.json",
                "db/refs/b3.json",
                "db/refs/b4.json"
            ]
        );
        assert_eq!(s3.list_requests(), 3);
    }

    struct PresignByQuery;

    impl AuthProvider for PresignByQuery {
        fn name(&self) -> &'static str {
            "presign-test"
        }

        fn authorize(&self, req: &mut SignableRequest, now_secs: u64) -> Result<(), AuthError> {
            if req.method == HttpMethod::Delete {
                return Err(AuthError::Signing("no deletes".to_string()));
            }
            let sep = if req.url.contains('?') { '&' } else { '?' };
            req.url = format!("{}{sep}sig=ok&t={now_secs}", req.url);
            Ok(())
        }
    }

    #[test]
    fn signer_rewrites_every_request() {
        let s3 = MockS3::new("bucket");
        s3.require_query("sig=ok&t=42");
        let store = FetchStore::new(
            s3.clone(),
            PathStyleUrls::new("http://s3.test", "bucket", ""),
            AuthProviderSigner::new(Arc::new(PresignByQuery), || 42),
        );
        assert!(matches!(
            poll_immediate(store.put_conditional("k", vec![1], PutCondition::IfNoneMatchStar, 0)),
            Ok(CasWriteOutcome::Committed(_))
        ));
        assert_eq!(poll_immediate(store.list_prefix("")).unwrap().len(), 1);
        assert!(matches!(
            poll_immediate(store.delete("k")),
            Err(StoreError::Permanent(m)) if m.contains("presign-test")
        ));

        let optional = FetchStore::new(
            s3.clone(),
            PathStyleUrls::new("http://s3.test", "bucket", ""),
            Some(AuthProviderSigner::new(Arc::new(PresignByQuery), || 42)),
        );
        assert_eq!(poll_immediate(optional.head("k")).unwrap().unwrap().size, 1);

        let unsigned = FetchStore::new(
            s3,
            PathStyleUrls::new("http://s3.test", "bucket", ""),
            None::<Unsigned>,
        );
        assert!(matches!(
            poll_immediate(unsigned.head("k")),
            Err(StoreError::Permanent(m)) if m.contains("403")
        ));
    }
}
