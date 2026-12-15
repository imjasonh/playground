//! Azure Blob Storage object store, authorized by a shared access signature
//! (SAS) or any other [`AuthProvider`].
//!
//! Writes are block blobs uploaded in one `Put Blob` call. Conditional writes
//! use `If-Match` and `If-None-Match: *`; Azure answers a failed `If-Match`
//! with `412 ConditionNotMet` and an existing blob under `If-None-Match: *`
//! with `409 BlobAlreadyExists`, and both become
//! [`CasWriteOutcome::PreconditionFailed`].

use crate::auth::AuthProvider;
use crate::auth::AzureSasAuth;
use crate::auth::HttpMethod;
use crate::auth::SignableRequest;
use crate::cloud_store::classify_http_error;
use crate::cloud_store::extract_xml_tag;
use crate::cloud_store::http_object_store_impls;
use crate::cloud_store::join_prefix;
use crate::cloud_store::normalize_prefix;
use crate::cloud_store::now_unix_ms;
use crate::cloud_store::parse_http_date_ms;
use crate::cloud_store::percent_encode_component;
use crate::cloud_store::percent_encode_path;
use crate::cloud_store::range_header;
use crate::cloud_store::strip_key_prefix;
use crate::cloud_store::xml_blocks;
use crate::cloud_store::xml_unescape;
use crate::cloud_store::HttpResponse;
use crate::cloud_store::HttpTransport;
use crate::cloud_store::UreqTransport;
use crate::store::CasWriteOutcome;
use crate::store::ObjectMeta;
use crate::store::PutCondition;
use crate::store::StoreError;
use std::sync::Arc;

/// The Blob service REST API version the store sends as `x-ms-version`.
const AZURE_API_VERSION: &str = "2023-11-03";
const SAS_ENV: &str = "AZURE_STORAGE_SAS_TOKEN";
const ENDPOINT_ENV: &str = "AZURE_STORAGE_BLOB_ENDPOINT";

/// Location of an Azure Blob Storage container and key prefix.
#[derive(Debug, Clone)]
pub struct AzureConfig {
    pub container: String,
    pub prefix: String,
    /// Blob service endpoint without the container, such as
    /// `https://<account>.blob.core.windows.net` or Azurite's
    /// `http://127.0.0.1:10000/devstoreaccount1`.
    pub endpoint: String,
}

impl AzureConfig {
    /// Uses `AZURE_STORAGE_BLOB_ENDPOINT` when it is set, and otherwise
    /// `https://<account>.blob.core.windows.net`.
    pub fn new(
        account: impl Into<String>,
        container: impl Into<String>,
        prefix: impl Into<String>,
    ) -> Self {
        let account = account.into();
        let endpoint = std::env::var(ENDPOINT_ENV)
            .ok()
            .filter(|v| !v.trim().is_empty())
            .unwrap_or_else(|| format!("https://{account}.blob.core.windows.net"));
        Self {
            container: container.into(),
            prefix: normalize_prefix(&prefix.into()),
            endpoint: endpoint.trim_end_matches('/').to_string(),
        }
    }

    pub fn with_endpoint(mut self, endpoint: impl Into<String>) -> Self {
        self.endpoint = endpoint.into().trim_end_matches('/').to_string();
        self
    }
}

/// Azure Blob Storage store parameterized over any [`AuthProvider`] and
/// [`HttpTransport`].
pub struct AzureBlobStore<T = UreqTransport> {
    cfg: AzureConfig,
    auth: Arc<dyn AuthProvider>,
    transport: T,
}

/// Blocking [`AzureBlobStore`], a [`crate::store::SyncObjectStore`].
pub type AzureBlobObjectStore = AzureBlobStore<UreqTransport>;

impl AzureBlobStore<UreqTransport> {
    pub fn new(cfg: AzureConfig, auth: Arc<dyn AuthProvider>) -> Self {
        Self::with_transport(cfg, auth, UreqTransport::new())
    }

    /// Creates a store authorized by the SAS in `AZURE_STORAGE_SAS_TOKEN`.
    pub fn from_env(account: &str, container: &str, prefix: &str) -> Result<Self, StoreError> {
        Ok(Self::new(
            AzureConfig::new(account, container, prefix),
            sas_auth(None)?,
        ))
    }
}

impl<T: HttpTransport> AzureBlobStore<T> {
    pub fn with_transport(cfg: AzureConfig, auth: Arc<dyn AuthProvider>, transport: T) -> Self {
        Self {
            cfg,
            auth,
            transport,
        }
    }

    async fn send(&self, mut req: SignableRequest) -> Result<HttpResponse, StoreError> {
        req.set_header("x-ms-version", AZURE_API_VERSION);
        self.transport.send(&self.auth, req).await
    }

    fn container_url(&self) -> String {
        format!(
            "{}/{}",
            self.cfg.endpoint,
            percent_encode_component(&self.cfg.container)
        )
    }

    fn blob_url(&self, key: &str) -> String {
        let full = join_prefix(&self.cfg.prefix, key);
        format!("{}/{}", self.container_url(), percent_encode_path(&full))
    }

    fn meta_from_headers(key: &str, resp: &HttpResponse, size: u64) -> ObjectMeta {
        ObjectMeta {
            key: key.to_string(),
            etag: resp.etag().unwrap_or_default(),
            size,
            last_modified_ms: resp
                .header("last-modified")
                .and_then(parse_http_date_ms)
                .unwrap_or_else(now_unix_ms),
        }
    }

    async fn op_get_with_meta(
        &self,
        key: &str,
    ) -> Result<Option<(Vec<u8>, ObjectMeta)>, StoreError> {
        let resp = self
            .send(SignableRequest::new(HttpMethod::Get, self.blob_url(key)))
            .await?;
        if resp.status == 404 {
            return Ok(None);
        }
        if !resp.is_success() {
            return Err(classify_http_error("Azure GET", resp.status, &resp.body));
        }
        let meta = Self::meta_from_headers(key, &resp, resp.body.len() as u64);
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
        let mut req = SignableRequest::new(HttpMethod::Get, self.blob_url(key));
        req.set_header("Range", range_header(offset, len));
        let resp = self.send(req).await?;
        match resp.status {
            404 => Ok(None),
            416 => Ok(Some(Vec::new())),
            _ if resp.is_success() => Ok(Some(resp.body)),
            _ => Err(classify_http_error(
                "Azure GET Range",
                resp.status,
                &resp.body,
            )),
        }
    }

    async fn op_head(&self, key: &str) -> Result<Option<ObjectMeta>, StoreError> {
        let resp = self
            .send(SignableRequest::new(HttpMethod::Head, self.blob_url(key)))
            .await?;
        if resp.status == 404 {
            return Ok(None);
        }
        if !resp.is_success() {
            return Err(classify_http_error("Azure HEAD", resp.status, &resp.body));
        }
        let size = resp
            .header("content-length")
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(0);
        Ok(Some(Self::meta_from_headers(key, &resp, size)))
    }

    async fn op_put(
        &self,
        key: &str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> Result<CasWriteOutcome, StoreError> {
        let size = data.len() as u64;
        let mut req = SignableRequest::new(HttpMethod::Put, self.blob_url(key)).with_body(data);
        req.set_header("x-ms-blob-type", "BlockBlob");
        req.set_header("Content-Type", "application/octet-stream");
        match &condition {
            PutCondition::Unconditional => {}
            PutCondition::IfNoneMatchStar => req.set_header("If-None-Match", "*"),
            PutCondition::IfMatch(etag) => {
                req.set_header("If-Match", format!("\"{}\"", etag.trim_matches('"')));
            }
        }
        let resp = self.send(req).await?;
        let lost_race = resp.status == 412
            || (resp.status == 409 && resp.header("x-ms-error-code") == Some("BlobAlreadyExists"));
        if lost_race {
            let current_etag = self.op_head(key).await.ok().flatten().map(|m| m.etag);
            return Ok(CasWriteOutcome::PreconditionFailed { current_etag });
        }
        if !resp.is_success() {
            return Err(classify_http_error("Azure PUT", resp.status, &resp.body));
        }
        Ok(CasWriteOutcome::Committed(ObjectMeta {
            key: key.to_string(),
            etag: resp.etag().unwrap_or_default(),
            size,
            last_modified_ms: now_ms,
        }))
    }

    async fn op_delete(&self, key: &str) -> Result<(), StoreError> {
        let resp = self
            .send(SignableRequest::new(HttpMethod::Delete, self.blob_url(key)))
            .await?;
        if resp.status == 404 || resp.is_success() {
            return Ok(());
        }
        Err(classify_http_error("Azure DELETE", resp.status, &resp.body))
    }

    async fn op_list(&self, prefix: &str) -> Result<Vec<ObjectMeta>, StoreError> {
        let full_prefix = join_prefix(&self.cfg.prefix, prefix);
        let mut out = Vec::new();
        let mut marker: Option<String> = None;
        loop {
            let mut url = format!(
                "{}?restype=container&comp=list&prefix={}",
                self.container_url(),
                percent_encode_component(&full_prefix)
            );
            if let Some(m) = &marker {
                url.push_str("&marker=");
                url.push_str(&percent_encode_component(m));
            }
            let resp = self
                .send(SignableRequest::new(HttpMethod::Get, url))
                .await?;
            if !resp.is_success() {
                return Err(classify_http_error("Azure LIST", resp.status, &resp.body));
            }
            let xml = String::from_utf8_lossy(&resp.body);
            let (items, next) = parse_list_blobs_xml(&xml);
            out.extend(items.into_iter().map(|mut m| {
                m.key = strip_key_prefix(&self.cfg.prefix, &m.key);
                m
            }));
            match next {
                Some(m) if !m.is_empty() => marker = Some(m),
                _ => break,
            }
        }
        out.sort_by(|a, b| a.key.cmp(&b.key));
        Ok(out)
    }
}

http_object_store_impls!(AzureBlobStore);

fn parse_list_blobs_xml(xml: &str) -> (Vec<ObjectMeta>, Option<String>) {
    let items = xml_blocks(xml, "Blob")
        .into_iter()
        .filter_map(|block| {
            let name = extract_xml_tag(block, "Name")?;
            Some(ObjectMeta {
                key: xml_unescape(name),
                etag: extract_xml_tag(block, "Etag")
                    .map(xml_unescape)
                    .map(|e| e.trim_matches('"').to_string())
                    .unwrap_or_default(),
                size: extract_xml_tag(block, "Content-Length")
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(0),
                last_modified_ms: extract_xml_tag(block, "Last-Modified")
                    .and_then(parse_http_date_ms)
                    .unwrap_or(0),
            })
        })
        .collect();
    let next = extract_xml_tag(xml, "NextMarker").map(xml_unescape);
    (items, next)
}

/// Returns SAS auth from `sas`, or from `AZURE_STORAGE_SAS_TOKEN` when `sas`
/// is `None`.
pub(crate) fn sas_auth(sas: Option<&str>) -> Result<Arc<dyn AuthProvider>, StoreError> {
    let sas = match sas {
        Some(s) => s.to_string(),
        None => std::env::var(SAS_ENV)
            .ok()
            .filter(|v| !v.trim().is_empty())
            .ok_or_else(|| {
                StoreError::Permanent(format!("{SAS_ENV} must hold a SAS for Azure Blob Storage"))
            })?,
    };
    let auth = AzureSasAuth::new(sas).map_err(|e| StoreError::Permanent(e.to_string()))?;
    Ok(Arc::new(auth))
}

/// An Azure location parsed from a URI, with the SAS from its query string
/// if it had one.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct AzureUri {
    pub(crate) endpoint: Option<String>,
    pub(crate) account: String,
    pub(crate) container: String,
    pub(crate) prefix: String,
    pub(crate) sas: Option<String>,
}

/// Parses `az://<account>/<container>[/<prefix>]` and
/// `https://<account>.blob.core.windows.net/<container>[/<prefix>][?<sas>]`.
/// Returns `None` for any other URI.
pub(crate) fn parse_azure_uri(uri: &str) -> Option<Result<AzureUri, StoreError>> {
    let (endpoint, account, rest) = if let Some(rest) = uri.strip_prefix("az://") {
        let (account, rest) = rest.split_once('/').unwrap_or((rest, ""));
        (None, account.to_string(), rest)
    } else {
        let after = uri.strip_prefix("https://")?;
        let (host, rest) = after.split_once('/').unwrap_or((after, ""));
        let account = host.strip_suffix(".blob.core.windows.net")?;
        (Some(format!("https://{host}")), account.to_string(), rest)
    };
    let (path, sas) = match rest.split_once('?') {
        Some((p, q)) => (p, Some(q.to_string())),
        None => (rest, None),
    };
    let path = path.trim_matches('/');
    let (container, prefix) = path.split_once('/').unwrap_or((path, ""));
    if account.is_empty() || container.is_empty() {
        return Some(Err(StoreError::Permanent(format!(
            "Azure URI {uri} needs an account and a container"
        ))));
    }
    Some(Ok(AzureUri {
        endpoint,
        account,
        container: container.to_string(),
        prefix: prefix.to_string(),
        sas,
    }))
}

/// Opens the store an [`AzureUri`] names over `transport`. The SAS comes from
/// the URI's query string or, without one, from `AZURE_STORAGE_SAS_TOKEN`.
pub(crate) fn open_azure_uri<T: HttpTransport>(
    parsed: AzureUri,
    transport: T,
) -> Result<AzureBlobStore<T>, StoreError> {
    let mut cfg = AzureConfig::new(&parsed.account, &parsed.container, &parsed.prefix);
    if let Some(ep) = parsed.endpoint {
        cfg = cfg.with_endpoint(ep);
    }
    Ok(AzureBlobStore::with_transport(
        cfg,
        sas_auth(parsed.sas.as_deref())?,
        transport,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::auth::AuthError;
    use crate::auth::PresignedUrl;
    use crate::auth::PresignedUrlAuth;
    use crate::store::SyncObjectStore as _;
    use crate::test_http;
    use url::Url;

    #[test]
    fn azure_store_with_sas_runs_full_sqlite_roundtrip() {
        let server = test_http::fake_azure(|req| {
            let q = req.query();
            q.get("sig").map(String::as_str) == Some("s3cr3t+/=")
                && q.get("sp").map(String::as_str) == Some("racwdl")
        });
        let auth =
            AzureSasAuth::new("sv=2023-11-03&sr=c&sp=racwdl&sig=s3cr3t%2B%2F%3D").expect("sas");
        let store = AzureBlobStore::new(
            AzureConfig::new("acct", "test-container", "tenant-a").with_endpoint(&server.url),
            Arc::new(auth),
        );
        test_http::exercise_sync_store(Arc::new(store));
    }

    #[test]
    fn azure_store_with_presigner_lists_across_markers_and_maps_errors() {
        let server = test_http::fake_azure(|req| {
            let q = req.query();
            q.get("sig") == Some(&format!("{}:{}", req.method, req.path()))
        });
        let presigner = |method: HttpMethod, url: &str, now: u64| {
            let parsed = Url::parse(url).map_err(|e| AuthError::Signing(e.to_string()))?;
            let sep = if parsed.query().is_some() { '&' } else { '?' };
            Ok(PresignedUrl::new(
                format!(
                    "{url}{sep}sig={}",
                    percent_encode_component(&format!("{}:{}", method.as_str(), parsed.path()))
                ),
                now + 600,
            ))
        };
        let auth = PresignedUrlAuth::new(Arc::new(presigner)).with_non_blocking_presigner();
        let store = AzureBlobStore::new(
            AzureConfig::new("acct", "test-container", "").with_endpoint(&server.url),
            Arc::new(auth),
        );
        for key in ["db/a & b", "db/b", "db/c", "db/d", "db/e", "other/x"] {
            let out = store
                .put_conditional(
                    key,
                    key.as_bytes().to_vec(),
                    PutCondition::IfNoneMatchStar,
                    1,
                )
                .expect("put");
            assert!(matches!(out, CasWriteOutcome::Committed(_)), "{out:?}");
        }
        let listed = store.list_prefix("db/").expect("list");
        let keys: Vec<_> = listed.iter().map(|m| m.key.as_str()).collect();
        assert_eq!(keys, ["db/a & b", "db/b", "db/c", "db/d", "db/e"]);
        assert_eq!(listed[0].size, 8);
        assert_eq!(
            listed[0].last_modified_ms,
            parse_http_date_ms("Tue, 15 Dec 2026 12:00:00 GMT").expect("date")
        );
        assert!(listed[0].etag.starts_with("0x8DD"));
        let head = store.head("db/b").expect("head").expect("exists");
        assert_eq!(head.size, 4);
        assert_eq!(head.etag, listed[1].etag);

        let denied = AzureBlobStore::new(
            AzureConfig::new("acct", "test-container", "").with_endpoint(&server.url),
            Arc::new(AzureSasAuth::new("sig=wrong").expect("sas")),
        );
        let err = denied.get_with_meta("db/b").expect_err("403");
        assert!(
            matches!(err, StoreError::Permanent(ref m) if m.contains("403")),
            "{err:?}"
        );
    }

    #[test]
    fn list_blobs_parser_reads_properties_and_marker() {
        let xml = "<EnumerationResults ContainerName=\"c\"><Blobs>\
             <Blob><Name>p/a&amp;b</Name><Properties>\
             <Last-Modified>Thu, 01 Jan 1970 00:01:00 GMT</Last-Modified>\
             <Etag>0x1</Etag><Content-Length>3</Content-Length></Properties></Blob>\
             </Blobs><NextMarker>2!76!MDAwMDA</NextMarker></EnumerationResults>";
        let (items, next) = parse_list_blobs_xml(xml);
        assert_eq!(items.len(), 1);
        assert_eq!(items[0].key, "p/a&b");
        assert_eq!(items[0].etag, "0x1");
        assert_eq!(items[0].size, 3);
        assert_eq!(items[0].last_modified_ms, 60_000);
        assert_eq!(next.as_deref(), Some("2!76!MDAwMDA"));
        let (_, none) = parse_list_blobs_xml(
            "<EnumerationResults><Blobs /><NextMarker /></EnumerationResults>",
        );
        assert_eq!(none, None);
    }

    #[test]
    fn azure_uris_parse() {
        assert_eq!(
            parse_azure_uri("az://acct/data/tenants/a")
                .expect("az")
                .expect("ok"),
            AzureUri {
                endpoint: None,
                account: "acct".to_string(),
                container: "data".to_string(),
                prefix: "tenants/a".to_string(),
                sas: None,
            }
        );
        let https = parse_azure_uri("https://acct.blob.core.windows.net/data/db?sv=1&sig=abc")
            .expect("https")
            .expect("ok");
        assert_eq!(
            https.endpoint.as_deref(),
            Some("https://acct.blob.core.windows.net")
        );
        assert_eq!(https.container, "data");
        assert_eq!(https.prefix, "db");
        assert_eq!(https.sas.as_deref(), Some("sv=1&sig=abc"));
        let store = open_azure_uri(https, UreqTransport::new()).expect("open");
        assert_eq!(
            store.blob_url("k"),
            "https://acct.blob.core.windows.net/data/db/k"
        );

        assert!(parse_azure_uri("https://example.com/snapshot.db").is_none());
        assert!(parse_azure_uri("gs://bucket").is_none());
        assert!(parse_azure_uri("az://acct").expect("az").is_err());
    }
}
