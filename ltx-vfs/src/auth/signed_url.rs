//! Auth providers that authorize a request by its URL: a caller-supplied
//! presigner and an Azure shared access signature.

use super::AuthError;
use super::AuthProvider;
use super::HttpMethod;
use super::SignableRequest;
use std::collections::HashMap;
use std::sync::Arc;
use std::sync::Mutex;

/// Default number of seconds before expiry at which a cached presigned URL
/// is replaced.
const DEFAULT_PRESIGN_REFRESH_MARGIN_SECS: u64 = 30;

/// Most presigned URLs [`PresignedUrlAuth`] keeps. Every distinct object key
/// and list query has its own URL, so the cache needs a bound.
const MAX_CACHED_PRESIGNED_URLS: usize = 4_096;

/// A short-lived signed URL for one method and object, as returned by a
/// [`Presigner`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PresignedUrl {
    /// The URL to send the request to, including its signature.
    pub url: String,
    /// When the signature expires, in Unix seconds.
    pub expires_at_secs: u64,
    /// Headers the signature requires, such as `x-amz-acl` or
    /// `x-ms-blob-type`. The request's own headers are kept.
    pub headers: Vec<(String, String)>,
}

impl PresignedUrl {
    pub fn new(url: impl Into<String>, expires_at_secs: u64) -> Self {
        Self {
            url: url.into(),
            expires_at_secs,
            headers: Vec::new(),
        }
    }

    pub fn with_header(mut self, name: impl Into<String>, value: impl Into<String>) -> Self {
        self.headers.push((name.into(), value.into()));
        self
    }
}

/// Mints a signed URL for `method` on the unsigned `url` the store built.
///
/// Implemented for any `Fn(HttpMethod, &str, u64) -> Result<PresignedUrl,
/// AuthError>` closure, so a caller can delegate signing to a service that
/// holds the credentials, such as a backend endpoint that returns presigned
/// S3 or SAS URLs.
pub trait Presigner: Send + Sync {
    fn presign(
        &self,
        method: HttpMethod,
        url: &str,
        now_secs: u64,
    ) -> Result<PresignedUrl, AuthError>;
}

impl<F> Presigner for F
where
    F: Fn(HttpMethod, &str, u64) -> Result<PresignedUrl, AuthError> + Send + Sync,
{
    fn presign(
        &self,
        method: HttpMethod,
        url: &str,
        now_secs: u64,
    ) -> Result<PresignedUrl, AuthError> {
        self(method, url, now_secs)
    }
}

/// [`AuthProvider`] that sends each request to a URL from a [`Presigner`].
///
/// Each signed URL is cached by method and unsigned URL until
/// `refresh_margin_secs` before it expires, so repeated reads of one object
/// call the presigner once. The cache holds signed URLs, never responses,
/// so mutable objects such as refs are still read fresh.
pub struct PresignedUrlAuth {
    presigner: Arc<dyn Presigner>,
    refresh_margin_secs: u64,
    presigner_may_block: bool,
    cache: Mutex<HashMap<(HttpMethod, String), PresignedUrl>>,
}

impl PresignedUrlAuth {
    pub fn new(presigner: Arc<dyn Presigner>) -> Self {
        Self {
            presigner,
            refresh_margin_secs: DEFAULT_PRESIGN_REFRESH_MARGIN_SECS,
            presigner_may_block: true,
            cache: Mutex::new(HashMap::new()),
        }
    }

    /// Replaces a cached URL this many seconds before it expires.
    pub fn with_refresh_margin(mut self, secs: u64) -> Self {
        self.refresh_margin_secs = secs;
        self
    }

    /// Declares that the presigner computes URLs locally without I/O, so
    /// async transports may call it on the runtime thread.
    pub fn with_non_blocking_presigner(mut self) -> Self {
        self.presigner_may_block = false;
        self
    }

    fn signed(
        &self,
        method: HttpMethod,
        url: &str,
        now_secs: u64,
    ) -> Result<PresignedUrl, AuthError> {
        let key = (method, url.to_string());
        let fresh = |p: &PresignedUrl| {
            now_secs.saturating_add(self.refresh_margin_secs) < p.expires_at_secs
        };
        if let Some(hit) = self
            .cache
            .lock()
            .expect("presigned URL cache mutex")
            .get(&key)
            .filter(|p| fresh(p))
        {
            return Ok(hit.clone());
        }
        let signed = self.presigner.presign(method, url, now_secs)?;
        if fresh(&signed) {
            let mut cache = self.cache.lock().expect("presigned URL cache mutex");
            if cache.len() >= MAX_CACHED_PRESIGNED_URLS {
                cache.retain(|_, p| fresh(p));
                if cache.len() >= MAX_CACHED_PRESIGNED_URLS {
                    cache.clear();
                }
            }
            cache.insert(key, signed.clone());
        }
        Ok(signed)
    }
}

impl AuthProvider for PresignedUrlAuth {
    fn name(&self) -> &'static str {
        "presigned-url"
    }

    fn authorize(&self, req: &mut SignableRequest, now_secs: u64) -> Result<(), AuthError> {
        let signed = self.signed(req.method, &req.url, now_secs)?;
        req.url = signed.url;
        for (k, v) in signed.headers {
            req.set_header(k, v);
        }
        Ok(())
    }

    fn may_block(&self, _now_secs: u64) -> bool {
        self.presigner_may_block
    }
}

/// [`AuthProvider`] that appends an Azure shared access signature (SAS)
/// query string to every request URL.
///
/// Use a container or directory SAS scoped to the database prefix with the
/// read, add, create, write, delete, and list permissions.
#[derive(Debug, Clone)]
pub struct AzureSasAuth {
    sas: String,
}

impl AzureSasAuth {
    /// Takes the SAS query string, with or without the leading `?`.
    pub fn new(sas: impl Into<String>) -> Result<Self, AuthError> {
        let sas = sas.into();
        let sas = sas.trim().trim_start_matches('?').to_string();
        if !sas.split('&').any(|kv| kv.starts_with("sig=")) {
            return Err(AuthError::InvalidCredentials(
                "SAS token has no sig parameter".to_string(),
            ));
        }
        Ok(Self { sas })
    }
}

impl AuthProvider for AzureSasAuth {
    fn name(&self) -> &'static str {
        "azure-sas"
    }

    fn authorize(&self, req: &mut SignableRequest, _now_secs: u64) -> Result<(), AuthError> {
        let sep = if req.url.contains('?') { '&' } else { '?' };
        req.url.push(sep);
        req.url.push_str(&self.sas);
        Ok(())
    }

    fn may_block(&self, _now_secs: u64) -> bool {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicUsize;
    use std::sync::atomic::Ordering;

    fn counting_presigner(calls: Arc<AtomicUsize>, ttl: u64) -> Arc<dyn Presigner> {
        Arc::new(move |method: HttpMethod, url: &str, now: u64| {
            let n = calls.fetch_add(1, Ordering::SeqCst) + 1;
            if url.contains("forbidden") {
                return Err(AuthError::Signing("no access".to_string()));
            }
            Ok(
                PresignedUrl::new(format!("{url}?sig={}-{n}", method.as_str()), now + ttl)
                    .with_header("x-ms-blob-type", "BlockBlob"),
            )
        })
    }

    fn authorize(
        auth: &PresignedUrlAuth,
        method: HttpMethod,
        url: &str,
        now: u64,
    ) -> SignableRequest {
        let mut req = SignableRequest::new(method, url);
        req.set_header("If-Match", "\"etag\"");
        auth.authorize(&mut req, now).expect("authorize");
        req
    }

    #[test]
    fn presigned_urls_are_cached_per_method_and_url_until_near_expiry() {
        let calls = Arc::new(AtomicUsize::new(0));
        let auth = PresignedUrlAuth::new(counting_presigner(Arc::clone(&calls), 300))
            .with_refresh_margin(60);

        let first = authorize(&auth, HttpMethod::Get, "https://s/a", 1_000);
        assert_eq!(first.url, "https://s/a?sig=GET-1");
        assert_eq!(first.header("x-ms-blob-type"), Some("BlockBlob"));
        assert_eq!(first.header("If-Match"), Some("\"etag\""));

        assert_eq!(
            authorize(&auth, HttpMethod::Get, "https://s/a", 1_200).url,
            "https://s/a?sig=GET-1"
        );
        assert_eq!(
            authorize(&auth, HttpMethod::Put, "https://s/a", 1_200).url,
            "https://s/a?sig=PUT-2"
        );
        assert_eq!(
            authorize(&auth, HttpMethod::Get, "https://s/b", 1_200).url,
            "https://s/b?sig=GET-3"
        );
        // 1_240 + 60 is the GET URL's expiry, so it is replaced.
        assert_eq!(
            authorize(&auth, HttpMethod::Get, "https://s/a", 1_240).url,
            "https://s/a?sig=GET-4"
        );
        assert_eq!(calls.load(Ordering::SeqCst), 4);
        assert!(auth.may_block(0));
        assert!(!auth.with_non_blocking_presigner().may_block(0));
    }

    #[test]
    fn presigner_errors_and_already_stale_urls_are_not_cached() {
        let calls = Arc::new(AtomicUsize::new(0));
        let auth = PresignedUrlAuth::new(counting_presigner(Arc::clone(&calls), 10));
        let mut req = SignableRequest::new(HttpMethod::Get, "https://s/forbidden");
        assert!(matches!(
            auth.authorize(&mut req, 0),
            Err(AuthError::Signing(_))
        ));
        assert_eq!(req.url, "https://s/forbidden");

        // A 10-second URL is inside the default 30-second margin: it is used
        // once and not cached.
        authorize(&auth, HttpMethod::Get, "https://s/a", 0);
        authorize(&auth, HttpMethod::Get, "https://s/a", 0);
        assert_eq!(calls.load(Ordering::SeqCst), 3);
        assert!(auth.cache.lock().expect("cache").is_empty());
    }

    #[test]
    fn presigned_url_cache_is_bounded() {
        let calls = Arc::new(AtomicUsize::new(0));
        let auth = PresignedUrlAuth::new(counting_presigner(calls, 3_600));
        for i in 0..MAX_CACHED_PRESIGNED_URLS + 10 {
            authorize(&auth, HttpMethod::Get, &format!("https://s/{i}"), 0);
        }
        assert!(auth.cache.lock().expect("cache").len() <= MAX_CACHED_PRESIGNED_URLS);
    }

    #[test]
    fn sas_is_appended_to_the_query() {
        let auth = AzureSasAuth::new("?sv=2024-11-04&sp=racwdl&sig=abc%2B").expect("sas");
        let mut get =
            SignableRequest::new(HttpMethod::Get, "https://acct.blob.core.windows.net/c/k");
        auth.authorize(&mut get, 0).expect("authorize");
        assert_eq!(
            get.url,
            "https://acct.blob.core.windows.net/c/k?sv=2024-11-04&sp=racwdl&sig=abc%2B"
        );

        let mut list = SignableRequest::new(
            HttpMethod::Get,
            "https://acct.blob.core.windows.net/c?restype=container&comp=list",
        );
        auth.authorize(&mut list, 0).expect("authorize");
        assert!(list
            .url
            .ends_with("comp=list&sv=2024-11-04&sp=racwdl&sig=abc%2B"));
        assert!(!auth.may_block(0));
        assert!(AzureSasAuth::new("sv=2024-11-04&sp=r").is_err());
    }
}
