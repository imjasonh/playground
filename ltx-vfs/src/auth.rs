//! Extensible, trait-based authentication for cloud object stores.
//!
//! Core traits ([`AuthProvider`], [`TokenProvider`], [`S3CredentialProvider`])
//! are always available with zero networking dependencies so custom providers
//! (such as presigned URL callbacks, browser bearer tokens, or cloud SDK
//! adapters) work on both native and `wasm32-unknown-unknown` targets.
//!
//! When the `cloud` feature is enabled, this module provides:
//! - [`GcsAdcAuth`]: Google Application Default Credentials (env bearer token,
//!   `GOOGLE_APPLICATION_CREDENTIALS` or gcloud `authorized_user` /
//!   `service_account` RS256 JWT / `external_account` Workload Identity
//!   Federation, and GCE/Cloud Run metadata server).
//! - [`S3SigV4Auth`]: AWS Signature Version 4 signing over any
//!   [`S3CredentialProvider`], by default the AWS SDK chain from
//!   [`default_s3_credential_provider`].

#[cfg(feature = "cloud")]
use base64::engine::general_purpose::STANDARD as BASE64_STANDARD;
#[cfg(feature = "cloud")]
use base64::engine::general_purpose::URL_SAFE_NO_PAD as BASE64_URL_NO_PAD;
#[cfg(feature = "cloud")]
use ring::digest;
#[cfg(feature = "cloud")]
use ring::hmac;
#[cfg(feature = "cloud")]
use ring::rand::SystemRandom;
#[cfg(feature = "cloud")]
use ring::signature::RsaKeyPair;
#[cfg(feature = "cloud")]
use ring::signature::RSA_PKCS1_SHA256;
#[cfg(feature = "cloud")]
use serde::Deserialize;
use std::fmt;
#[cfg(feature = "cloud")]
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::Mutex;
#[cfg(feature = "cloud")]
use std::time::Duration;
#[cfg(feature = "cloud")]
use url::Url;

/// HTTP method used by [`SignableRequest`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HttpMethod {
    Get,
    Head,
    Put,
    Post,
    Delete,
}

impl HttpMethod {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Get => "GET",
            Self::Head => "HEAD",
            Self::Put => "PUT",
            Self::Post => "POST",
            Self::Delete => "DELETE",
        }
    }
}

/// Outgoing HTTP request mutated in place by an [`AuthProvider`].
///
/// Providers can attach headers (such as `Authorization` or `x-amz-date`),
/// append query parameters (such as SAS tokens), or rewrite the URL (such as
/// substituting an on-demand presigned URL).
#[derive(Debug, Clone)]
pub struct SignableRequest {
    pub method: HttpMethod,
    pub url: String,
    pub headers: Vec<(String, String)>,
    pub body: Vec<u8>,
}

impl SignableRequest {
    pub fn new(method: HttpMethod, url: impl Into<String>) -> Self {
        Self {
            method,
            url: url.into(),
            headers: Vec::new(),
            body: Vec::new(),
        }
    }

    pub fn with_body(mut self, body: Vec<u8>) -> Self {
        self.body = body;
        self
    }

    /// Sets a header, replacing any existing header with the same ASCII
    /// case-insensitive name.
    pub fn set_header(&mut self, name: impl Into<String>, value: impl Into<String>) {
        let name = name.into();
        let value = value.into();
        if let Some(existing) = self
            .headers
            .iter_mut()
            .find(|(k, _)| k.eq_ignore_ascii_case(&name))
        {
            existing.0 = name;
            existing.1 = value;
        } else {
            self.headers.push((name, value));
        }
    }

    /// Returns the first header value matching `name` (ASCII case-insensitive).
    pub fn header(&self, name: &str) -> Option<&str> {
        self.headers
            .iter()
            .find(|(k, _)| k.eq_ignore_ascii_case(name))
            .map(|(_, v)| v.as_str())
    }
}

/// Errors produced while loading credentials, exchanging tokens, or signing requests.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AuthError {
    MissingCredentials(String),
    InvalidCredentials(String),
    TokenExchange(String),
    Signing(String),
}

impl fmt::Display for AuthError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingCredentials(m) => write!(f, "missing credentials: {m}"),
            Self::InvalidCredentials(m) => write!(f, "invalid credentials: {m}"),
            Self::TokenExchange(m) => write!(f, "token exchange failed: {m}"),
            Self::Signing(m) => write!(f, "request signing failed: {m}"),
        }
    }
}

impl std::error::Error for AuthError {}

impl AuthError {
    /// Prefixes the message with `source`, keeping the variant.
    fn context(self, source: &str) -> Self {
        match self {
            Self::MissingCredentials(m) => Self::MissingCredentials(format!("{source}: {m}")),
            Self::InvalidCredentials(m) => Self::InvalidCredentials(format!("{source}: {m}")),
            Self::TokenExchange(m) => Self::TokenExchange(format!("{source}: {m}")),
            Self::Signing(m) => Self::Signing(format!("{source}: {m}")),
        }
    }
}

/// Trait implemented by any object-store authentication strategy.
///
/// Implement this trait to plug in custom auth mechanisms (for example,
/// presigned URL callbacks, OIDC tokens, or custom signers).
pub trait AuthProvider: Send + Sync {
    fn name(&self) -> &'static str;

    fn authorize(&self, req: &mut SignableRequest, now_secs: u64) -> Result<(), AuthError>;

    /// Reports whether [`AuthProvider::authorize`] at `now_secs` might block
    /// the thread, for example to fetch a token over HTTP or read a file.
    ///
    /// Async transports call `authorize` on a blocking thread when this
    /// returns `true`. The default is `true`, which is always safe.
    fn may_block(&self, _now_secs: u64) -> bool {
        true
    }
}

/// No-op [`AuthProvider`] for public buckets and unauthenticated local emulators.
#[derive(Debug, Default, Clone, Copy)]
pub struct NoAuth;

impl AuthProvider for NoAuth {
    fn name(&self) -> &'static str {
        "none"
    }

    fn may_block(&self, _now_secs: u64) -> bool {
        false
    }

    fn authorize(&self, _req: &mut SignableRequest, _now_secs: u64) -> Result<(), AuthError> {
        Ok(())
    }
}

/// OAuth2 or bearer access token with optional UTC expiry timestamp (Unix seconds).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AccessToken {
    pub token: String,
    pub expires_at_secs: Option<u64>,
}

impl Expiring for AccessToken {
    fn expires_at_secs(&self) -> Option<u64> {
        self.expires_at_secs
    }
}

/// Trait for sources that mint or supply bearer tokens (for example, GCS ADC,
/// OAuth2 refresh tokens, service-account JWTs, or metadata servers).
pub trait TokenProvider: Send + Sync {
    fn name(&self) -> &'static str;

    fn access_token(&self, now_secs: u64) -> Result<AccessToken, AuthError>;

    /// Reports whether [`TokenProvider::access_token`] at `now_secs` might
    /// block the thread. See [`AuthProvider::may_block`].
    fn may_block(&self, _now_secs: u64) -> bool {
        true
    }
}

/// [`TokenProvider`] returning a fixed bearer token.
#[derive(Debug, Clone)]
pub struct StaticTokenProvider {
    token: String,
}

impl StaticTokenProvider {
    pub fn new(token: impl Into<String>) -> Self {
        Self {
            token: token.into(),
        }
    }
}

impl TokenProvider for StaticTokenProvider {
    fn name(&self) -> &'static str {
        "static-token"
    }

    fn may_block(&self, _now_secs: u64) -> bool {
        false
    }

    fn access_token(&self, _now_secs: u64) -> Result<AccessToken, AuthError> {
        if self.token.trim().is_empty() {
            return Err(AuthError::MissingCredentials(
                "static bearer token is empty".to_string(),
            ));
        }
        Ok(AccessToken {
            token: self.token.clone(),
            expires_at_secs: None,
        })
    }
}

trait Expiring: Clone {
    fn expires_at_secs(&self) -> Option<u64>;

    fn is_fresh(&self, now_secs: u64, margin_secs: u64) -> bool {
        self.expires_at_secs()
            .is_none_or(|exp| now_secs.saturating_add(margin_secs) < exp)
    }
}

/// One cached token or set of credentials, refreshed `margin_secs` before it
/// expires.
struct Cache<V> {
    margin_secs: u64,
    value: Mutex<Option<V>>,
}

impl<V: Expiring> Cache<V> {
    fn new(margin_secs: u64) -> Self {
        Self {
            margin_secs,
            value: Mutex::new(None),
        }
    }

    /// Returns the cached value, or calls `fetch` when it is due for refresh.
    /// The lock is held across `fetch`, so concurrent callers share one
    /// refresh. When the refresh fails, a value that hasn't expired yet is
    /// still returned.
    fn get(
        &self,
        now_secs: u64,
        fetch: impl FnOnce() -> Result<V, AuthError>,
    ) -> Result<V, AuthError> {
        let mut guard = self.value.lock().expect("credential cache mutex");
        if let Some(v) = guard
            .as_ref()
            .filter(|v| v.is_fresh(now_secs, self.margin_secs))
        {
            return Ok(v.clone());
        }
        match fetch() {
            Ok(v) => Ok(guard.insert(v).clone()),
            Err(e) => guard
                .as_ref()
                .filter(|v| v.is_fresh(now_secs, 0))
                .cloned()
                .ok_or(e),
        }
    }

    /// Reports whether [`Cache::get`] would return without fetching. It
    /// doesn't wait for a refresh in progress, because async transports call
    /// it on a runtime thread.
    fn has_fresh(&self, now_secs: u64) -> bool {
        self.value.try_lock().is_ok_and(|v| {
            v.as_ref()
                .is_some_and(|v| v.is_fresh(now_secs, self.margin_secs))
        })
    }
}

/// Returns the first value that `get` produces from `providers`. A provider
/// that has credentials configured but fails to use them stops the chain, as
/// in the Google and AWS SDKs, so a broken credentials file doesn't fall
/// through to a metadata server.
fn first_configured<P: ?Sized, V>(
    providers: &[Arc<P>],
    name: impl Fn(&P) -> &'static str,
    get: impl Fn(&P) -> Result<V, AuthError>,
) -> Result<V, AuthError> {
    let mut missing = Vec::new();
    for provider in providers {
        match get(provider) {
            Ok(v) => return Ok(v),
            Err(AuthError::MissingCredentials(m)) => {
                missing.push(format!("{}: {m}", name(provider)));
            }
            Err(e) => return Err(e.context(name(provider))),
        }
    }
    Err(AuthError::MissingCredentials(missing.join("; ")))
}

/// Caching wrapper around any [`TokenProvider`] with a configurable refresh margin.
pub struct CachedTokenProvider {
    inner: Arc<dyn TokenProvider>,
    cache: Cache<AccessToken>,
}

impl CachedTokenProvider {
    pub fn new(inner: Arc<dyn TokenProvider>, refresh_margin_secs: u64) -> Self {
        Self {
            inner,
            cache: Cache::new(refresh_margin_secs),
        }
    }
}

impl TokenProvider for CachedTokenProvider {
    fn name(&self) -> &'static str {
        self.inner.name()
    }

    fn access_token(&self, now_secs: u64) -> Result<AccessToken, AuthError> {
        self.cache
            .get(now_secs, || self.inner.access_token(now_secs))
    }

    fn may_block(&self, now_secs: u64) -> bool {
        !self.cache.has_fresh(now_secs) && self.inner.may_block(now_secs)
    }
}

/// Tries a sequence of [`TokenProvider`] implementations until one has
/// credentials.
pub struct ChainTokenProvider {
    providers: Vec<Arc<dyn TokenProvider>>,
}

impl ChainTokenProvider {
    pub fn new(providers: Vec<Arc<dyn TokenProvider>>) -> Self {
        Self { providers }
    }
}

impl TokenProvider for ChainTokenProvider {
    fn name(&self) -> &'static str {
        "token-chain"
    }

    fn access_token(&self, now_secs: u64) -> Result<AccessToken, AuthError> {
        first_configured(&self.providers, |p| p.name(), |p| p.access_token(now_secs))
    }

    fn may_block(&self, now_secs: u64) -> bool {
        self.providers.iter().any(|p| p.may_block(now_secs))
    }
}

/// [`AuthProvider`] that attaches `Authorization: Bearer <token>` from any [`TokenProvider`].
pub struct BearerTokenAuth {
    provider: Arc<dyn TokenProvider>,
}

impl BearerTokenAuth {
    pub fn new(provider: Arc<dyn TokenProvider>) -> Self {
        Self { provider }
    }
}

impl AuthProvider for BearerTokenAuth {
    fn name(&self) -> &'static str {
        self.provider.name()
    }

    fn authorize(&self, req: &mut SignableRequest, now_secs: u64) -> Result<(), AuthError> {
        let tok = self.provider.access_token(now_secs)?;
        req.set_header("Authorization", format!("Bearer {}", tok.token));
        Ok(())
    }

    fn may_block(&self, now_secs: u64) -> bool {
        self.provider.may_block(now_secs)
    }
}

/// AWS / S3-compatible static or temporary credentials.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct S3Credentials {
    pub access_key_id: String,
    pub secret_access_key: String,
    pub session_token: Option<String>,
    /// Expiry of temporary credentials (Unix seconds). `None` never expires.
    pub expires_at_secs: Option<u64>,
}

impl Expiring for S3Credentials {
    fn expires_at_secs(&self) -> Option<u64> {
        self.expires_at_secs
    }
}

/// Trait for sources that provide S3 credentials (env vars, static, STS, IMDS).
pub trait S3CredentialProvider: Send + Sync {
    fn name(&self) -> &'static str;

    fn credentials(&self, now_secs: u64) -> Result<S3Credentials, AuthError>;

    /// Reports whether [`S3CredentialProvider::credentials`] at `now_secs`
    /// might block the thread. See [`AuthProvider::may_block`].
    fn may_block(&self, _now_secs: u64) -> bool {
        true
    }
}

/// Caching wrapper around any [`S3CredentialProvider`] that refreshes
/// temporary credentials `refresh_margin_secs` before they expire.
pub struct CachedS3CredentialProvider {
    inner: Arc<dyn S3CredentialProvider>,
    cache: Cache<S3Credentials>,
}

impl CachedS3CredentialProvider {
    pub fn new(inner: Arc<dyn S3CredentialProvider>, refresh_margin_secs: u64) -> Self {
        Self {
            inner,
            cache: Cache::new(refresh_margin_secs),
        }
    }
}

impl S3CredentialProvider for CachedS3CredentialProvider {
    fn name(&self) -> &'static str {
        self.inner.name()
    }

    fn credentials(&self, now_secs: u64) -> Result<S3Credentials, AuthError> {
        self.cache
            .get(now_secs, || self.inner.credentials(now_secs))
    }

    fn may_block(&self, now_secs: u64) -> bool {
        !self.cache.has_fresh(now_secs) && self.inner.may_block(now_secs)
    }
}

/// Tries a sequence of [`S3CredentialProvider`] implementations until one
/// has credentials.
pub struct ChainS3CredentialProvider {
    providers: Vec<Arc<dyn S3CredentialProvider>>,
}

impl ChainS3CredentialProvider {
    pub fn new(providers: Vec<Arc<dyn S3CredentialProvider>>) -> Self {
        Self { providers }
    }
}

impl S3CredentialProvider for ChainS3CredentialProvider {
    fn name(&self) -> &'static str {
        "s3-chain"
    }

    fn credentials(&self, now_secs: u64) -> Result<S3Credentials, AuthError> {
        first_configured(&self.providers, |p| p.name(), |p| p.credentials(now_secs))
    }

    fn may_block(&self, now_secs: u64) -> bool {
        self.providers.iter().any(|p| p.may_block(now_secs))
    }
}

/// [`S3CredentialProvider`] backed by fixed credentials.
#[derive(Debug, Clone)]
pub struct StaticS3CredentialProvider {
    creds: S3Credentials,
}

impl StaticS3CredentialProvider {
    pub fn new(creds: S3Credentials) -> Self {
        Self { creds }
    }
}

impl S3CredentialProvider for StaticS3CredentialProvider {
    fn name(&self) -> &'static str {
        "s3-static"
    }

    fn may_block(&self, _now_secs: u64) -> bool {
        false
    }

    fn credentials(&self, _now_secs: u64) -> Result<S3Credentials, AuthError> {
        if self.creds.access_key_id.is_empty() || self.creds.secret_access_key.is_empty() {
            return Err(AuthError::InvalidCredentials(
                "AWS access key ID and secret access key must be non-empty".to_string(),
            ));
        }
        Ok(self.creds.clone())
    }
}

/// [`S3CredentialProvider`] reading `AWS_ACCESS_KEY_ID`, `AWS_SECRET_ACCESS_KEY`,
/// and optional `AWS_SESSION_TOKEN` from environment variables.
#[derive(Debug, Default, Clone, Copy)]
pub struct EnvS3CredentialProvider;

impl S3CredentialProvider for EnvS3CredentialProvider {
    fn name(&self) -> &'static str {
        "s3-env"
    }

    fn may_block(&self, _now_secs: u64) -> bool {
        false
    }

    fn credentials(&self, _now_secs: u64) -> Result<S3Credentials, AuthError> {
        env_s3_credentials(&|name| std::env::var(name).ok())
    }
}

pub(crate) fn env_s3_credentials(
    env: &dyn Fn(&str) -> Option<String>,
) -> Result<S3Credentials, AuthError> {
    let access_key_id = env("AWS_ACCESS_KEY_ID")
        .filter(|v| !v.is_empty())
        .ok_or_else(|| AuthError::MissingCredentials("AWS_ACCESS_KEY_ID is not set".to_string()))?;
    let secret_access_key = env("AWS_SECRET_ACCESS_KEY")
        .filter(|v| !v.is_empty())
        .ok_or_else(|| {
            AuthError::MissingCredentials("AWS_SECRET_ACCESS_KEY is not set".to_string())
        })?;
    let session_token = env("AWS_SESSION_TOKEN").filter(|v| !v.is_empty());
    Ok(S3Credentials {
        access_key_id,
        secret_access_key,
        session_token,
        expires_at_secs: None,
    })
}

// ============================================================================
// Cloud auth implementations (GCS ADC + AWS S3 SigV4)
// ============================================================================

#[cfg(feature = "cloud")]
mod cloud_auth {
    use super::digest;
    use super::hmac;
    use super::http;
    use super::AccessToken;
    use super::AuthError;
    use super::AuthProvider;
    use super::BearerTokenAuth;
    use super::CachedTokenProvider;
    use super::ChainTokenProvider;
    use super::Deserialize;
    use super::Duration;
    use super::HttpMethod;
    use super::PathBuf;
    use super::RsaKeyPair;
    use super::S3CredentialProvider;
    use super::SignableRequest;
    use super::SystemRandom;
    use super::TokenProvider;
    use super::Url;
    use super::BASE64_STANDARD;
    use super::BASE64_URL_NO_PAD;
    use super::RSA_PKCS1_SHA256;
    use crate::cloud_store::SendError;
    use base64::Engine as _;
    use std::sync::Arc;

    const GCS_STORAGE_SCOPE: &str = "https://www.googleapis.com/auth/devstorage.read_write";
    const DEFAULT_GOOGLE_TOKEN_URI: &str = "https://oauth2.googleapis.com/token";
    const DEFAULT_TOKEN_REFRESH_MARGIN_SECS: u64 = 60;

    #[derive(Debug, Deserialize)]
    #[serde(tag = "type")]
    enum AdcJson {
        #[serde(rename = "authorized_user")]
        AuthorizedUser {
            client_id: String,
            client_secret: String,
            refresh_token: String,
            #[serde(default)]
            token_uri: Option<String>,
        },
        #[serde(rename = "service_account")]
        ServiceAccount {
            client_email: String,
            private_key: String,
            #[serde(default)]
            token_uri: Option<String>,
        },
        #[serde(rename = "external_account")]
        ExternalAccount(Box<super::gcp_external::ExternalAccount>),
    }

    /// Reads a pre-minted OAuth2 access token from `GOOGLE_OAUTH_ACCESS_TOKEN`.
    struct EnvGcsTokenProvider;

    impl TokenProvider for EnvGcsTokenProvider {
        fn name(&self) -> &'static str {
            "gcs-env-token"
        }

        fn access_token(&self, _now_secs: u64) -> Result<AccessToken, AuthError> {
            let token = std::env::var("GOOGLE_OAUTH_ACCESS_TOKEN")
                .ok()
                .filter(|s| !s.trim().is_empty())
                .ok_or_else(|| {
                    AuthError::MissingCredentials(
                        "GOOGLE_OAUTH_ACCESS_TOKEN is not set".to_string(),
                    )
                })?;
            Ok(AccessToken {
                token,
                expires_at_secs: None,
            })
        }
    }

    /// Exchanges Google ADC JSON (`authorized_user`, `service_account`, or
    /// Workload Identity Federation `external_account` with a file or URL
    /// credential source) for a short-lived OAuth2 access token.
    pub struct AdcJsonTokenProvider {
        source: AdcSource,
    }

    enum AdcSource {
        EnvOrDefaultFile,
        InlineJson(String),
    }

    impl AdcJsonTokenProvider {
        pub fn from_env_or_default_file() -> Self {
            Self {
                source: AdcSource::EnvOrDefaultFile,
            }
        }

        pub fn from_json(json: impl Into<String>) -> Self {
            Self {
                source: AdcSource::InlineJson(json.into()),
            }
        }

        fn load_json(&self) -> Result<String, AuthError> {
            match &self.source {
                AdcSource::InlineJson(s) => Ok(s.clone()),
                AdcSource::EnvOrDefaultFile => {
                    let path = resolve_adc_path().ok_or_else(|| {
                        AuthError::MissingCredentials(
                            "GOOGLE_APPLICATION_CREDENTIALS is not set and default ADC file not found"
                                .to_string(),
                        )
                    })?;
                    std::fs::read_to_string(&path).map_err(|e| {
                        AuthError::InvalidCredentials(format!(
                            "failed to read ADC file {}: {e}",
                            path.display()
                        ))
                    })
                }
            }
        }
    }

    fn resolve_adc_path() -> Option<PathBuf> {
        if let Ok(path) = std::env::var("GOOGLE_APPLICATION_CREDENTIALS") {
            if !path.trim().is_empty() {
                return Some(PathBuf::from(path));
            }
        }
        let home = std::env::var("HOME").ok()?;
        let default_path = PathBuf::from(home)
            .join(".config")
            .join("gcloud")
            .join("application_default_credentials.json");
        default_path.exists().then_some(default_path)
    }

    impl TokenProvider for AdcJsonTokenProvider {
        fn name(&self) -> &'static str {
            "gcs-adc-json"
        }

        fn access_token(&self, now_secs: u64) -> Result<AccessToken, AuthError> {
            let raw = self.load_json()?;
            let parsed: AdcJson = serde_json::from_str(&raw)
                .map_err(|e| AuthError::InvalidCredentials(format!("invalid ADC JSON: {e}")))?;
            match parsed {
                AdcJson::AuthorizedUser {
                    client_id,
                    client_secret,
                    refresh_token,
                    token_uri,
                } => {
                    let uri = token_uri.as_deref().unwrap_or(DEFAULT_GOOGLE_TOKEN_URI);
                    exchange_form_token(
                        uri,
                        &[
                            ("grant_type", "refresh_token"),
                            ("client_id", client_id.as_str()),
                            ("client_secret", client_secret.as_str()),
                            ("refresh_token", refresh_token.as_str()),
                        ],
                        now_secs,
                    )
                }
                AdcJson::ServiceAccount {
                    client_email,
                    private_key,
                    token_uri,
                } => {
                    let uri = token_uri.as_deref().unwrap_or(DEFAULT_GOOGLE_TOKEN_URI);
                    let assertion = build_service_account_jwt(
                        &client_email,
                        &private_key,
                        uri,
                        GCS_STORAGE_SCOPE,
                        now_secs,
                    )?;
                    exchange_form_token(
                        uri,
                        &[
                            ("grant_type", "urn:ietf:params:oauth:grant-type:jwt-bearer"),
                            ("assertion", assertion.as_str()),
                        ],
                        now_secs,
                    )
                }
                AdcJson::ExternalAccount(account) => {
                    account.access_token(GCS_STORAGE_SCOPE, now_secs)
                }
            }
        }
    }

    /// Queries the GCE / Cloud Run metadata server for the default service account token.
    pub struct GceMetadataTokenProvider {
        host: Option<String>,
    }

    impl GceMetadataTokenProvider {
        pub fn new() -> Self {
            Self { host: None }
        }

        pub fn with_host(host: impl Into<String>) -> Self {
            Self {
                host: Some(host.into()),
            }
        }
    }

    impl Default for GceMetadataTokenProvider {
        fn default() -> Self {
            Self::new()
        }
    }

    impl TokenProvider for GceMetadataTokenProvider {
        fn name(&self) -> &'static str {
            "gce-metadata"
        }

        fn access_token(&self, now_secs: u64) -> Result<AccessToken, AuthError> {
            let host = self
                .host
                .clone()
                .or_else(|| std::env::var("GCE_METADATA_HOST").ok())
                .filter(|s| !s.trim().is_empty())
                .unwrap_or_else(|| "metadata.google.internal".to_string());
            let base = if host.starts_with("http://") || host.starts_with("https://") {
                host
            } else {
                format!("http://{host}")
            };
            let url = format!(
                "{}/computeMetadata/v1/instance/service-accounts/default/token",
                base.trim_end_matches('/')
            );
            let headers = [("Metadata-Flavor".to_string(), "Google".to_string())];
            let resp = http::call(HttpMethod::Get, &url, &headers, &[], Duration::from_secs(2))
                .map_err(|e| match e {
                    SendError::Unreachable(m) => {
                        AuthError::MissingCredentials(format!("metadata server unreachable: {m}"))
                    }
                    SendError::Other(m) => AuthError::TokenExchange(m),
                })?;
            http::oauth_token("metadata server", &resp, now_secs)
        }
    }

    fn exchange_form_token(
        token_uri: &str,
        form: &[(&str, &str)],
        now_secs: u64,
    ) -> Result<AccessToken, AuthError> {
        let body = url::form_urlencoded::Serializer::new(String::new())
            .extend_pairs(form)
            .finish();
        let headers = [(
            "Content-Type".to_string(),
            "application/x-www-form-urlencoded".to_string(),
        )];
        let resp = http::call(
            HttpMethod::Post,
            token_uri,
            &headers,
            body.as_bytes(),
            Duration::from_secs(10),
        )
        .map_err(|e| AuthError::TokenExchange(e.into_message()))?;
        http::oauth_token("token endpoint", &resp, now_secs)
    }

    fn decode_pem_private_key(pem: &str) -> Result<Vec<u8>, AuthError> {
        let mut b64 = String::new();
        let mut in_body = false;
        for line in pem.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with("-----BEGIN ") {
                in_body = true;
                continue;
            }
            if trimmed.starts_with("-----END ") {
                break;
            }
            if in_body {
                b64.push_str(trimmed);
            }
        }
        if b64.is_empty() {
            return Err(AuthError::InvalidCredentials(
                "PEM private key missing body".to_string(),
            ));
        }
        BASE64_STANDARD
            .decode(b64.as_bytes())
            .map_err(|e| AuthError::InvalidCredentials(format!("PEM base64 decode: {e}")))
    }

    pub(crate) fn build_service_account_jwt(
        client_email: &str,
        private_key_pem: &str,
        token_uri: &str,
        scope: &str,
        now_secs: u64,
    ) -> Result<String, AuthError> {
        let der = decode_pem_private_key(private_key_pem)?;
        let key_pair = RsaKeyPair::from_pkcs8(&der)
            .or_else(|_| RsaKeyPair::from_der(&der))
            .map_err(|e| AuthError::InvalidCredentials(format!("RSA private key parse: {e}")))?;

        let header = serde_json::json!({
            "alg": "RS256",
            "typ": "JWT",
        });
        let claims = serde_json::json!({
            "iss": client_email,
            "scope": scope,
            "aud": token_uri,
            "iat": now_secs,
            "exp": now_secs.saturating_add(3600),
        });
        let encoded_header = BASE64_URL_NO_PAD.encode(header.to_string().as_bytes());
        let encoded_claims = BASE64_URL_NO_PAD.encode(claims.to_string().as_bytes());
        let signing_input = format!("{encoded_header}.{encoded_claims}");

        let rng = SystemRandom::new();
        let mut sig = vec![0u8; key_pair.public().modulus_len()];
        key_pair
            .sign(&RSA_PKCS1_SHA256, &rng, signing_input.as_bytes(), &mut sig)
            .map_err(|_| AuthError::Signing("RS256 JWT signing failed".to_string()))?;
        let encoded_sig = BASE64_URL_NO_PAD.encode(&sig);
        Ok(format!("{signing_input}.{encoded_sig}"))
    }

    /// Google Cloud Storage [`AuthProvider`] backed by Application Default Credentials.
    ///
    /// Default lookup order via [`GcsAdcAuth::from_env`]:
    /// 1. `GOOGLE_OAUTH_ACCESS_TOKEN` environment variable.
    /// 2. `GOOGLE_APPLICATION_CREDENTIALS` or
    ///    `$HOME/.config/gcloud/application_default_credentials.json`
    ///    (`authorized_user` refresh token, `service_account` RS256 JWT, or
    ///    `external_account` token exchange).
    /// 3. GCE / Cloud Run metadata server (`GCE_METADATA_HOST` or
    ///    `metadata.google.internal`).
    pub struct GcsAdcAuth {
        inner: BearerTokenAuth,
    }

    impl GcsAdcAuth {
        pub fn from_env() -> Self {
            let chain: Arc<dyn TokenProvider> = Arc::new(ChainTokenProvider::new(vec![
                Arc::new(EnvGcsTokenProvider),
                Arc::new(AdcJsonTokenProvider::from_env_or_default_file()),
                Arc::new(GceMetadataTokenProvider::new()),
            ]));
            Self::from_token_provider(chain)
        }

        pub fn from_adc_json(json: impl Into<String>) -> Self {
            let provider: Arc<dyn TokenProvider> = Arc::new(AdcJsonTokenProvider::from_json(json));
            Self::from_token_provider(provider)
        }

        pub fn from_token_provider(provider: Arc<dyn TokenProvider>) -> Self {
            let cached: Arc<dyn TokenProvider> = Arc::new(CachedTokenProvider::new(
                provider,
                DEFAULT_TOKEN_REFRESH_MARGIN_SECS,
            ));
            Self {
                inner: BearerTokenAuth::new(cached),
            }
        }
    }

    impl AuthProvider for GcsAdcAuth {
        fn name(&self) -> &'static str {
            "gcs-adc"
        }

        fn authorize(&self, req: &mut SignableRequest, now_secs: u64) -> Result<(), AuthError> {
            self.inner.authorize(req, now_secs)
        }

        fn may_block(&self, now_secs: u64) -> bool {
            self.inner.may_block(now_secs)
        }
    }

    /// AWS Signature Version 4 [`AuthProvider`] for S3, Cloudflare R2, and
    /// S3-compatible object stores.
    pub struct S3SigV4Auth {
        region: String,
        service: String,
        creds: Arc<dyn S3CredentialProvider>,
    }

    impl S3SigV4Auth {
        pub fn new(
            region: impl Into<String>,
            service: impl Into<String>,
            creds: Arc<dyn S3CredentialProvider>,
        ) -> Self {
            Self {
                region: region.into(),
                service: service.into(),
                creds,
            }
        }

        /// Signs for S3 in the region from `AWS_REGION`, `AWS_DEFAULT_REGION`,
        /// or the active profile, with credentials from
        /// [`super::default_s3_credential_provider`].
        pub fn from_env() -> Self {
            Self::new(
                super::aws::region_from_env(),
                "s3",
                super::default_s3_credential_provider(),
            )
        }
    }

    impl AuthProvider for S3SigV4Auth {
        fn name(&self) -> &'static str {
            "s3-sigv4"
        }

        fn may_block(&self, now_secs: u64) -> bool {
            self.creds.may_block(now_secs)
        }

        fn authorize(&self, req: &mut SignableRequest, now_secs: u64) -> Result<(), AuthError> {
            let creds = self.creds.credentials(now_secs)?;
            let parsed = Url::parse(&req.url)
                .map_err(|e| AuthError::Signing(format!("invalid request URL {}: {e}", req.url)))?;
            let host = match (parsed.host_str(), parsed.port()) {
                (Some(h), Some(p)) => format!("{h}:{p}"),
                (Some(h), None) => h.to_string(),
                (None, _) => {
                    return Err(AuthError::Signing(format!("URL {} has no host", req.url)))
                }
            };

            let (date_stamp, amz_date) = format_amz_datetime(now_secs);
            let payload_hash = sha256_hex(&req.body);

            req.set_header("host", &host);
            if self.service == "s3" {
                req.set_header("x-amz-content-sha256", &payload_hash);
            }
            req.set_header("x-amz-date", &amz_date);
            if let Some(tok) = &creds.session_token {
                req.set_header("x-amz-security-token", tok);
            }

            let mut canonical_headers_list: Vec<(String, String)> = req
                .headers
                .iter()
                .filter(|(k, _)| !k.eq_ignore_ascii_case("authorization"))
                .map(|(k, v)| (k.to_ascii_lowercase(), collapse_header_whitespace(v)))
                .collect();
            canonical_headers_list.sort_by(|a, b| a.0.cmp(&b.0));

            let mut canonical_headers = String::new();
            let mut signed_headers_vec = Vec::with_capacity(canonical_headers_list.len());
            for (k, v) in &canonical_headers_list {
                canonical_headers.push_str(k);
                canonical_headers.push(':');
                canonical_headers.push_str(v);
                canonical_headers.push('\n');
                signed_headers_vec.push(k.as_str());
            }
            let signed_headers = signed_headers_vec.join(";");

            let canonical_uri = canonicalize_uri_path(parsed.path());
            let canonical_query = canonicalize_query(&parsed);
            let canonical_request = format!(
                "{}\n{}\n{}\n{}\n{}\n{}",
                req.method.as_str(),
                canonical_uri,
                canonical_query,
                canonical_headers,
                signed_headers,
                payload_hash
            );
            let canonical_request_hash = sha256_hex(canonical_request.as_bytes());
            let scope = format!("{date_stamp}/{}/{}/aws4_request", self.region, self.service);
            let string_to_sign =
                format!("AWS4-HMAC-SHA256\n{amz_date}\n{scope}\n{canonical_request_hash}");

            let k_date = hmac_sha256(
                format!("AWS4{}", creds.secret_access_key).as_bytes(),
                date_stamp.as_bytes(),
            );
            let k_region = hmac_sha256(&k_date, self.region.as_bytes());
            let k_service = hmac_sha256(&k_region, self.service.as_bytes());
            let k_signing = hmac_sha256(&k_service, b"aws4_request");
            let signature = hex_lower(&hmac_sha256(&k_signing, string_to_sign.as_bytes()));

            let auth_header = format!(
                "AWS4-HMAC-SHA256 Credential={}/{scope}, SignedHeaders={signed_headers}, Signature={signature}",
                creds.access_key_id
            );
            req.set_header("Authorization", auth_header);
            Ok(())
        }
    }

    fn sha256_hex(data: &[u8]) -> String {
        let d = digest::digest(&digest::SHA256, data);
        hex_lower(d.as_ref())
    }

    fn hmac_sha256(key: &[u8], msg: &[u8]) -> Vec<u8> {
        let k = hmac::Key::new(hmac::HMAC_SHA256, key);
        hmac::sign(&k, msg).as_ref().to_vec()
    }

    fn hex_lower(bytes: &[u8]) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut out = String::with_capacity(bytes.len() * 2);
        for &b in bytes {
            out.push(HEX[(b >> 4) as usize] as char);
            out.push(HEX[(b & 0x0f) as usize] as char);
        }
        out
    }

    fn collapse_header_whitespace(value: &str) -> String {
        let mut out = String::with_capacity(value.len());
        let mut prev_space = false;
        for ch in value.trim().chars() {
            if ch.is_ascii_whitespace() {
                if !prev_space {
                    out.push(' ');
                    prev_space = true;
                }
            } else {
                out.push(ch);
                prev_space = false;
            }
        }
        out
    }

    pub(crate) fn aws_uri_encode(input: &str, encode_slash: bool) -> String {
        const HEX: &[u8; 16] = b"0123456789ABCDEF";
        let mut out = String::with_capacity(input.len());
        for &b in input.as_bytes() {
            let unreserved = b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~');
            if unreserved || (!encode_slash && b == b'/') {
                out.push(b as char);
            } else {
                out.push('%');
                out.push(HEX[(b >> 4) as usize] as char);
                out.push(HEX[(b & 0x0f) as usize] as char);
            }
        }
        out
    }

    fn canonicalize_uri_path(path: &str) -> String {
        if path.is_empty() {
            return "/".to_string();
        }
        // Decode existing percent-escapes once so we don't double-encode valid URLs.
        let decoded = percent_decode(path);
        aws_uri_encode(&decoded, false)
    }

    fn canonicalize_query(url: &Url) -> String {
        let mut pairs: Vec<(String, String)> = url
            .query_pairs()
            .map(|(k, v)| (aws_uri_encode(&k, true), aws_uri_encode(&v, true)))
            .collect();
        pairs.sort();
        pairs
            .into_iter()
            .map(|(k, v)| format!("{k}={v}"))
            .collect::<Vec<_>>()
            .join("&")
    }

    fn percent_decode(input: &str) -> String {
        let bytes = input.as_bytes();
        let mut out = Vec::with_capacity(bytes.len());
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] == b'%' && i + 2 < bytes.len() {
                if let (Some(hi), Some(lo)) = (hex_val(bytes[i + 1]), hex_val(bytes[i + 2])) {
                    out.push((hi << 4) | lo);
                    i += 3;
                    continue;
                }
            }
            out.push(bytes[i]);
            i += 1;
        }
        String::from_utf8_lossy(&out).into_owned()
    }

    fn hex_val(b: u8) -> Option<u8> {
        match b {
            b'0'..=b'9' => Some(b - b'0'),
            b'a'..=b'f' => Some(b - b'a' + 10),
            b'A'..=b'F' => Some(b - b'A' + 10),
            _ => None,
        }
    }

    pub(crate) fn format_amz_datetime(unix_secs: u64) -> (String, String) {
        let days = (unix_secs / 86_400) as i64;
        let sod = unix_secs % 86_400;
        let hour = sod / 3_600;
        let minute = (sod % 3_600) / 60;
        let second = sod % 60;

        // Howard Hinnant's civil-from-days algorithm (days since 1970-01-01).
        let z = days + 719_468;
        let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
        let doe = (z - era * 146_097) as u64;
        let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146_096) / 365;
        let y = (yoe as i64) + era * 400;
        let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
        let mp = (5 * doy + 2) / 153;
        let d = doy - (153 * mp + 2) / 5 + 1;
        let m = if mp < 10 { mp + 3 } else { mp - 9 };
        let year = if m <= 2 { y + 1 } else { y };

        let date_stamp = format!("{year:04}{m:02}{d:02}");
        let amz_date = format!("{date_stamp}T{hour:02}{minute:02}{second:02}Z");
        (date_stamp, amz_date)
    }
}

#[cfg(feature = "cloud")]
mod aws;
#[cfg(feature = "cloud")]
mod gcp_external;
#[cfg(feature = "cloud")]
mod http;
mod signed_url;

pub use signed_url::PresignedUrl;
pub use signed_url::PresignedUrlAuth;
pub use signed_url::Presigner;

#[cfg(feature = "cloud")]
pub use aws::default_s3_credential_provider;
#[cfg(feature = "cloud")]
pub(crate) use aws::region_from_env;
#[cfg(feature = "cloud")]
pub(crate) use aws::s3_endpoint_from_env;
#[cfg(feature = "cloud")]
pub use aws::EcsS3CredentialProvider;
#[cfg(feature = "cloud")]
pub use aws::ImdsS3CredentialProvider;
#[cfg(feature = "cloud")]
pub use aws::ProfileS3CredentialProvider;
#[cfg(feature = "cloud")]
pub use aws::WebIdentityS3CredentialProvider;
#[cfg(feature = "cloud")]
pub use cloud_auth::AdcJsonTokenProvider;
#[cfg(feature = "cloud")]
pub use cloud_auth::GceMetadataTokenProvider;
#[cfg(feature = "cloud")]
pub use cloud_auth::GcsAdcAuth;
#[cfg(feature = "cloud")]
pub use cloud_auth::S3SigV4Auth;

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicUsize;
    use std::sync::atomic::Ordering;

    struct CountingTokenProvider {
        calls: AtomicUsize,
        ttl: u64,
    }

    impl TokenProvider for CountingTokenProvider {
        fn name(&self) -> &'static str {
            "counting"
        }

        fn access_token(&self, now_secs: u64) -> Result<AccessToken, AuthError> {
            let n = self.calls.fetch_add(1, Ordering::SeqCst) + 1;
            Ok(AccessToken {
                token: format!("tok-{n}"),
                expires_at_secs: Some(now_secs + self.ttl),
            })
        }
    }

    #[test]
    fn cached_token_provider_reuses_fresh_token_and_refreshes_near_expiry() {
        let inner = Arc::new(CountingTokenProvider {
            calls: AtomicUsize::new(0),
            ttl: 300,
        });
        let cached = CachedTokenProvider::new(inner.clone(), 60);
        let auth = BearerTokenAuth::new(Arc::new(cached));

        let mut req1 = SignableRequest::new(HttpMethod::Get, "https://example.com/a");
        auth.authorize(&mut req1, 1_000).expect("auth1");
        assert_eq!(req1.header("Authorization"), Some("Bearer tok-1"));

        let mut req2 = SignableRequest::new(HttpMethod::Get, "https://example.com/b");
        auth.authorize(&mut req2, 1_200).expect("auth2");
        assert_eq!(req2.header("Authorization"), Some("Bearer tok-1"));

        let mut req3 = SignableRequest::new(HttpMethod::Get, "https://example.com/c");
        auth.authorize(&mut req3, 1_250).expect("auth3");
        assert_eq!(req3.header("Authorization"), Some("Bearer tok-2"));
        assert_eq!(inner.calls.load(Ordering::SeqCst), 2);
    }

    struct FailingTokenProvider(AuthError);

    impl TokenProvider for FailingTokenProvider {
        fn name(&self) -> &'static str {
            "failing"
        }

        fn access_token(&self, _now_secs: u64) -> Result<AccessToken, AuthError> {
            Err(self.0.clone())
        }
    }

    #[test]
    fn cached_token_survives_a_failed_refresh_until_it_expires() {
        struct OnceThenFail(AtomicUsize);
        impl TokenProvider for OnceThenFail {
            fn name(&self) -> &'static str {
                "once"
            }
            fn access_token(&self, now_secs: u64) -> Result<AccessToken, AuthError> {
                if self.0.fetch_add(1, Ordering::SeqCst) > 0 {
                    return Err(AuthError::TokenExchange("HTTP 503".to_string()));
                }
                Ok(AccessToken {
                    token: "tok".to_string(),
                    expires_at_secs: Some(now_secs + 300),
                })
            }
        }
        let cached = CachedTokenProvider::new(Arc::new(OnceThenFail(AtomicUsize::new(0))), 60);
        assert_eq!(cached.access_token(1_000).expect("first").token, "tok");
        assert_eq!(cached.access_token(1_250).expect("stale").token, "tok");
        assert_eq!(
            cached.access_token(1_300).expect_err("expired"),
            AuthError::TokenExchange("HTTP 503".to_string())
        );
    }

    #[test]
    fn may_block_does_not_wait_for_a_refresh_in_progress() {
        struct Gated(Mutex<std::sync::mpsc::Receiver<()>>);
        impl TokenProvider for Gated {
            fn name(&self) -> &'static str {
                "gated"
            }
            fn access_token(&self, _now_secs: u64) -> Result<AccessToken, AuthError> {
                self.0.lock().expect("gate").recv().expect("open gate");
                Ok(AccessToken {
                    token: "tok".to_string(),
                    expires_at_secs: None,
                })
            }
            fn may_block(&self, _now_secs: u64) -> bool {
                true
            }
        }
        let (open, gate) = std::sync::mpsc::channel();
        let cached = Arc::new(CachedTokenProvider::new(
            Arc::new(Gated(Mutex::new(gate))),
            60,
        ));
        let refresh = std::thread::spawn({
            let cached = Arc::clone(&cached);
            move || cached.access_token(0).expect("token")
        });
        while cached.cache.value.try_lock().is_ok() {
            std::thread::yield_now();
        }
        assert!(cached.may_block(0));
        open.send(()).expect("open");
        assert_eq!(refresh.join().expect("join").token, "tok");
        assert!(!cached.may_block(0));
    }

    #[test]
    fn chain_stops_at_a_configured_provider_that_fails_and_keeps_its_error() {
        let next = Arc::new(CountingTokenProvider {
            calls: AtomicUsize::new(0),
            ttl: 300,
        });
        let chain = |first: AuthError| {
            ChainTokenProvider::new(vec![
                Arc::new(FailingTokenProvider(first)),
                next.clone() as Arc<dyn TokenProvider>,
            ])
        };
        let err = chain(AuthError::TokenExchange("HTTP 503".to_string()))
            .access_token(0)
            .expect_err("transient");
        assert_eq!(
            err,
            AuthError::TokenExchange("failing: HTTP 503".to_string())
        );
        let err = chain(AuthError::InvalidCredentials("bad JSON".to_string()))
            .access_token(0)
            .expect_err("invalid");
        assert_eq!(
            err,
            AuthError::InvalidCredentials("failing: bad JSON".to_string())
        );
        assert_eq!(next.calls.load(Ordering::SeqCst), 0);

        let tok = chain(AuthError::MissingCredentials("unset".to_string()))
            .access_token(0)
            .expect("falls through");
        assert_eq!(tok.token, "tok-1");
    }

    #[cfg(feature = "cloud")]
    #[test]
    fn unreachable_metadata_server_means_no_credentials() {
        let port = crate::test_http::closed_port();
        let gce = GceMetadataTokenProvider::with_host(format!("127.0.0.1:{port}"));
        let err = gce.access_token(0).expect_err("nothing listens");
        assert!(matches!(err, AuthError::MissingCredentials(_)), "{err:?}");
    }

    #[cfg(feature = "cloud")]
    #[test]
    fn s3_sigv4_matches_official_aws_get_object_test_vector() {
        // Official AWS S3 SigV4 GET Object test vector:
        // 2013-05-24T00:00:00Z = Unix timestamp 1369353600.
        let doc_example_key_id = concat!("AKIA", "IOSFODNN7EXAMPLE");
        let creds = S3Credentials {
            access_key_id: doc_example_key_id.to_string(),
            secret_access_key: concat!("wJalrXUtnFEMI/", "K7MDENG/bPxRfiCYEXAMPLEKEY").to_string(),
            session_token: None,
            expires_at_secs: None,
        };
        let auth = S3SigV4Auth::new(
            "us-east-1",
            "s3",
            Arc::new(StaticS3CredentialProvider::new(creds)),
        );
        let mut req = SignableRequest::new(
            HttpMethod::Get,
            "https://examplebucket.s3.amazonaws.com/test.txt",
        );
        req.set_header("Range", "bytes=0-9");
        auth.authorize(&mut req, 1_369_353_600).expect("sigv4 sign");

        assert_eq!(req.header("x-amz-date"), Some("20130524T000000Z"));
        assert_eq!(
            req.header("x-amz-content-sha256"),
            Some("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
        );
        let expected_auth = format!(
            "AWS4-HMAC-SHA256 \
             Credential={doc_example_key_id}/20130524/us-east-1/s3/aws4_request, \
             SignedHeaders=host;range;x-amz-content-sha256;x-amz-date, \
             Signature=f0e8bdb87c964420e857bd35b5d6ed310bd44f0170aba48dd91039c6036bdb41"
        );
        assert_eq!(req.header("Authorization"), Some(expected_auth.as_str()));
    }

    /// Signs with the credentials of the AWS SigV4 test suite at
    /// 2015-08-30T12:36:00Z, for service `service` in `us-east-1`.
    #[cfg(feature = "cloud")]
    fn sigv4_test_suite_sign(req: &mut SignableRequest) {
        let creds = S3Credentials {
            access_key_id: "AKIDEXAMPLE".to_string(),
            secret_access_key: concat!("wJalrXUtnFEMI/", "K7MDENG+bPxRfiCYEXAMPLEKEY").to_string(),
            session_token: None,
            expires_at_secs: None,
        };
        let auth = S3SigV4Auth::new(
            "us-east-1",
            "service",
            Arc::new(StaticS3CredentialProvider::new(creds)),
        );
        auth.authorize(req, 1_440_938_160).expect("sigv4 sign");
        assert_eq!(req.header("x-amz-date"), Some("20150830T123600Z"));
        assert_eq!(req.header("x-amz-content-sha256"), None);
    }

    #[cfg(feature = "cloud")]
    #[test]
    fn sigv4_matches_aws_test_suite_get_vanilla() {
        let mut req = SignableRequest::new(HttpMethod::Get, "https://example.amazonaws.com/");
        sigv4_test_suite_sign(&mut req);
        assert_eq!(
            req.header("Authorization"),
            Some(
                "AWS4-HMAC-SHA256 \
                 Credential=AKIDEXAMPLE/20150830/us-east-1/service/aws4_request, \
                 SignedHeaders=host;x-amz-date, \
                 Signature=5fa00fa31553b73ebf1942676e86291e8372ff2a2260956d9b8aae1d763fbf31"
            )
        );
    }

    #[cfg(feature = "cloud")]
    #[test]
    fn sigv4_matches_aws_test_suite_post_x_www_form_urlencoded() {
        let mut req = SignableRequest::new(HttpMethod::Post, "https://example.amazonaws.com/")
            .with_body(b"Param1=value1".to_vec());
        req.set_header("Content-Type", "application/x-www-form-urlencoded");
        sigv4_test_suite_sign(&mut req);
        assert_eq!(
            req.header("Authorization"),
            Some(
                "AWS4-HMAC-SHA256 \
                 Credential=AKIDEXAMPLE/20150830/us-east-1/service/aws4_request, \
                 SignedHeaders=content-type;host;x-amz-date, \
                 Signature=ff11897932ad3f4e8b18135d722051e5ac45fc38421b1da7b9d196a0fe09473a"
            )
        );
    }

    #[cfg(feature = "cloud")]
    #[test]
    fn custom_auth_provider_can_rewrite_url_or_attach_headers() {
        struct SignedUrlAuth;
        impl AuthProvider for SignedUrlAuth {
            fn name(&self) -> &'static str {
                "custom-signed-url"
            }

            fn authorize(
                &self,
                req: &mut SignableRequest,
                _now_secs: u64,
            ) -> Result<(), AuthError> {
                req.url.push_str("?sig=abc123");
                Ok(())
            }
        }

        let auth: Arc<dyn AuthProvider> = Arc::new(SignedUrlAuth);
        let mut req = SignableRequest::new(HttpMethod::Get, "https://storage.example/obj");
        auth.authorize(&mut req, 0).expect("authorize");
        assert_eq!(req.url, "https://storage.example/obj?sig=abc123");
    }
}
