//! Native async HTTP for the object stores, on `reqwest` and Tokio.
//!
//! [`ReqwestTransport`] is an [`HttpTransport`], so [`GcsStore`], [`S3Store`],
//! [`AzureBlobStore`], and [`SnapshotStore`] build and parse the same requests
//! over it as over the blocking transport, and each is an
//! [`AsyncObjectStore`]. Its futures need a Tokio runtime.
//!
//! Signing a request can fetch a token or credentials over blocking HTTP, for
//! example from a metadata server or STS. When the request's
//! [`AuthProvider::may_block`] says it might, the transport signs on Tokio's
//! blocking pool with [`tokio::runtime::Handle::spawn_blocking`], never on a
//! runtime worker thread. Static keys, SAS tokens, and cached tokens that are
//! still fresh sign in place.

use crate::auth::AuthProvider;
use crate::auth::HttpMethod;
use crate::auth::SignableRequest;
use crate::azure_store::sas_auth;
use crate::azure_store::AzureBlobStore;
use crate::azure_store::AzureConfig;
use crate::cloud_store::map_auth_err;
use crate::cloud_store::now_unix_secs;
use crate::cloud_store::open_remote_uri;
use crate::cloud_store::GcsStore;
use crate::cloud_store::HttpResponse;
use crate::cloud_store::HttpTransport;
use crate::cloud_store::RemoteStore;
use crate::cloud_store::S3Store;
use crate::cloud_store::DEFAULT_HTTP_TIMEOUT_SECS;
use crate::snapshot_store::SnapshotStore;
use crate::store::AsyncObjectStore;
use crate::store::BoxFuture;
use crate::store::StoreError;
use std::sync::Arc;
use std::time::Duration;
use tokio::runtime::Handle;

/// [`HttpTransport`] built on `reqwest`, for use inside a Tokio runtime.
#[derive(Clone)]
pub struct ReqwestTransport {
    client: reqwest::Client,
}

impl ReqwestTransport {
    pub fn new() -> Self {
        let client = reqwest::Client::builder()
            .timeout(Duration::from_secs(DEFAULT_HTTP_TIMEOUT_SECS))
            .build()
            .expect("a rustls client with built-in root certificates always builds");
        Self::with_client(client)
    }

    pub fn with_client(client: reqwest::Client) -> Self {
        Self { client }
    }
}

impl Default for ReqwestTransport {
    fn default() -> Self {
        Self::new()
    }
}

impl HttpTransport for ReqwestTransport {
    fn send<'a>(
        &'a self,
        auth: &'a Arc<dyn AuthProvider>,
        req: SignableRequest,
    ) -> BoxFuture<'a, Result<HttpResponse, StoreError>> {
        Box::pin(async move {
            let req = authorize(auth, req).await?;
            let label = format!("{} {}", req.method.as_str(), req.url);
            let method = reqwest::Method::from_bytes(req.method.as_str().as_bytes())
                .map_err(|e| StoreError::Permanent(format!("{label}: {e}")))?;
            let mut builder = self.client.request(method, &req.url);
            for (k, v) in &req.headers {
                // reqwest sets `Host` from the URL; a second Host header is invalid.
                if !k.eq_ignore_ascii_case("host") {
                    builder = builder.header(k, v);
                }
            }
            let is_head = req.method == HttpMethod::Head;
            if !req.body.is_empty() || matches!(req.method, HttpMethod::Put | HttpMethod::Post) {
                builder = builder.body(req.body);
            }
            let resp = builder
                .send()
                .await
                .map_err(|e| StoreError::Transient(format!("{label} transport error: {e}")))?;
            let status = resp.status().as_u16();
            let headers = resp
                .headers()
                .iter()
                .filter_map(|(k, v)| Some((k.as_str().to_string(), v.to_str().ok()?.to_string())))
                .collect();
            let body = if is_head {
                Vec::new()
            } else {
                resp.bytes()
                    .await
                    .map_err(|e| StoreError::Transient(format!("{label} body read error: {e}")))?
                    .to_vec()
            };
            Ok(HttpResponse {
                status,
                headers,
                body,
            })
        })
    }
}

/// Signs `req`, on Tokio's blocking pool when `auth` may block.
async fn authorize(
    auth: &Arc<dyn AuthProvider>,
    mut req: SignableRequest,
) -> Result<SignableRequest, StoreError> {
    let now = now_unix_secs();
    if !auth.may_block(now) {
        auth.authorize(&mut req, now).map_err(map_auth_err)?;
        return Ok(req);
    }
    let handle = Handle::try_current().map_err(|e| {
        StoreError::Permanent(format!("ReqwestTransport needs a Tokio runtime: {e}"))
    })?;
    let auth = Arc::clone(auth);
    handle
        .spawn_blocking(move || auth.authorize(&mut req, now).map(|()| req))
        .await
        .map_err(|e| StoreError::Transient(format!("credential task failed: {e}")))?
        .map_err(map_auth_err)
}

/// Async [`GcsStore`].
pub type AsyncGcsObjectStore = GcsStore<ReqwestTransport>;
/// Async [`S3Store`].
pub type AsyncS3ObjectStore = S3Store<ReqwestTransport>;
/// Async [`AzureBlobStore`].
pub type AsyncAzureBlobStore = AzureBlobStore<ReqwestTransport>;
/// Async [`SnapshotStore`].
pub type AsyncSnapshotStore = SnapshotStore<ReqwestTransport>;

/// Creates an Azure store authorized by the SAS in `AZURE_STORAGE_SAS_TOKEN`.
pub fn azure_from_env(
    account: &str,
    container: &str,
    prefix: &str,
) -> Result<AsyncAzureBlobStore, StoreError> {
    Ok(AzureBlobStore::with_transport(
        AzureConfig::new(account, container, prefix),
        sas_auth(None)?,
        ReqwestTransport::new(),
    ))
}

/// Opens an async store from the `gs://`, `s3://`, `az://`, and `http(s)://`
/// URIs that [`crate::cloud_store::open_store_from_uri`] accepts, with the
/// same credentials. Local paths and `memory://` return an error.
pub fn open_async_store_from_uri(
    uri: &str,
) -> Result<Arc<dyn AsyncObjectStore + Send + Sync>, StoreError> {
    let Some(remote) = open_remote_uri(uri, ReqwestTransport::new()) else {
        return Err(StoreError::Permanent(format!(
            "{uri} is not an object store URL; open local stores with open_store_from_uri"
        )));
    };
    Ok(match remote? {
        RemoteStore::Gcs(s) => Arc::new(s),
        RemoteStore::S3(s) => Arc::new(s),
        RemoteStore::Azure(s) => Arc::new(s),
        RemoteStore::Snapshot(s) => Arc::new(s),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::auth::AuthError;
    use crate::auth::AzureSasAuth;
    use crate::auth::BearerTokenAuth;
    use crate::auth::S3Credentials;
    use crate::auth::S3SigV4Auth;
    use crate::auth::StaticS3CredentialProvider;
    use crate::auth::StaticTokenProvider;
    use crate::cloud_store::GcsConfig;
    use crate::cloud_store::S3Config;
    use crate::store::poll_immediate;
    use crate::test_http;
    use std::sync::Mutex;
    use std::thread::ThreadId;

    fn runtime() -> tokio::runtime::Runtime {
        tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .expect("current-thread runtime")
    }

    /// Bearer auth that records the thread it signs on and reports whether it
    /// may block.
    struct RecordingAuth {
        may_block: bool,
        token: &'static str,
        threads: Mutex<Vec<ThreadId>>,
    }

    impl AuthProvider for RecordingAuth {
        fn name(&self) -> &'static str {
            "recording"
        }

        fn authorize(&self, req: &mut SignableRequest, _now_secs: u64) -> Result<(), AuthError> {
            self.threads
                .lock()
                .expect("threads")
                .push(std::thread::current().id());
            req.set_header("Authorization", format!("Bearer {}", self.token));
            Ok(())
        }

        fn may_block(&self, _now_secs: u64) -> bool {
            self.may_block
        }
    }

    #[test]
    fn gcs_store_runs_full_sqlite_roundtrip_with_blocking_auth_off_the_runtime_thread() {
        let server = test_http::fake_gcs("async-tok");
        let auth = Arc::new(RecordingAuth {
            may_block: true,
            token: "async-tok",
            threads: Mutex::new(Vec::new()),
        });
        let store = GcsStore::with_transport(
            GcsConfig::new("test-bucket", "tenant-a").with_endpoint(&server.url),
            auth.clone(),
            ReqwestTransport::new(),
        );
        let rt = runtime();
        let runtime_thread = std::thread::current().id();
        rt.block_on(test_http::exercise_async_store(&store));
        let threads = auth.threads.lock().expect("threads");
        assert!(!threads.is_empty());
        assert!(
            threads.iter().all(|t| *t != runtime_thread),
            "a provider that may block must not sign on the runtime thread"
        );
    }

    #[test]
    fn non_blocking_auth_signs_in_place() {
        let server = test_http::fake_gcs("fresh-tok");
        let auth = Arc::new(RecordingAuth {
            may_block: false,
            token: "fresh-tok",
            threads: Mutex::new(Vec::new()),
        });
        let store = GcsStore::with_transport(
            GcsConfig::new("test-bucket", "").with_endpoint(&server.url),
            auth.clone(),
            ReqwestTransport::new(),
        );
        let runtime_thread = std::thread::current().id();
        runtime().block_on(async {
            assert!(store.head("missing").await.expect("head").is_none());
        });
        assert_eq!(*auth.threads.lock().expect("threads"), [runtime_thread]);
    }

    #[test]
    fn s3_store_runs_full_sqlite_roundtrip() {
        let access_key = concat!("AKIA", "ASYNCTEST0000000");
        let server = test_http::fake_s3(access_key);
        let store: AsyncS3ObjectStore = S3Store::with_transport(
            S3Config::from_env("my-bucket", "db-prefix").with_endpoint(&server.url, true),
            Arc::new(S3SigV4Auth::new(
                "us-east-1",
                "s3",
                Arc::new(StaticS3CredentialProvider::new(S3Credentials {
                    access_key_id: access_key.to_string(),
                    secret_access_key: "SECRET_TEST".to_string(),
                    session_token: None,
                    expires_at_secs: None,
                })),
            )),
            ReqwestTransport::new(),
        );
        runtime().block_on(test_http::exercise_async_store(&store));
    }

    #[test]
    fn azure_store_runs_full_sqlite_roundtrip() {
        let server = test_http::fake_azure(|req| {
            req.query().get("sig").map(String::as_str) == Some("async-sig")
        });
        let store: AsyncAzureBlobStore = AzureBlobStore::with_transport(
            AzureConfig::new("acct", "test-container", "t").with_endpoint(&server.url),
            Arc::new(AzureSasAuth::new("sp=racwdl&sig=async-sig").expect("sas")),
            ReqwestTransport::new(),
        );
        runtime().block_on(test_http::exercise_async_store(&store));
    }

    #[test]
    fn blocking_auth_outside_a_runtime_is_an_error() {
        let auth: Arc<dyn AuthProvider> = Arc::new(RecordingAuth {
            may_block: true,
            token: "t",
            threads: Mutex::new(Vec::new()),
        });
        let req = SignableRequest::new(HttpMethod::Get, "http://127.0.0.1:1/x");
        let err = poll_immediate(authorize(&auth, req)).expect_err("no runtime");
        assert!(
            matches!(err, StoreError::Permanent(ref m) if m.contains("Tokio runtime")),
            "{err:?}"
        );
        let fresh: Arc<dyn AuthProvider> = Arc::new(BearerTokenAuth::new(Arc::new(
            StaticTokenProvider::new("static"),
        )));
        let req = SignableRequest::new(HttpMethod::Get, "http://127.0.0.1:1/x");
        let signed = poll_immediate(authorize(&fresh, req)).expect("signs in place");
        assert_eq!(signed.header("authorization"), Some("Bearer static"));
    }

    #[test]
    fn uris_open_async_stores() {
        assert!(open_async_store_from_uri("gs://bucket/prefix").is_ok());
        assert!(open_async_store_from_uri("s3://bucket").is_ok());
        assert!(open_async_store_from_uri("az://acct/container?sig=x").is_ok());
        assert!(open_async_store_from_uri("https://example.com/snapshot.db").is_ok());
        assert!(open_async_store_from_uri("memory://").is_err());
        assert!(open_async_store_from_uri("/tmp/local").is_err());
    }
}
