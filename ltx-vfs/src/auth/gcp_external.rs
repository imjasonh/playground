//! Google Workload Identity Federation: ADC files of type
//! `external_account`.
//!
//! The provider reads a subject token from a file or URL, exchanges it at
//! the Security Token Service for a federated access token, and, when the
//! file names a service account to impersonate, trades that token for the
//! service account's access token.

use super::http;
use super::http::snippet;
use super::AccessToken;
use super::AuthError;
use crate::cloud_store::parse_rfc3339_ms;
use serde::Deserialize;
use std::collections::BTreeMap;
use std::time::Duration;

const DEFAULT_STS_TOKEN_URL: &str = "https://sts.googleapis.com/v1/token";
const TOKEN_EXCHANGE_GRANT: &str = "urn:ietf:params:oauth:grant-type:token-exchange";
const ACCESS_TOKEN_TYPE: &str = "urn:ietf:params:oauth:token-type:access_token";
const CLOUD_PLATFORM_SCOPE: &str = "https://www.googleapis.com/auth/cloud-platform";
const DEFAULT_IMPERSONATION_LIFETIME_SECS: u64 = 3_600;

/// The fields of an `external_account` ADC file that ltx-vfs uses.
#[derive(Debug, Deserialize)]
pub(super) struct ExternalAccount {
    audience: String,
    subject_token_type: String,
    #[serde(default)]
    token_url: Option<String>,
    #[serde(default)]
    service_account_impersonation_url: Option<String>,
    #[serde(default)]
    service_account_impersonation: Option<ImpersonationOptions>,
    #[serde(default)]
    workforce_pool_user_project: Option<String>,
    credential_source: CredentialSource,
}

#[derive(Debug, Deserialize)]
struct ImpersonationOptions {
    #[serde(default)]
    token_lifetime_seconds: Option<u64>,
}

#[derive(Debug, Deserialize)]
struct CredentialSource {
    #[serde(default)]
    file: Option<String>,
    #[serde(default)]
    url: Option<String>,
    #[serde(default)]
    headers: BTreeMap<String, String>,
    #[serde(default)]
    format: Option<SourceFormat>,
    #[serde(default)]
    environment_id: Option<String>,
    #[serde(default)]
    executable: Option<serde_json::Value>,
}

#[derive(Debug, Deserialize)]
struct SourceFormat {
    #[serde(rename = "type", default)]
    kind: Option<String>,
    #[serde(default)]
    subject_token_field_name: Option<String>,
}

#[derive(Deserialize)]
struct StsResponse {
    access_token: String,
    #[serde(default)]
    expires_in: Option<u64>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct ImpersonationResponse {
    access_token: String,
    expire_time: String,
}

impl ExternalAccount {
    /// Returns an access token with `scope` for the configured identity.
    pub(super) fn access_token(
        &self,
        scope: &str,
        now_secs: u64,
    ) -> Result<AccessToken, AuthError> {
        let subject = self.subject_token()?;
        let impersonate = self.service_account_impersonation_url.as_deref();
        // The impersonation endpoint needs cloud-platform on the federated
        // token; the service account token gets the storage scope.
        let sts_scope = if impersonate.is_some() {
            CLOUD_PLATFORM_SCOPE
        } else {
            scope
        };
        let federated = self.exchange(&subject, sts_scope, now_secs)?;
        match impersonate {
            Some(url) => self.impersonate(url, &federated.token, scope),
            None => Ok(federated),
        }
    }

    fn subject_token(&self) -> Result<String, AuthError> {
        let src = &self.credential_source;
        if src
            .environment_id
            .as_deref()
            .is_some_and(|e| e.starts_with("aws"))
        {
            return Err(AuthError::InvalidCredentials(
                "external_account credentials sourced from AWS are not supported".to_string(),
            ));
        }
        if src.executable.is_some() {
            return Err(AuthError::InvalidCredentials(
                "external_account executable credential sources are not supported".to_string(),
            ));
        }
        let raw = if let Some(path) = &src.file {
            std::fs::read_to_string(path).map_err(|e| {
                AuthError::InvalidCredentials(format!("read subject token file {path}: {e}"))
            })?
        } else if let Some(url) = &src.url {
            let headers: Vec<(String, String)> = src
                .headers
                .iter()
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect();
            let reply = http::call("GET", url, &headers, None, Duration::from_secs(10))
                .map_err(|e| AuthError::TokenExchange(e.into_message()))?;
            if reply.status != 200 {
                return Err(AuthError::TokenExchange(format!(
                    "subject token URL returned HTTP {}: {}",
                    reply.status,
                    snippet(&reply.body)
                )));
            }
            reply.body
        } else {
            return Err(AuthError::InvalidCredentials(
                "external_account credential_source has no file or url".to_string(),
            ));
        };
        let format = src.format.as_ref();
        let token = match format.and_then(|f| f.kind.as_deref()).unwrap_or("text") {
            "text" => raw.trim().to_string(),
            "json" => {
                let field = format
                    .and_then(|f| f.subject_token_field_name.as_deref())
                    .ok_or_else(|| {
                        AuthError::InvalidCredentials(
                            "credential_source format json needs subject_token_field_name"
                                .to_string(),
                        )
                    })?;
                let doc: serde_json::Value = serde_json::from_str(&raw).map_err(|e| {
                    AuthError::InvalidCredentials(format!("subject token JSON: {e}"))
                })?;
                doc.get(field)
                    .and_then(serde_json::Value::as_str)
                    .ok_or_else(|| {
                        AuthError::InvalidCredentials(format!(
                            "subject token JSON has no string field {field}"
                        ))
                    })?
                    .to_string()
            }
            other => {
                return Err(AuthError::InvalidCredentials(format!(
                    "unsupported credential_source format {other}"
                )))
            }
        };
        if token.is_empty() {
            return Err(AuthError::InvalidCredentials(
                "subject token is empty".to_string(),
            ));
        }
        Ok(token)
    }

    fn exchange(
        &self,
        subject: &str,
        scope: &str,
        now_secs: u64,
    ) -> Result<AccessToken, AuthError> {
        let url = self.token_url.as_deref().unwrap_or(DEFAULT_STS_TOKEN_URL);
        let mut form = url::form_urlencoded::Serializer::new(String::new());
        form.append_pair("grant_type", TOKEN_EXCHANGE_GRANT)
            .append_pair("audience", &self.audience)
            .append_pair("scope", scope)
            .append_pair("requested_token_type", ACCESS_TOKEN_TYPE)
            .append_pair("subject_token", subject)
            .append_pair("subject_token_type", &self.subject_token_type);
        if let (Some(project), None) = (
            &self.workforce_pool_user_project,
            &self.service_account_impersonation_url,
        ) {
            form.append_pair(
                "options",
                &serde_json::json!({ "userProject": project }).to_string(),
            );
        }
        let body = form.finish();
        let headers = [(
            "Content-Type".to_string(),
            "application/x-www-form-urlencoded".to_string(),
        )];
        let reply = http::call(
            "POST",
            url,
            &headers,
            Some(body.as_bytes()),
            Duration::from_secs(10),
        )
        .map_err(|e| AuthError::TokenExchange(e.into_message()))?;
        if reply.status != 200 {
            return Err(AuthError::TokenExchange(format!(
                "STS token exchange returned HTTP {}: {}",
                reply.status,
                snippet(&reply.body)
            )));
        }
        let parsed: StsResponse = serde_json::from_str(&reply.body)
            .map_err(|e| AuthError::TokenExchange(format!("STS response JSON: {e}")))?;
        Ok(AccessToken {
            token: parsed.access_token,
            expires_at_secs: parsed.expires_in.map(|ttl| now_secs.saturating_add(ttl)),
        })
    }

    fn impersonate(
        &self,
        url: &str,
        federated: &str,
        scope: &str,
    ) -> Result<AccessToken, AuthError> {
        let lifetime = self
            .service_account_impersonation
            .as_ref()
            .and_then(|o| o.token_lifetime_seconds)
            .unwrap_or(DEFAULT_IMPERSONATION_LIFETIME_SECS);
        let body = serde_json::json!({
            "scope": [scope],
            "lifetime": format!("{lifetime}s"),
        })
        .to_string();
        let headers = [
            ("Authorization".to_string(), format!("Bearer {federated}")),
            ("Content-Type".to_string(), "application/json".to_string()),
        ];
        let reply = http::call(
            "POST",
            url,
            &headers,
            Some(body.as_bytes()),
            Duration::from_secs(10),
        )
        .map_err(|e| AuthError::TokenExchange(e.into_message()))?;
        if reply.status != 200 {
            return Err(AuthError::TokenExchange(format!(
                "service account impersonation returned HTTP {}: {}",
                reply.status,
                snippet(&reply.body)
            )));
        }
        let parsed: ImpersonationResponse = serde_json::from_str(&reply.body)
            .map_err(|e| AuthError::TokenExchange(format!("impersonation response JSON: {e}")))?;
        let expires = parse_rfc3339_ms(&parsed.expire_time).ok_or_else(|| {
            AuthError::TokenExchange(format!("impersonation expireTime {}", parsed.expire_time))
        })?;
        Ok(AccessToken {
            token: parsed.access_token,
            expires_at_secs: Some((expires / 1_000).max(0) as u64),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_http;
    use crate::test_http::MockResponse;

    const STORAGE_SCOPE: &str = "https://www.googleapis.com/auth/devstorage.read_write";

    fn parse(json: serde_json::Value) -> ExternalAccount {
        serde_json::from_value(json).expect("external account JSON")
    }

    #[test]
    fn file_sourced_token_is_exchanged_at_sts() {
        let sts = test_http::spawn(|req| {
            assert_eq!(req.path(), "/v1/token");
            let form = req.form();
            assert_eq!(
                form.get("grant_type").map(String::as_str),
                Some(TOKEN_EXCHANGE_GRANT)
            );
            assert_eq!(
                form.get("audience").map(String::as_str),
                Some("//iam.googleapis.com/projects/1/locations/global/workloadIdentityPools/p/providers/k")
            );
            assert_eq!(form.get("scope").map(String::as_str), Some(STORAGE_SCOPE));
            assert_eq!(
                form.get("subject_token").map(String::as_str),
                Some("k8s-jwt")
            );
            assert_eq!(
                form.get("subject_token_type").map(String::as_str),
                Some("urn:ietf:params:oauth:token-type:jwt")
            );
            assert_eq!(
                form.get("options").map(String::as_str),
                Some(r#"{"userProject":"billing-proj"}"#)
            );
            MockResponse::json(serde_json::json!({
                "access_token": "federated-tok",
                "issued_token_type": ACCESS_TOKEN_TYPE,
                "token_type": "Bearer",
                "expires_in": 3599,
            }))
        });
        let dir = tempfile::tempdir().expect("tempdir");
        let token = dir.path().join("token");
        std::fs::write(&token, "k8s-jwt\n").expect("write token");
        let account = parse(serde_json::json!({
            "type": "external_account",
            "audience": "//iam.googleapis.com/projects/1/locations/global/workloadIdentityPools/p/providers/k",
            "subject_token_type": "urn:ietf:params:oauth:token-type:jwt",
            "token_url": format!("{}/v1/token", sts.url),
            "workforce_pool_user_project": "billing-proj",
            "credential_source": { "file": token.to_str().expect("utf8") },
        }));
        let tok = account
            .access_token(STORAGE_SCOPE, 1_000)
            .expect("exchange");
        assert_eq!(tok.token, "federated-tok");
        assert_eq!(tok.expires_at_secs, Some(4_599));
    }

    #[test]
    fn url_sourced_json_token_with_impersonation() {
        let server =
            test_http::spawn(|req| {
                match req.path() {
            "/subject" => {
                assert_eq!(req.header("metadata"), Some("True"));
                MockResponse::json(serde_json::json!({ "access_token": "azure-msi-jwt" }))
            }
            "/v1/token" => {
                let form = req.form();
                assert_eq!(form.get("subject_token").map(String::as_str), Some("azure-msi-jwt"));
                assert_eq!(form.get("scope").map(String::as_str), Some(CLOUD_PLATFORM_SCOPE));
                assert!(!form.contains_key("options"));
                MockResponse::json(serde_json::json!({
                    "access_token": "federated-tok",
                    "expires_in": 3600,
                }))
            }
            "/v1/projects/-/serviceAccounts/sa@p.iam.gserviceaccount.com:generateAccessToken" => {
                assert_eq!(req.method, "POST");
                assert_eq!(req.header("authorization"), Some("Bearer federated-tok"));
                let body: serde_json::Value =
                    serde_json::from_slice(&req.body).expect("impersonation body");
                assert_eq!(body["scope"][0], STORAGE_SCOPE);
                assert_eq!(body["lifetime"], "600s");
                MockResponse::json(serde_json::json!({
                    "accessToken": "sa-tok",
                    "expireTime": "2027-01-15T09:00:00Z",
                }))
            }
            _ => MockResponse::new(404, "not found"),
        }
            });
        let account = parse(serde_json::json!({
            "type": "external_account",
            "audience": "aud",
            "subject_token_type": "urn:ietf:params:oauth:token-type:jwt",
            "token_url": format!("{}/v1/token", server.url),
            "service_account_impersonation_url": format!(
                "{}/v1/projects/-/serviceAccounts/sa@p.iam.gserviceaccount.com:generateAccessToken",
                server.url
            ),
            "service_account_impersonation": { "token_lifetime_seconds": 600 },
            "workforce_pool_user_project": "ignored-when-impersonating",
            "credential_source": {
                "url": format!("{}/subject", server.url),
                "headers": { "Metadata": "True" },
                "format": { "type": "json", "subject_token_field_name": "access_token" },
            },
        }));
        let tok = account
            .access_token(STORAGE_SCOPE, 1_000)
            .expect("impersonate");
        assert_eq!(tok.token, "sa-tok");
        assert_eq!(tok.expires_at_secs, Some(1_800_003_600));
    }

    #[test]
    fn unsupported_sources_and_sts_errors_are_reported() {
        let aws = parse(serde_json::json!({
            "type": "external_account",
            "audience": "aud",
            "subject_token_type": "urn:ietf:params:aws:token-type:aws4_request",
            "credential_source": {
                "environment_id": "aws1",
                "regional_cred_verification_url": "https://sts.{region}.amazonaws.com",
            },
        }));
        let err = aws.access_token(STORAGE_SCOPE, 0).expect_err("aws source");
        assert!(err.to_string().contains("AWS"), "{err}");

        let sts = test_http::spawn(|_| MockResponse::new(400, r#"{"error":"invalid_grant"}"#));
        let dir = tempfile::tempdir().expect("tempdir");
        let token = dir.path().join("token");
        std::fs::write(&token, "jwt").expect("write token");
        let rejected = parse(serde_json::json!({
            "type": "external_account",
            "audience": "aud",
            "subject_token_type": "urn:ietf:params:oauth:token-type:jwt",
            "token_url": format!("{}/v1/token", sts.url),
            "credential_source": { "file": token.to_str().expect("utf8") },
        }));
        let err = rejected
            .access_token(STORAGE_SCOPE, 0)
            .expect_err("sts 400");
        assert!(
            matches!(err, AuthError::TokenExchange(ref m) if m.contains("invalid_grant")),
            "{err}"
        );
    }
}
