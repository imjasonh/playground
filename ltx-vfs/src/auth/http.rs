//! Blocking HTTP calls for credential providers.

use super::AccessToken;
use super::AuthError;
use super::HttpMethod;
use crate::cloud_store::blocking_send;
use crate::cloud_store::body_snippet;
use crate::cloud_store::HttpResponse;
use crate::cloud_store::SendError;
use serde::Deserialize;
use std::sync::OnceLock;
use std::time::Duration;

/// Sends one request on an agent that the credential providers share and
/// returns the response for every status.
pub(super) fn call(
    method: HttpMethod,
    url: &str,
    headers: &[(String, String)],
    body: &[u8],
    timeout: Duration,
) -> Result<HttpResponse, SendError> {
    static AGENT: OnceLock<ureq::Agent> = OnceLock::new();
    blocking_send(
        AGENT.get_or_init(ureq::agent),
        method,
        url,
        headers,
        body,
        Some(timeout),
    )
}

#[derive(Deserialize)]
struct OAuthTokenResponse {
    access_token: String,
    #[serde(default)]
    expires_in: Option<u64>,
}

/// Reads an OAuth 2.0 token response (RFC 6749 section 5.1) from `what`.
pub(super) fn oauth_token(
    what: &str,
    resp: &HttpResponse,
    now_secs: u64,
) -> Result<AccessToken, AuthError> {
    if resp.status != 200 {
        return Err(status_error(what, resp));
    }
    let parsed: OAuthTokenResponse = serde_json::from_slice(&resp.body)
        .map_err(|e| AuthError::TokenExchange(format!("{what} response JSON: {e}")))?;
    Ok(AccessToken {
        token: parsed.access_token,
        expires_at_secs: parsed.expires_in.map(|ttl| now_secs.saturating_add(ttl)),
    })
}

/// Returns the error for an unexpected status from a credential endpoint:
/// [`AuthError::TokenExchange`] for statuses worth retrying (408, 429, and
/// 5xx), and [`AuthError::InvalidCredentials`] for the rest.
pub(super) fn status_error(what: &str, resp: &HttpResponse) -> AuthError {
    let msg = format!(
        "{what} returned HTTP {}: {}",
        resp.status,
        body_snippet(&resp.body)
    );
    match resp.status {
        408 | 429 | 500.. => AuthError::TokenExchange(msg),
        _ => AuthError::InvalidCredentials(msg),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejections_are_permanent_and_overloads_are_retryable() {
        let error = |status| {
            status_error(
                "STS",
                &HttpResponse {
                    status,
                    headers: Vec::new(),
                    body: b"nope".to_vec(),
                },
            )
        };
        for status in [400, 401, 403, 404] {
            assert!(
                matches!(error(status), AuthError::InvalidCredentials(ref m) if m == &format!("STS returned HTTP {status}: nope")),
                "{status}"
            );
        }
        for status in [408, 429, 500, 503] {
            assert!(
                matches!(error(status), AuthError::TokenExchange(_)),
                "{status}"
            );
        }
    }
}
