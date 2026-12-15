//! Blocking HTTP calls for credential providers.

use std::time::Duration;

pub(super) struct Reply {
    pub(super) status: u16,
    pub(super) body: String,
}

pub(super) enum CallError {
    /// The host didn't answer: refused, unreachable, or timed out.
    Unreachable(String),
    Other(String),
}

impl CallError {
    pub(super) fn into_message(self) -> String {
        match self {
            Self::Unreachable(m) | Self::Other(m) => m,
        }
    }
}

/// Sends one request and returns the status and body, including for error
/// statuses.
pub(super) fn call(
    method: &str,
    url: &str,
    headers: &[(String, String)],
    body: Option<&[u8]>,
    timeout: Duration,
) -> Result<Reply, CallError> {
    let agent = ureq::AgentBuilder::new()
        .timeout_connect(timeout)
        .timeout(timeout)
        .build();
    let mut req = agent.request(method, url);
    for (k, v) in headers {
        if !k.eq_ignore_ascii_case("host") {
            req = req.set(k, v);
        }
    }
    let result = match body {
        Some(b) => req.send_bytes(b),
        None => req.call(),
    };
    let resp = match result {
        Ok(r) | Err(ureq::Error::Status(_, r)) => r,
        Err(ureq::Error::Transport(t)) => {
            let msg = format!("{method} {url}: {t}");
            return Err(match t.kind() {
                ureq::ErrorKind::ConnectionFailed | ureq::ErrorKind::Io => {
                    CallError::Unreachable(msg)
                }
                _ => CallError::Other(msg),
            });
        }
    };
    let status = resp.status();
    let body = resp
        .into_string()
        .map_err(|e| CallError::Other(format!("{method} {url}: read body: {e}")))?;
    Ok(Reply { status, body })
}

/// Returns the start of a response body for an error message.
pub(super) fn snippet(body: &str) -> &str {
    let mut end = body.len().min(256);
    while !body.is_char_boundary(end) {
        end -= 1;
    }
    &body[..end]
}
