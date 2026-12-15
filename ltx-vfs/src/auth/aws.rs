//! AWS credential sources beyond environment variables: the shared config and
//! credentials files, STS `AssumeRoleWithWebIdentity` and `AssumeRole`, ECS
//! container credentials, and EC2 IMDSv2. [`default_s3_credential_provider`]
//! tries them in the order the AWS SDKs use.

use super::env_s3_credentials;
use super::AuthError;
use super::AuthProvider as _;
use super::CachedS3CredentialProvider;
use super::ChainS3CredentialProvider;
use super::HttpMethod;
use super::S3CredentialProvider;
use super::S3Credentials;
use super::S3SigV4Auth;
use super::SignableRequest;
use super::StaticS3CredentialProvider;
use crate::cloud_store::extract_xml_tag;
use crate::cloud_store::parse_rfc3339_ms;
use crate::cloud_store::xml_unescape;
use serde::Deserialize;
use std::collections::BTreeMap;
use std::net::IpAddr;
use std::net::Ipv4Addr;
use std::net::Ipv6Addr;
use std::path::Path;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::Mutex;
use std::time::Duration;
use url::Url;

/// Refresh temporary credentials this long before they expire.
const DEFAULT_REFRESH_MARGIN_SECS: u64 = 300;
const STS_API_VERSION: &str = "2011-06-15";
const ECS_RELATIVE_URI_HOST: &str = "http://169.254.170.2";
const DEFAULT_IMDS_ENDPOINT: &str = "http://169.254.169.254";
const IMDS_TOKEN_TTL_SECS: u64 = 21_600;

/// Reads environment variables by name, returning `None` for unset or empty
/// values. Providers take one so tests can supply variables without changing
/// the process environment.
pub(crate) type EnvLookup = Arc<dyn Fn(&str) -> Option<String> + Send + Sync>;

pub(crate) fn process_env() -> EnvLookup {
    Arc::new(|name| std::env::var(name).ok().filter(|v| !v.trim().is_empty()))
}

/// Returns `AWS_REGION`, `AWS_DEFAULT_REGION`, the active profile's
/// `region`, or `us-east-1`.
pub(crate) fn region_from_env() -> String {
    region_with(&process_env())
}

fn region_with(env: &EnvLookup) -> String {
    env("AWS_REGION")
        .or_else(|| env("AWS_DEFAULT_REGION"))
        .or_else(|| {
            ProfileFiles::load(env)
                .profile(&active_profile(env))
                .and_then(|p| p.get("region").cloned())
        })
        .unwrap_or_else(|| "us-east-1".to_string())
}

/// Returns the default AWS credential chain, cached and refreshed five
/// minutes before temporary credentials expire. It tries, in order:
///
/// 1. `AWS_ACCESS_KEY_ID`, `AWS_SECRET_ACCESS_KEY`, `AWS_SESSION_TOKEN`.
/// 2. The `AWS_PROFILE` (or `default`) profile in `AWS_CONFIG_FILE` and
///    `AWS_SHARED_CREDENTIALS_FILE` ([`ProfileS3CredentialProvider`]).
/// 3. `AWS_WEB_IDENTITY_TOKEN_FILE` and `AWS_ROLE_ARN`
///    ([`WebIdentityS3CredentialProvider`]).
/// 4. ECS container credentials ([`EcsS3CredentialProvider`]).
/// 5. EC2 IMDSv2 ([`ImdsS3CredentialProvider`]).
///
/// A source that is configured but fails ends the chain with its error.
pub fn default_s3_credential_provider() -> Arc<dyn S3CredentialProvider> {
    default_chain(process_env())
}

fn default_chain(env: EnvLookup) -> Arc<dyn S3CredentialProvider> {
    let chain = ChainS3CredentialProvider::new(vec![
        Arc::new(EnvProvider { env: env.clone() }),
        Arc::new(ProfileS3CredentialProvider::with_env(None, env.clone())),
        Arc::new(WebIdentityS3CredentialProvider::with_env(env.clone())),
        Arc::new(EcsS3CredentialProvider::with_env(env.clone())),
        Arc::new(ImdsS3CredentialProvider::with_env(env)),
    ]);
    Arc::new(CachedS3CredentialProvider::new(
        Arc::new(chain),
        DEFAULT_REFRESH_MARGIN_SECS,
    ))
}

struct EnvProvider {
    env: EnvLookup,
}

impl S3CredentialProvider for EnvProvider {
    fn name(&self) -> &'static str {
        "s3-env"
    }

    fn may_block(&self, _now_secs: u64) -> bool {
        false
    }

    fn credentials(&self, _now_secs: u64) -> Result<S3Credentials, AuthError> {
        env_s3_credentials(&*self.env)
    }
}

// ============================================================================
// HTTP and parsing helpers
// ============================================================================

struct Reply {
    status: u16,
    body: String,
}

enum CallError {
    /// The host didn't answer: refused, unreachable, or timed out.
    Unreachable(String),
    Other(String),
}

fn http_call(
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

fn call_err(e: CallError) -> AuthError {
    match e {
        CallError::Unreachable(m) | CallError::Other(m) => AuthError::TokenExchange(m),
    }
}

fn snippet(body: &str) -> &str {
    &body[..body.len().min(256)]
}

fn rfc3339_secs(input: &str) -> Option<u64> {
    parse_rfc3339_ms(input).map(|ms| (ms / 1_000).max(0) as u64)
}

/// Credentials JSON from the ECS endpoint and IMDS.
#[derive(Deserialize)]
#[serde(rename_all = "PascalCase")]
struct JsonCredentials {
    #[serde(default)]
    code: Option<String>,
    access_key_id: String,
    secret_access_key: String,
    #[serde(default)]
    token: Option<String>,
    #[serde(default)]
    expiration: Option<String>,
}

impl JsonCredentials {
    fn parse(body: &str, source: &str) -> Result<S3Credentials, AuthError> {
        let c: JsonCredentials = serde_json::from_str(body)
            .map_err(|e| AuthError::TokenExchange(format!("{source} credentials JSON: {e}")))?;
        if let Some(code) = c.code.as_deref() {
            if code != "Success" {
                return Err(AuthError::TokenExchange(format!(
                    "{source} credentials code {code}"
                )));
            }
        }
        Ok(S3Credentials {
            access_key_id: c.access_key_id,
            secret_access_key: c.secret_access_key,
            session_token: c.token.filter(|t| !t.is_empty()),
            expires_at_secs: c.expiration.as_deref().and_then(rfc3339_secs),
        })
    }
}

// ============================================================================
// STS
// ============================================================================

fn sts_endpoint(env: &EnvLookup, region: &str) -> String {
    env("AWS_ENDPOINT_URL_STS")
        .map(|e| e.trim_end_matches('/').to_string())
        .unwrap_or_else(|| format!("https://sts.{region}.amazonaws.com"))
}

fn default_session_name(now_secs: u64) -> String {
    format!("ltx-vfs-{now_secs}")
}

/// Sends an STS query action as a form POST, signed with `signer` when given,
/// and returns the `<Credentials>` in the response.
fn sts_call(
    endpoint: &str,
    params: &[(&str, &str)],
    signer: Option<&S3SigV4Auth>,
    now_secs: u64,
) -> Result<S3Credentials, AuthError> {
    let action = params
        .iter()
        .find(|(k, _)| *k == "Action")
        .map_or("STS", |(_, v)| *v);
    let body = url::form_urlencoded::Serializer::new(String::new())
        .extend_pairs(params)
        .finish();
    let mut req =
        SignableRequest::new(HttpMethod::Post, format!("{endpoint}/")).with_body(body.into_bytes());
    req.set_header(
        "Content-Type",
        "application/x-www-form-urlencoded; charset=utf-8",
    );
    if let Some(signer) = signer {
        signer.authorize(&mut req, now_secs)?;
    }
    let reply = http_call(
        "POST",
        &req.url,
        &req.headers,
        Some(&req.body),
        Duration::from_secs(10),
    )
    .map_err(call_err)?;
    if reply.status != 200 {
        return Err(AuthError::TokenExchange(format!(
            "STS {action} returned HTTP {}: {}",
            reply.status,
            snippet(&reply.body)
        )));
    }
    let creds = extract_xml_tag(&reply.body, "Credentials").ok_or_else(|| {
        AuthError::TokenExchange(format!("STS {action} response has no Credentials"))
    })?;
    let field = |tag: &str| {
        extract_xml_tag(creds, tag)
            .map(xml_unescape)
            .ok_or_else(|| AuthError::TokenExchange(format!("STS {action} response has no {tag}")))
    };
    Ok(S3Credentials {
        access_key_id: field("AccessKeyId")?,
        secret_access_key: field("SecretAccessKey")?,
        session_token: Some(field("SessionToken")?),
        expires_at_secs: extract_xml_tag(creds, "Expiration").and_then(rfc3339_secs),
    })
}

struct WebIdentityParams {
    token_file: PathBuf,
    role_arn: String,
    session_name: Option<String>,
    sts_endpoint: String,
}

fn assume_role_with_web_identity(
    p: &WebIdentityParams,
    now_secs: u64,
) -> Result<S3Credentials, AuthError> {
    let token = std::fs::read_to_string(&p.token_file).map_err(|e| {
        AuthError::InvalidCredentials(format!(
            "read web identity token {}: {e}",
            p.token_file.display()
        ))
    })?;
    let session = p
        .session_name
        .clone()
        .unwrap_or_else(|| default_session_name(now_secs));
    sts_call(
        &p.sts_endpoint,
        &[
            ("Action", "AssumeRoleWithWebIdentity"),
            ("Version", STS_API_VERSION),
            ("RoleArn", &p.role_arn),
            ("RoleSessionName", &session),
            ("WebIdentityToken", token.trim()),
        ],
        None,
        now_secs,
    )
}

struct AssumeRoleParams<'a> {
    role_arn: &'a str,
    session_name: String,
    external_id: Option<&'a str>,
    duration_seconds: Option<&'a str>,
    region: &'a str,
    sts_endpoint: String,
}

fn assume_role(
    source: S3Credentials,
    p: &AssumeRoleParams<'_>,
    now_secs: u64,
) -> Result<S3Credentials, AuthError> {
    let signer = S3SigV4Auth::new(
        p.region,
        "sts",
        Arc::new(StaticS3CredentialProvider::new(source)),
    );
    let mut params = vec![
        ("Action", "AssumeRole"),
        ("Version", STS_API_VERSION),
        ("RoleArn", p.role_arn),
        ("RoleSessionName", p.session_name.as_str()),
    ];
    if let Some(id) = p.external_id {
        params.push(("ExternalId", id));
    }
    if let Some(d) = p.duration_seconds {
        params.push(("DurationSeconds", d));
    }
    sts_call(&p.sts_endpoint, &params, Some(&signer), now_secs)
}

// ============================================================================
// Shared config and credentials files
// ============================================================================

type Profile = BTreeMap<String, String>;

fn home_dir(env: &EnvLookup) -> Option<PathBuf> {
    env("HOME")
        .or_else(|| env("USERPROFILE"))
        .map(PathBuf::from)
}

fn expand_home(path: &str, env: &EnvLookup) -> PathBuf {
    match (path.strip_prefix("~/"), home_dir(env)) {
        (Some(rest), Some(home)) => home.join(rest),
        _ => PathBuf::from(path),
    }
}

fn active_profile(env: &EnvLookup) -> String {
    env("AWS_PROFILE").unwrap_or_else(|| "default".to_string())
}

/// Parses an INI file into sections. Indented lines (nested settings such as
/// `s3 =` blocks) and comments are skipped.
fn parse_ini(text: &str) -> BTreeMap<String, Profile> {
    let mut sections: BTreeMap<String, Profile> = BTreeMap::new();
    let mut current: Option<String> = None;
    for line in text.lines() {
        if line.starts_with([' ', '\t']) {
            continue;
        }
        let line = line.trim();
        if line.is_empty() || line.starts_with(['#', ';']) {
            continue;
        }
        if let Some(name) = line.strip_prefix('[').and_then(|l| l.strip_suffix(']')) {
            let name = name.trim().to_string();
            sections.entry(name.clone()).or_default();
            current = Some(name);
            continue;
        }
        let (Some(section), Some((k, v))) = (&current, line.split_once('=')) else {
            continue;
        };
        sections
            .entry(section.clone())
            .or_default()
            .insert(k.trim().to_ascii_lowercase(), v.trim().to_string());
    }
    sections
}

struct ProfileFiles {
    profiles: BTreeMap<String, Profile>,
}

impl ProfileFiles {
    fn load(env: &EnvLookup) -> Self {
        let config = env("AWS_CONFIG_FILE")
            .map(|p| expand_home(&p, env))
            .or_else(|| home_dir(env).map(|h| h.join(".aws").join("config")));
        let credentials = env("AWS_SHARED_CREDENTIALS_FILE")
            .map(|p| expand_home(&p, env))
            .or_else(|| home_dir(env).map(|h| h.join(".aws").join("credentials")));
        Self::load_paths(config.as_deref(), credentials.as_deref())
    }

    fn load_paths(config: Option<&Path>, credentials: Option<&Path>) -> Self {
        let read = |p: Option<&Path>| {
            p.and_then(|p| std::fs::read_to_string(p).ok())
                .unwrap_or_default()
        };
        let mut profiles: BTreeMap<String, Profile> = BTreeMap::new();
        for (section, keys) in parse_ini(&read(config)) {
            let name = if section == "default" {
                "default".to_string()
            } else if let Some(n) = section.strip_prefix("profile ") {
                n.trim().to_string()
            } else {
                continue;
            };
            profiles.entry(name).or_default().extend(keys);
        }
        // The credentials file wins over the config file for the same key.
        for (name, keys) in parse_ini(&read(credentials)) {
            profiles.entry(name).or_default().extend(keys);
        }
        Self { profiles }
    }

    fn profile(&self, name: &str) -> Option<&Profile> {
        self.profiles.get(name)
    }
}

/// [`S3CredentialProvider`] for a named profile in the AWS shared config
/// (`AWS_CONFIG_FILE`, default `~/.aws/config`) and credentials
/// (`AWS_SHARED_CREDENTIALS_FILE`, default `~/.aws/credentials`) files.
///
/// Supports static keys (`aws_access_key_id`, `aws_secret_access_key`,
/// `aws_session_token`), `role_arn` with `web_identity_token_file`, and
/// `role_arn` with `source_profile` or `credential_source` (`Environment`,
/// `Ec2InstanceMetadata`, `EcsContainer`), which calls STS `AssumeRole`
/// signed with the source credentials. `external_id`, `duration_seconds`,
/// `role_session_name`, and `region` apply to the role. SSO and
/// `credential_process` profiles return an error.
pub struct ProfileS3CredentialProvider {
    profile: Option<String>,
    files: Option<(Option<PathBuf>, Option<PathBuf>)>,
    env: EnvLookup,
}

impl ProfileS3CredentialProvider {
    /// Uses `AWS_PROFILE` (or `default`) and the file locations from the
    /// environment.
    pub fn from_env() -> Self {
        Self::with_env(None, process_env())
    }

    /// Uses the named profile and the file locations from the environment.
    pub fn new(profile: impl Into<String>) -> Self {
        Self::with_env(Some(profile.into()), process_env())
    }

    /// Reads these files instead of the ones the environment names.
    pub fn with_files(mut self, config: Option<PathBuf>, credentials: Option<PathBuf>) -> Self {
        self.files = Some((config, credentials));
        self
    }

    fn with_env(profile: Option<String>, env: EnvLookup) -> Self {
        Self {
            profile,
            files: None,
            env,
        }
    }

    fn load_files(&self) -> ProfileFiles {
        match &self.files {
            Some((config, creds)) => ProfileFiles::load_paths(config.as_deref(), creds.as_deref()),
            None => ProfileFiles::load(&self.env),
        }
    }

    fn resolve(
        &self,
        files: &ProfileFiles,
        name: &str,
        visited: &mut Vec<String>,
        now_secs: u64,
    ) -> Result<S3Credentials, AuthError> {
        if visited.iter().any(|v| v == name) {
            return Err(AuthError::InvalidCredentials(format!(
                "profile {name} is in a source_profile loop"
            )));
        }
        visited.push(name.to_string());
        let p = files.profile(name).ok_or_else(|| {
            AuthError::InvalidCredentials(format!("profile {name} does not exist"))
        })?;
        let Some(role_arn) = p.get("role_arn") else {
            return static_profile_credentials(name, p);
        };
        let region = p
            .get("region")
            .cloned()
            .unwrap_or_else(|| region_with(&self.env));
        let session_name = p
            .get("role_session_name")
            .cloned()
            .unwrap_or_else(|| default_session_name(now_secs));
        if let Some(token_file) = p.get("web_identity_token_file") {
            return assume_role_with_web_identity(
                &WebIdentityParams {
                    token_file: expand_home(token_file, &self.env),
                    role_arn: role_arn.clone(),
                    session_name: Some(session_name),
                    sts_endpoint: sts_endpoint(&self.env, &region),
                },
                now_secs,
            );
        }
        let source = if let Some(src) = p.get("source_profile") {
            if src == name {
                static_profile_credentials(name, p)?
            } else {
                self.resolve(files, src, visited, now_secs)?
            }
        } else if let Some(cs) = p.get("credential_source") {
            match cs.as_str() {
                "Environment" => env_s3_credentials(&*self.env)?,
                "Ec2InstanceMetadata" => {
                    ImdsS3CredentialProvider::with_env(self.env.clone()).credentials(now_secs)?
                }
                "EcsContainer" => {
                    EcsS3CredentialProvider::with_env(self.env.clone()).credentials(now_secs)?
                }
                other => {
                    return Err(AuthError::InvalidCredentials(format!(
                        "profile {name}: unsupported credential_source {other}"
                    )))
                }
            }
        } else {
            return Err(AuthError::InvalidCredentials(format!(
                "profile {name} sets role_arn without source_profile, credential_source, \
                 or web_identity_token_file"
            )));
        };
        assume_role(
            source,
            &AssumeRoleParams {
                role_arn,
                session_name,
                external_id: p.get("external_id").map(String::as_str),
                duration_seconds: p.get("duration_seconds").map(String::as_str),
                region: &region,
                sts_endpoint: sts_endpoint(&self.env, &region),
            },
            now_secs,
        )
    }
}

fn static_profile_credentials(name: &str, p: &Profile) -> Result<S3Credentials, AuthError> {
    match (p.get("aws_access_key_id"), p.get("aws_secret_access_key")) {
        (Some(id), Some(secret)) if !id.is_empty() && !secret.is_empty() => Ok(S3Credentials {
            access_key_id: id.clone(),
            secret_access_key: secret.clone(),
            session_token: p
                .get("aws_session_token")
                .filter(|t| !t.is_empty())
                .cloned(),
            expires_at_secs: None,
        }),
        _ if p.contains_key("credential_process") || p.contains_key("sso_start_url") => {
            Err(AuthError::InvalidCredentials(format!(
                "profile {name} uses credential_process or SSO, which ltx-vfs doesn't support"
            )))
        }
        _ => Err(AuthError::MissingCredentials(format!(
            "profile {name} has no credentials"
        ))),
    }
}

impl S3CredentialProvider for ProfileS3CredentialProvider {
    fn name(&self) -> &'static str {
        "s3-profile"
    }

    fn credentials(&self, now_secs: u64) -> Result<S3Credentials, AuthError> {
        let files = self.load_files();
        let explicit = self.profile.is_some() || self.env.as_ref()("AWS_PROFILE").is_some();
        let name = self
            .profile
            .clone()
            .unwrap_or_else(|| active_profile(&self.env));
        if files.profile(&name).is_none() {
            let msg = format!("profile {name} not found in the AWS config or credentials file");
            return Err(if explicit {
                AuthError::InvalidCredentials(msg)
            } else {
                AuthError::MissingCredentials(msg)
            });
        }
        self.resolve(&files, &name, &mut Vec::new(), now_secs)
    }
}

// ============================================================================
// Web identity
// ============================================================================

/// [`S3CredentialProvider`] that exchanges an OIDC token file for role
/// credentials with STS `AssumeRoleWithWebIdentity`, as EKS IRSA and other
/// workload identity setups configure.
///
/// [`WebIdentityS3CredentialProvider::from_env`] reads
/// `AWS_WEB_IDENTITY_TOKEN_FILE`, `AWS_ROLE_ARN`, and optional
/// `AWS_ROLE_SESSION_NAME`. The STS endpoint is `AWS_ENDPOINT_URL_STS` or
/// `https://sts.<region>.amazonaws.com`. The token file is read on each
/// refresh, because the platform rotates it.
pub struct WebIdentityS3CredentialProvider {
    source: WebIdentitySource,
}

enum WebIdentitySource {
    Env(EnvLookup),
    Explicit(WebIdentityParams),
}

impl WebIdentityS3CredentialProvider {
    pub fn from_env() -> Self {
        Self::with_env(process_env())
    }

    /// Assumes `role_arn` with the token in `token_file` through the STS
    /// endpoint at `sts_endpoint`.
    pub fn new(
        token_file: impl Into<PathBuf>,
        role_arn: impl Into<String>,
        sts_endpoint: impl Into<String>,
    ) -> Self {
        Self {
            source: WebIdentitySource::Explicit(WebIdentityParams {
                token_file: token_file.into(),
                role_arn: role_arn.into(),
                session_name: None,
                sts_endpoint: sts_endpoint.into().trim_end_matches('/').to_string(),
            }),
        }
    }

    fn with_env(env: EnvLookup) -> Self {
        Self {
            source: WebIdentitySource::Env(env),
        }
    }
}

impl S3CredentialProvider for WebIdentityS3CredentialProvider {
    fn name(&self) -> &'static str {
        "s3-web-identity"
    }

    fn credentials(&self, now_secs: u64) -> Result<S3Credentials, AuthError> {
        match &self.source {
            WebIdentitySource::Explicit(p) => assume_role_with_web_identity(p, now_secs),
            WebIdentitySource::Env(env) => {
                let (Some(token_file), Some(role_arn)) =
                    (env("AWS_WEB_IDENTITY_TOKEN_FILE"), env("AWS_ROLE_ARN"))
                else {
                    return Err(AuthError::MissingCredentials(
                        "AWS_WEB_IDENTITY_TOKEN_FILE and AWS_ROLE_ARN are not both set".to_string(),
                    ));
                };
                let region = region_with(env);
                let p = WebIdentityParams {
                    token_file: expand_home(&token_file, env),
                    role_arn,
                    session_name: env("AWS_ROLE_SESSION_NAME"),
                    sts_endpoint: sts_endpoint(env, &region),
                };
                assume_role_with_web_identity(&p, now_secs)
            }
        }
    }
}

// ============================================================================
// ECS container credentials
// ============================================================================

/// [`S3CredentialProvider`] for the ECS and EKS Pod Identity container
/// credentials endpoint.
///
/// Reads `AWS_CONTAINER_CREDENTIALS_RELATIVE_URI` (a path on
/// `169.254.170.2`) or `AWS_CONTAINER_CREDENTIALS_FULL_URI`, which must be
/// HTTPS or HTTP to a loopback address or the ECS or EKS link-local
/// endpoint. Sends `AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE` (read on each
/// refresh) or `AWS_CONTAINER_AUTHORIZATION_TOKEN` as the `Authorization`
/// header.
pub struct EcsS3CredentialProvider {
    env: EnvLookup,
}

impl EcsS3CredentialProvider {
    pub fn from_env() -> Self {
        Self::with_env(process_env())
    }

    fn with_env(env: EnvLookup) -> Self {
        Self { env }
    }

    fn endpoint(&self) -> Result<String, AuthError> {
        if let Some(rel) = self.env.as_ref()("AWS_CONTAINER_CREDENTIALS_RELATIVE_URI") {
            let rel = if rel.starts_with('/') {
                rel
            } else {
                format!("/{rel}")
            };
            return Ok(format!("{ECS_RELATIVE_URI_HOST}{rel}"));
        }
        if let Some(full) = self.env.as_ref()("AWS_CONTAINER_CREDENTIALS_FULL_URI") {
            validate_full_uri(&full)?;
            return Ok(full);
        }
        Err(AuthError::MissingCredentials(
            "AWS_CONTAINER_CREDENTIALS_RELATIVE_URI and _FULL_URI are not set".to_string(),
        ))
    }
}

fn validate_full_uri(uri: &str) -> Result<(), AuthError> {
    let url = Url::parse(uri).map_err(|e| {
        AuthError::InvalidCredentials(format!("AWS_CONTAINER_CREDENTIALS_FULL_URI {uri}: {e}"))
    })?;
    if url.scheme() == "https" {
        return Ok(());
    }
    let allowed = url.scheme() == "http"
        && match url.host() {
            Some(url::Host::Domain(d)) => d == "localhost",
            Some(url::Host::Ipv4(ip)) => {
                ip.is_loopback()
                    || ip == Ipv4Addr::new(169, 254, 170, 2)
                    || ip == Ipv4Addr::new(169, 254, 170, 23)
            }
            Some(url::Host::Ipv6(ip)) => {
                IpAddr::V6(ip).is_loopback()
                    || ip == Ipv6Addr::new(0xfd00, 0xec2, 0, 0, 0, 0, 0, 0x23)
            }
            None => false,
        };
    if allowed {
        Ok(())
    } else {
        Err(AuthError::InvalidCredentials(format!(
            "AWS_CONTAINER_CREDENTIALS_FULL_URI {uri} must use HTTPS or a loopback or ECS host"
        )))
    }
}

impl S3CredentialProvider for EcsS3CredentialProvider {
    fn name(&self) -> &'static str {
        "s3-ecs"
    }

    fn credentials(&self, _now_secs: u64) -> Result<S3Credentials, AuthError> {
        let url = self.endpoint()?;
        let token = match self.env.as_ref()("AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE") {
            Some(path) => Some(
                std::fs::read_to_string(&path)
                    .map_err(|e| {
                        AuthError::InvalidCredentials(format!(
                            "read container authorization token {path}: {e}"
                        ))
                    })?
                    .trim()
                    .to_string(),
            ),
            None => self.env.as_ref()("AWS_CONTAINER_AUTHORIZATION_TOKEN"),
        };
        let mut headers = vec![("Accept".to_string(), "application/json".to_string())];
        if let Some(t) = token {
            headers.push(("Authorization".to_string(), t));
        }
        let reply =
            http_call("GET", &url, &headers, None, Duration::from_secs(5)).map_err(call_err)?;
        if reply.status != 200 {
            return Err(AuthError::TokenExchange(format!(
                "container credentials endpoint returned HTTP {}: {}",
                reply.status,
                snippet(&reply.body)
            )));
        }
        JsonCredentials::parse(&reply.body, "container")
    }
}

// ============================================================================
// EC2 instance metadata (IMDSv2)
// ============================================================================

/// [`S3CredentialProvider`] for the EC2 instance profile through IMDSv2.
///
/// Gets a session token with `PUT /latest/api/token`, caches it for its
/// six-hour lifetime, and reads the role credentials under
/// `/latest/meta-data/iam/security-credentials/`. The endpoint is
/// `AWS_EC2_METADATA_SERVICE_ENDPOINT` or `http://169.254.169.254`, and
/// `AWS_EC2_METADATA_DISABLED=true` turns the provider off. When the
/// endpoint doesn't answer within a second, the provider reports missing
/// credentials so a chain can end with a useful error off EC2.
pub struct ImdsS3CredentialProvider {
    env: EnvLookup,
    endpoint: Option<String>,
    session: Mutex<Option<(String, u64)>>,
}

impl ImdsS3CredentialProvider {
    pub fn from_env() -> Self {
        Self::with_env(process_env())
    }

    /// Uses the metadata service at `endpoint`, such as `http://[fd00:ec2::254]`.
    pub fn with_endpoint(endpoint: impl Into<String>) -> Self {
        let mut p = Self::from_env();
        p.endpoint = Some(endpoint.into());
        p
    }

    fn with_env(env: EnvLookup) -> Self {
        Self {
            env,
            endpoint: None,
            session: Mutex::new(None),
        }
    }

    fn base(&self) -> String {
        self.endpoint
            .clone()
            .or_else(|| self.env.as_ref()("AWS_EC2_METADATA_SERVICE_ENDPOINT"))
            .unwrap_or_else(|| DEFAULT_IMDS_ENDPOINT.to_string())
            .trim_end_matches('/')
            .to_string()
    }

    fn session_token(&self, base: &str, now_secs: u64) -> Result<String, AuthError> {
        let mut guard = self.session.lock().expect("IMDS session mutex");
        if let Some((tok, exp)) = guard.as_ref() {
            if now_secs.saturating_add(60) < *exp {
                return Ok(tok.clone());
            }
        }
        let headers = [(
            "x-aws-ec2-metadata-token-ttl-seconds".to_string(),
            IMDS_TOKEN_TTL_SECS.to_string(),
        )];
        let url = format!("{base}/latest/api/token");
        let reply = http_call("PUT", &url, &headers, Some(&[]), Duration::from_secs(1)).map_err(
            |e| match e {
                CallError::Unreachable(m) => {
                    AuthError::MissingCredentials(format!("instance metadata unreachable: {m}"))
                }
                CallError::Other(m) => AuthError::TokenExchange(m),
            },
        )?;
        if reply.status != 200 {
            return Err(AuthError::TokenExchange(format!(
                "IMDS token request returned HTTP {}",
                reply.status
            )));
        }
        let tok = reply.body.trim().to_string();
        *guard = Some((tok.clone(), now_secs.saturating_add(IMDS_TOKEN_TTL_SECS)));
        Ok(tok)
    }

    /// GETs `path` with the session token, refreshing the token once if IMDS
    /// rejects it.
    fn get(&self, base: &str, path: &str, now_secs: u64) -> Result<Reply, AuthError> {
        for attempt in 0..2 {
            let tok = self.session_token(base, now_secs)?;
            let headers = [("x-aws-ec2-metadata-token".to_string(), tok)];
            let reply = http_call(
                "GET",
                &format!("{base}{path}"),
                &headers,
                None,
                Duration::from_secs(2),
            )
            .map_err(call_err)?;
            if reply.status == 401 && attempt == 0 {
                *self.session.lock().expect("IMDS session mutex") = None;
                continue;
            }
            return Ok(reply);
        }
        unreachable!("the second attempt always returns")
    }
}

impl S3CredentialProvider for ImdsS3CredentialProvider {
    fn name(&self) -> &'static str {
        "s3-imds"
    }

    fn credentials(&self, now_secs: u64) -> Result<S3Credentials, AuthError> {
        if self.env.as_ref()("AWS_EC2_METADATA_DISABLED")
            .is_some_and(|v| v.eq_ignore_ascii_case("true"))
        {
            return Err(AuthError::MissingCredentials(
                "AWS_EC2_METADATA_DISABLED is true".to_string(),
            ));
        }
        let base = self.base();
        const ROLE_PATH: &str = "/latest/meta-data/iam/security-credentials/";
        let roles = self.get(&base, ROLE_PATH, now_secs)?;
        if roles.status == 404 {
            return Err(AuthError::MissingCredentials(
                "the instance has no IAM instance profile".to_string(),
            ));
        }
        if roles.status != 200 {
            return Err(AuthError::TokenExchange(format!(
                "IMDS role list returned HTTP {}",
                roles.status
            )));
        }
        let role = roles
            .body
            .lines()
            .map(str::trim)
            .find(|l| !l.is_empty())
            .ok_or_else(|| AuthError::MissingCredentials("IMDS listed no role".to_string()))?
            .to_string();
        let creds = self.get(&base, &format!("{ROLE_PATH}{role}"), now_secs)?;
        if creds.status != 200 {
            return Err(AuthError::TokenExchange(format!(
                "IMDS credentials for role {role} returned HTTP {}",
                creds.status
            )));
        }
        JsonCredentials::parse(&creds.body, "instance metadata")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_http;
    use crate::test_http::MockResponse;
    use std::sync::atomic::AtomicUsize;
    use std::sync::atomic::Ordering;

    const NOW: u64 = 1_800_000_000;

    fn env_of(pairs: &[(&str, &str)]) -> EnvLookup {
        let map: BTreeMap<String, String> = pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect();
        Arc::new(move |k| map.get(k).cloned())
    }

    fn sts_response(action: &str, id: &str) -> MockResponse {
        MockResponse::new(
            200,
            format!(
                "<{action}Response><{action}Result><Credentials>\
                 <AccessKeyId>{id}</AccessKeyId><SecretAccessKey>secret-{id}</SecretAccessKey>\
                 <SessionToken>session&amp;{id}</SessionToken>\
                 <Expiration>2027-01-15T08:00:00Z</Expiration>\
                 </Credentials></{action}Result></{action}Response>"
            ),
        )
        .with_header("Content-Type", "text/xml")
    }

    #[test]
    fn ini_parser_reads_profiles_and_skips_nested_settings() {
        let dir = tempfile::tempdir().expect("tempdir");
        let config = dir.path().join("config");
        let creds = dir.path().join("credentials");
        std::fs::write(
            &config,
            "# comment\n[default]\nregion = us-west-2\n\n[profile dev]\n\
             aws_access_key_id = from-config\nregion=eu-west-1\ns3 =\n  max_concurrent_requests = 4\n\
             [sso-session corp]\nsso_region = us-east-1\n",
        )
        .expect("write config");
        std::fs::write(
            &creds,
            "[dev]\naws_access_key_id = AKID_DEV\naws_secret_access_key = dev-secret\n; note\n",
        )
        .expect("write credentials");
        let files = ProfileFiles::load_paths(Some(&config), Some(&creds));
        let dev = files.profile("dev").expect("dev profile");
        assert_eq!(
            dev.get("aws_access_key_id").map(String::as_str),
            Some("AKID_DEV")
        );
        assert_eq!(dev.get("region").map(String::as_str), Some("eu-west-1"));
        assert!(!dev.contains_key("max_concurrent_requests"));
        assert!(files.profile("corp").is_none());

        let env = env_of(&[
            ("HOME", dir.path().to_str().expect("utf8")),
            ("AWS_CONFIG_FILE", config.to_str().expect("utf8")),
            ("AWS_SHARED_CREDENTIALS_FILE", creds.to_str().expect("utf8")),
            ("AWS_PROFILE", "dev"),
        ]);
        let c = ProfileS3CredentialProvider::with_env(None, env.clone())
            .credentials(NOW)
            .expect("dev credentials");
        assert_eq!(c.access_key_id, "AKID_DEV");
        assert_eq!(c.expires_at_secs, None);
        assert_eq!(region_with(&env), "eu-west-1");

        let missing = ProfileS3CredentialProvider::with_env(Some("nope".to_string()), env)
            .credentials(NOW)
            .expect_err("unknown profile");
        assert!(matches!(missing, AuthError::InvalidCredentials(_)));
    }

    #[test]
    fn profile_with_source_profile_assumes_role_with_signed_sts_request() {
        let server = test_http::spawn(|req| {
            let form = req.form();
            assert_eq!(req.method, "POST");
            assert_eq!(form.get("Action").map(String::as_str), Some("AssumeRole"));
            assert_eq!(
                form.get("RoleArn").map(String::as_str),
                Some("arn:aws:iam::123456789012:role/app")
            );
            assert_eq!(form.get("ExternalId").map(String::as_str), Some("ext-1"));
            assert_eq!(
                form.get("RoleSessionName").map(String::as_str),
                Some("sess")
            );
            let auth = req.header("authorization").unwrap_or("");
            assert!(
                auth.starts_with(
                    "AWS4-HMAC-SHA256 Credential=AKID_BASE/20270115/us-west-2/sts/aws4_request"
                ),
                "{auth}"
            );
            assert!(
                auth.contains("SignedHeaders=content-type;host;x-amz-date"),
                "{auth}"
            );
            sts_response("AssumeRole", "ASIA_ROLE")
        });
        let dir = tempfile::tempdir().expect("tempdir");
        let config = dir.path().join("config");
        std::fs::write(
            &config,
            "[profile app]\nrole_arn = arn:aws:iam::123456789012:role/app\nsource_profile = base\n\
             external_id = ext-1\nrole_session_name = sess\nregion = us-west-2\n\
             [profile base]\naws_access_key_id = AKID_BASE\naws_secret_access_key = base-secret\n",
        )
        .expect("write config");
        let env = env_of(&[
            ("HOME", dir.path().to_str().expect("utf8")),
            ("AWS_CONFIG_FILE", config.to_str().expect("utf8")),
            ("AWS_ENDPOINT_URL_STS", server.url.as_str()),
        ]);
        let c = ProfileS3CredentialProvider::with_env(Some("app".to_string()), env)
            .credentials(1_800_000_000)
            .expect("assume role");
        assert_eq!(c.access_key_id, "ASIA_ROLE");
        assert_eq!(c.session_token.as_deref(), Some("session&ASIA_ROLE"));
        assert_eq!(c.expires_at_secs, rfc3339_secs("2027-01-15T08:00:00Z"));
    }

    #[test]
    fn source_profile_loop_is_an_error() {
        let dir = tempfile::tempdir().expect("tempdir");
        let config = dir.path().join("config");
        std::fs::write(
            &config,
            "[profile a]\nrole_arn = arn:a\nsource_profile = b\n\
             [profile b]\nrole_arn = arn:b\nsource_profile = a\n",
        )
        .expect("write config");
        let err = ProfileS3CredentialProvider::new("a")
            .with_files(Some(config), None)
            .credentials(NOW)
            .expect_err("loop");
        assert!(err.to_string().contains("loop"), "{err}");
    }

    #[test]
    fn web_identity_from_env_and_profile_send_unsigned_token_exchange() {
        let calls = Arc::new(AtomicUsize::new(0));
        let calls_bg = Arc::clone(&calls);
        let server = test_http::spawn(move |req| {
            calls_bg.fetch_add(1, Ordering::SeqCst);
            assert!(req.header("authorization").is_none());
            let form = req.form();
            assert_eq!(
                form.get("Action").map(String::as_str),
                Some("AssumeRoleWithWebIdentity")
            );
            assert_eq!(
                form.get("WebIdentityToken").map(String::as_str),
                Some("oidc-jwt")
            );
            assert_eq!(
                form.get("RoleArn").map(String::as_str),
                Some("arn:aws:iam::1:role/w")
            );
            let session = form.get("RoleSessionName").cloned().unwrap_or_default();
            sts_response("AssumeRoleWithWebIdentity", &format!("ASIA_{session}"))
        });
        let dir = tempfile::tempdir().expect("tempdir");
        let token = dir.path().join("token");
        std::fs::write(&token, "oidc-jwt\n").expect("write token");

        let env = env_of(&[
            ("AWS_WEB_IDENTITY_TOKEN_FILE", token.to_str().expect("utf8")),
            ("AWS_ROLE_ARN", "arn:aws:iam::1:role/w"),
            ("AWS_ROLE_SESSION_NAME", "pod"),
            ("AWS_ENDPOINT_URL_STS", server.url.as_str()),
        ]);
        let c = WebIdentityS3CredentialProvider::with_env(env)
            .credentials(NOW)
            .expect("web identity");
        assert_eq!(c.access_key_id, "ASIA_pod");

        let explicit =
            WebIdentityS3CredentialProvider::new(&token, "arn:aws:iam::1:role/w", &server.url)
                .credentials(NOW)
                .expect("explicit web identity");
        assert_eq!(explicit.access_key_id, format!("ASIA_ltx-vfs-{NOW}"));

        let config = dir.path().join("config");
        std::fs::write(
            &config,
            format!(
                "[default]\nrole_arn = arn:aws:iam::1:role/w\nweb_identity_token_file = {}\n\
                 role_session_name = prof\n",
                token.display()
            ),
        )
        .expect("write config");
        let env = env_of(&[
            ("AWS_CONFIG_FILE", config.to_str().expect("utf8")),
            ("AWS_ENDPOINT_URL_STS", server.url.as_str()),
        ]);
        let c = ProfileS3CredentialProvider::with_env(None, env)
            .credentials(NOW)
            .expect("profile web identity");
        assert_eq!(c.access_key_id, "ASIA_prof");
        assert_eq!(calls.load(Ordering::SeqCst), 3);

        let none = WebIdentityS3CredentialProvider::with_env(env_of(&[]))
            .credentials(NOW)
            .expect_err("unset");
        assert!(matches!(none, AuthError::MissingCredentials(_)));
    }

    #[test]
    fn ecs_full_uri_sends_token_from_file_and_parses_credentials() {
        let server = test_http::spawn(|req| {
            assert_eq!(req.path(), "/creds");
            if req.header("authorization") != Some("pod-identity-token") {
                return MockResponse::new(401, "no token");
            }
            MockResponse::json(serde_json::json!({
                "AccessKeyId": "ASIA_ECS",
                "SecretAccessKey": "ecs-secret",
                "Token": "ecs-session",
                "Expiration": "2027-01-15T08:00:00Z",
            }))
        });
        let dir = tempfile::tempdir().expect("tempdir");
        let token = dir.path().join("token");
        std::fs::write(&token, "pod-identity-token\n").expect("write token");
        let env = env_of(&[
            (
                "AWS_CONTAINER_CREDENTIALS_FULL_URI",
                &format!("{}/creds", server.url),
            ),
            (
                "AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE",
                token.to_str().expect("utf8"),
            ),
        ]);
        let c = EcsS3CredentialProvider::with_env(env)
            .credentials(NOW)
            .expect("ecs");
        assert_eq!(c.access_key_id, "ASIA_ECS");
        assert_eq!(c.session_token.as_deref(), Some("ecs-session"));
        assert_eq!(c.expires_at_secs, rfc3339_secs("2027-01-15T08:00:00Z"));
    }

    #[test]
    fn ecs_endpoint_rules() {
        let rel = EcsS3CredentialProvider::with_env(env_of(&[(
            "AWS_CONTAINER_CREDENTIALS_RELATIVE_URI",
            "/v2/credentials/abc",
        )]));
        assert_eq!(
            rel.endpoint().expect("relative"),
            "http://169.254.170.2/v2/credentials/abc"
        );
        for ok in [
            "https://creds.example.com/x",
            "http://127.0.0.1:9000/x",
            "http://localhost/x",
            "http://169.254.170.23/v1/credentials",
            "http://[fd00:ec2::23]/v1/credentials",
            "http://[::1]/x",
        ] {
            assert!(validate_full_uri(ok).is_ok(), "{ok}");
        }
        for bad in [
            "http://example.com/x",
            "http://10.0.0.1/x",
            "ftp://127.0.0.1/x",
        ] {
            assert!(validate_full_uri(bad).is_err(), "{bad}");
        }
        let none = EcsS3CredentialProvider::with_env(env_of(&[]))
            .credentials(NOW)
            .expect_err("unset");
        assert!(matches!(none, AuthError::MissingCredentials(_)));
    }

    #[test]
    fn imds_reuses_session_token_and_refreshes_it_after_401() {
        let token_puts = Arc::new(AtomicUsize::new(0));
        let puts_bg = Arc::clone(&token_puts);
        let reject_next = Arc::new(Mutex::new(false));
        let reject_bg = Arc::clone(&reject_next);
        let server = test_http::spawn(move |req| {
            if req.method == "PUT" && req.path() == "/latest/api/token" {
                assert_eq!(
                    req.header("x-aws-ec2-metadata-token-ttl-seconds"),
                    Some("21600")
                );
                let n = puts_bg.fetch_add(1, Ordering::SeqCst) + 1;
                return MockResponse::new(200, format!("imds-tok-{n}"));
            }
            let tok = req
                .header("x-aws-ec2-metadata-token")
                .unwrap_or("")
                .to_string();
            let mut reject = reject_bg.lock().expect("reject mutex");
            if *reject && tok == "imds-tok-1" {
                *reject = false;
                return MockResponse::new(401, "");
            }
            match req.path() {
                "/latest/meta-data/iam/security-credentials/" => {
                    MockResponse::new(200, "app-role\n")
                }
                "/latest/meta-data/iam/security-credentials/app-role" => {
                    MockResponse::json(serde_json::json!({
                        "Code": "Success",
                        "AccessKeyId": format!("ASIA_{tok}"),
                        "SecretAccessKey": "imds-secret",
                        "Token": "imds-session",
                        "Expiration": "2027-01-15T08:00:00Z",
                    }))
                }
                _ => MockResponse::new(404, ""),
            }
        });
        let imds = ImdsS3CredentialProvider::with_env(env_of(&[(
            "AWS_EC2_METADATA_SERVICE_ENDPOINT",
            server.url.as_str(),
        )]));
        assert_eq!(
            imds.credentials(NOW).expect("first").access_key_id,
            "ASIA_imds-tok-1"
        );
        assert_eq!(
            imds.credentials(NOW).expect("second").access_key_id,
            "ASIA_imds-tok-1"
        );
        assert_eq!(token_puts.load(Ordering::SeqCst), 1);
        *reject_next.lock().expect("reject mutex") = true;
        assert_eq!(
            imds.credentials(NOW).expect("third").access_key_id,
            "ASIA_imds-tok-2"
        );
        assert_eq!(token_puts.load(Ordering::SeqCst), 2);

        let disabled = ImdsS3CredentialProvider::with_env(env_of(&[
            ("AWS_EC2_METADATA_SERVICE_ENDPOINT", server.url.as_str()),
            ("AWS_EC2_METADATA_DISABLED", "true"),
        ]))
        .credentials(NOW)
        .expect_err("disabled");
        assert!(matches!(disabled, AuthError::MissingCredentials(_)));
    }

    #[test]
    fn imds_that_does_not_answer_reports_missing_credentials() {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
        let addr = listener.local_addr().expect("addr");
        drop(listener);
        let err = ImdsS3CredentialProvider::with_env(env_of(&[(
            "AWS_EC2_METADATA_SERVICE_ENDPOINT",
            &format!("http://{addr}"),
        )]))
        .credentials(NOW)
        .expect_err("refused");
        assert!(matches!(err, AuthError::MissingCredentials(_)), "{err}");
    }

    #[test]
    fn default_chain_follows_sdk_order_and_caches_until_near_expiry() {
        let ecs_calls = Arc::new(AtomicUsize::new(0));
        let ecs_bg = Arc::clone(&ecs_calls);
        let server = test_http::spawn(move |req| {
            if req.path() == "/creds" {
                let n = ecs_bg.fetch_add(1, Ordering::SeqCst) + 1;
                return MockResponse::json(serde_json::json!({
                    "AccessKeyId": format!("ASIA_ECS_{n}"),
                    "SecretAccessKey": "s",
                    "Token": "t",
                    "Expiration": "2027-01-15T09:00:00Z",
                }));
            }
            sts_response("AssumeRoleWithWebIdentity", "ASIA_WEB")
        });
        let dir = tempfile::tempdir().expect("tempdir");
        let home = dir.path().to_str().expect("utf8").to_string();
        std::fs::create_dir_all(dir.path().join(".aws")).expect("mkdir");
        std::fs::write(
            dir.path().join(".aws/config"),
            "[default]\nregion = us-west-2\n",
        )
        .expect("write config");
        let token = dir.path().join("token");
        std::fs::write(&token, "jwt").expect("write token");
        let ecs_uri = format!("{}/creds", server.url);
        let base = vec![
            ("HOME", home.as_str()),
            ("AWS_EC2_METADATA_DISABLED", "true"),
            ("AWS_ENDPOINT_URL_STS", server.url.as_str()),
            ("AWS_CONTAINER_CREDENTIALS_FULL_URI", ecs_uri.as_str()),
        ];

        let with = |extra: &[(&str, &str)]| {
            let mut pairs = base.clone();
            pairs.extend_from_slice(extra);
            default_chain(env_of(&pairs))
        };

        let env_first = with(&[
            ("AWS_ACCESS_KEY_ID", "AKID_ENV"),
            ("AWS_SECRET_ACCESS_KEY", "env-secret"),
            ("AWS_WEB_IDENTITY_TOKEN_FILE", token.to_str().expect("utf8")),
            ("AWS_ROLE_ARN", "arn:w"),
        ]);
        assert_eq!(
            env_first.credentials(NOW).expect("env").access_key_id,
            "AKID_ENV"
        );
        assert!(!env_first.may_block(NOW));

        let web_before_ecs = with(&[
            ("AWS_WEB_IDENTITY_TOKEN_FILE", token.to_str().expect("utf8")),
            ("AWS_ROLE_ARN", "arn:w"),
        ]);
        assert_eq!(
            web_before_ecs.credentials(NOW).expect("web").access_key_id,
            "ASIA_WEB"
        );

        // The default profile has only a region, so the chain reaches ECS.
        let ecs = with(&[]);
        assert!(ecs.may_block(NOW));
        assert_eq!(
            ecs.credentials(NOW).expect("ecs").access_key_id,
            "ASIA_ECS_1"
        );
        assert_eq!(
            ecs.credentials(NOW + 60).expect("cached").access_key_id,
            "ASIA_ECS_1"
        );
        assert!(!ecs.may_block(NOW + 60));
        let exp = rfc3339_secs("2027-01-15T09:00:00Z").expect("expiry");
        assert_eq!(
            ecs.credentials(exp - 200).expect("refreshed").access_key_id,
            "ASIA_ECS_2"
        );
        assert_eq!(ecs_calls.load(Ordering::SeqCst), 2);
    }

    #[test]
    fn configured_source_that_fails_stops_the_chain() {
        let server =
            test_http::spawn(|_| MockResponse::new(400, "<Error>InvalidIdentityToken</Error>"));
        let dir = tempfile::tempdir().expect("tempdir");
        let token = dir.path().join("token");
        std::fs::write(&token, "jwt").expect("write token");
        let ecs_uri = format!("{}/creds", server.url);
        let chain = default_chain(env_of(&[
            ("HOME", dir.path().to_str().expect("utf8")),
            ("AWS_ENDPOINT_URL_STS", server.url.as_str()),
            ("AWS_WEB_IDENTITY_TOKEN_FILE", token.to_str().expect("utf8")),
            ("AWS_ROLE_ARN", "arn:w"),
            ("AWS_CONTAINER_CREDENTIALS_FULL_URI", ecs_uri.as_str()),
        ]));
        let err = chain.credentials(NOW).expect_err("sts failure");
        let msg = err.to_string();
        assert!(
            msg.contains("s3-web-identity") && msg.contains("HTTP 400"),
            "{msg}"
        );
    }
}
