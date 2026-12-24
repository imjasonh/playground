//! A simulated S3-compatible bucket for tests that run under
//! [uatu](https://github.com/imjasonh/playground/tree/main/uatu).
//!
//! [`SimS3`] keeps its objects in memory and answers the way Amazon S3
//! does: `412 PreconditionFailed` on a precondition mismatch, `404
//! NoSuchKey` for `If-Match` on a missing key, `409
//! ConditionalRequestConflict` for a conditional write that races another
//! one in flight, a strongly consistent `ListObjectsV2`, and `DeleteObjects`
//! with a result for each key.
//!
//! Every fault is a draw from the uatu Rust SDK (`uatu-sdk`), so the model
//! runs inside the guest next to the code under test. Under `uatu exec`,
//! uatu records each draw and shrinks a failing run toward no faults.
//! Elsewhere, the draws come from the SDK's seeded generator. A
//! [`FaultConfig::none`] model draws nothing.
//!
//! A mutation can be parked: the call returns [`S3Error::Timeout`] and the
//! mutation lands at the start of a later call, or never. Its conditional
//! headers are evaluated when it lands, not when it was sent.

use std::collections::BTreeMap;

/// The most keys that one `ListObjectsV2` page or one `DeleteObjects`
/// request holds.
pub const MAX_KEYS: usize = 1000;

const TOKEN_PREFIX: &str = "uatu-s3:";

/// An error from a simulated S3 call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum S3Error {
    /// `304 Not Modified`: a `GetObject` whose `If-None-Match` matched.
    NotModified,
    /// `400 InvalidArgument`: a continuation token that this bucket didn't
    /// return.
    InvalidArgument,
    /// `400 MalformedXML`: a `DeleteObjects` request with no keys or more
    /// than [`MAX_KEYS`].
    MalformedXml,
    /// `404 NoSuchKey`: the key doesn't exist, including `If-Match` on a
    /// missing key.
    NoSuchKey,
    /// `409 ConditionalRequestConflict`: a conditional write raced another
    /// conditional write to the same key that is still in flight.
    ConditionalRequestConflict,
    /// `412 PreconditionFailed`: `If-Match` or `If-None-Match` didn't hold.
    PreconditionFailed,
    /// `500 InternalError`, before anything changed.
    InternalError,
    /// `503 SlowDown`, before anything changed.
    SlowDown,
    /// The client gave up waiting. The request may have committed, may
    /// commit later, or may never commit.
    Timeout,
}

impl S3Error {
    /// The HTTP status, or `None` for a client-side timeout.
    pub fn status(self) -> Option<u16> {
        match self {
            Self::NotModified => Some(304),
            Self::InvalidArgument | Self::MalformedXml => Some(400),
            Self::NoSuchKey => Some(404),
            Self::ConditionalRequestConflict => Some(409),
            Self::PreconditionFailed => Some(412),
            Self::InternalError => Some(500),
            Self::SlowDown => Some(503),
            Self::Timeout => None,
        }
    }

    /// The S3 error code, or `None` for a client-side timeout.
    pub fn code(self) -> Option<&'static str> {
        match self {
            Self::NotModified => Some("NotModified"),
            Self::InvalidArgument => Some("InvalidArgument"),
            Self::MalformedXml => Some("MalformedXML"),
            Self::NoSuchKey => Some("NoSuchKey"),
            Self::ConditionalRequestConflict => Some("ConditionalRequestConflict"),
            Self::PreconditionFailed => Some("PreconditionFailed"),
            Self::InternalError => Some("InternalError"),
            Self::SlowDown => Some("SlowDown"),
            Self::Timeout => None,
        }
    }

    /// Reports whether retrying the same request can succeed.
    pub fn is_retryable(self) -> bool {
        matches!(
            self,
            Self::ConditionalRequestConflict | Self::InternalError | Self::SlowDown | Self::Timeout
        )
    }
}

impl std::fmt::Display for S3Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match (self.status(), self.code()) {
            (Some(status), Some(code)) => write!(f, "{status} {code}"),
            _ => f.write_str("client timeout"),
        }
    }
}

impl std::error::Error for S3Error {}

/// Fault probabilities, per 1000 calls.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FaultConfig {
    /// A call fails with `500 InternalError` or `503 SlowDown` before it
    /// changes anything.
    pub transient_permille: u32,
    /// A `PutObject` or `DeleteObject` commits, and then the response is
    /// lost: the call returns [`S3Error::Timeout`].
    pub response_lost_permille: u32,
    /// A `PutObject` or `DeleteObject` is abandoned: the call returns
    /// [`S3Error::Timeout`] and the mutation is parked.
    pub abandon_permille: u32,
    /// A `PutObject` or `DeleteObject` is retried by the client: attempt 1
    /// is parked, and attempt 2 runs now and returns its answer.
    pub retry_permille: u32,
    /// One key in a `DeleteObjects` request fails with `InternalError`
    /// while the others go ahead.
    pub key_error_permille: u32,
    /// A parked mutation never lands.
    pub drop_permille: u32,
    /// Inclusive `(min, max)` number of later calls a parked mutation
    /// waits before it lands or is dropped. 0 lands it at the start of the
    /// next call.
    pub land_delay_calls: (u32, u32),
}

impl Default for FaultConfig {
    fn default() -> Self {
        Self {
            transient_permille: 20,
            response_lost_permille: 10,
            abandon_permille: 10,
            retry_permille: 10,
            key_error_permille: 10,
            drop_permille: 250,
            land_delay_calls: (0, 8),
        }
    }
}

impl FaultConfig {
    /// No faults. A model with this config draws nothing.
    pub fn none() -> Self {
        Self {
            transient_permille: 0,
            response_lost_permille: 0,
            abandon_permille: 0,
            retry_permille: 0,
            key_error_permille: 0,
            drop_permille: 0,
            land_delay_calls: (0, 0),
        }
    }
}

/// The conditional header of a `PutObject`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PutCondition {
    /// No conditional header.
    None,
    /// `If-None-Match: *`: write only when the key doesn't exist.
    IfNoneMatchStar,
    /// `If-Match: <etag>`: write only when the key exists with this ETag.
    IfMatch(String),
}

/// The conditional header of a `GetObject`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GetCondition {
    /// `If-Match: <etag>`: `412` unless the object has this ETag.
    IfMatch(String),
    /// `If-None-Match: <etag>`: `304` when the object has this ETag.
    IfNoneMatch(String),
}

/// An object's metadata, as `HeadObject` and `ListObjectsV2` return it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectMeta {
    pub key: String,
    /// A quoted ETag, such as `"0f1e2d3c4b5a6978"`.
    pub etag: String,
    pub size: u64,
    pub last_modified_ms: i64,
}

/// A `GetObject` response.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Object {
    pub meta: ObjectMeta,
    pub body: Vec<u8>,
}

/// A `ListObjectsV2` request.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ListRequest {
    pub prefix: String,
    pub start_after: Option<String>,
    /// The most keys to return; `None` means [`MAX_KEYS`], and larger values
    /// are capped at it.
    pub max_keys: Option<usize>,
    pub continuation_token: Option<String>,
}

/// A `ListObjectsV2` response.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ListOutput {
    pub contents: Vec<ObjectMeta>,
    pub is_truncated: bool,
    pub next_continuation_token: Option<String>,
}

/// One key's result in a `DeleteObjects` response.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeleteResult {
    Deleted { key: String },
    Error { key: String, error: S3Error },
}

/// Counters of calls and faults.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Stats {
    pub calls: u64,
    pub transient_faults: u64,
    /// Keys that failed inside a `DeleteObjects` call that succeeded.
    pub key_errors: u64,
    pub responses_lost: u64,
    pub abandoned: u64,
    pub retried: u64,
    pub conflicts: u64,
    /// Parked mutations that landed and changed the bucket.
    pub late_landed: u64,
    /// Parked mutations whose precondition failed when they landed.
    pub late_rejected: u64,
    /// Parked mutations that never landed.
    pub dropped: u64,
    /// Parked `PutObject`s that landed on a key that was deleted while they
    /// were parked, bringing it back.
    pub resurrected: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Mutation {
    Put { body: Vec<u8>, cond: PutCondition },
    Delete { if_match: Option<String> },
}

impl Mutation {
    fn is_conditional(&self) -> bool {
        match self {
            Self::Put { cond, .. } => *cond != PutCondition::None,
            Self::Delete { if_match } => if_match.is_some(),
        }
    }
}

/// A mutation that was sent but hasn't landed.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Parked {
    seq: u64,
    due: u64,
    lands: bool,
    key: String,
    mutation: Mutation,
    deleted_while_parked: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Stored {
    body: Vec<u8>,
    etag: String,
    last_modified_ms: i64,
}

/// An in-memory S3 bucket with faults.
///
/// Each call starts by landing the parked mutations that are due, then
/// answers from the bucket's state. State lives in a `BTreeMap`, so listing
/// order and every answer are deterministic.
#[derive(Debug, Clone)]
pub struct SimS3 {
    pub faults: FaultConfig,
    /// The time, in milliseconds, that writes record as `LastModified`.
    pub now_ms: i64,
    pub stats: Stats,
    objects: BTreeMap<String, Stored>,
    parked: Vec<Parked>,
    tick: u64,
    next_seq: u64,
}

impl SimS3 {
    pub fn new(faults: FaultConfig) -> Self {
        Self {
            faults,
            now_ms: 0,
            stats: Stats::default(),
            objects: BTreeMap::new(),
            parked: Vec::new(),
            tick: 0,
            next_seq: 0,
        }
    }

    /// `PutObject`. Returns the new ETag.
    pub fn put_object(
        &mut self,
        key: &str,
        body: &[u8],
        cond: PutCondition,
    ) -> Result<String, S3Error> {
        let mutation = Mutation::Put {
            body: body.to_vec(),
            cond,
        };
        match self.mutate(key, mutation)? {
            Some(etag) => Ok(etag),
            None => unreachable!("a put always returns an ETag"),
        }
    }

    /// `DeleteObject`, with an optional `If-Match`, where `*` matches any
    /// ETag. Deleting a missing key without `If-Match` succeeds.
    pub fn delete_object(&mut self, key: &str, if_match: Option<&str>) -> Result<(), S3Error> {
        let mutation = Mutation::Delete {
            if_match: if_match.map(str::to_string),
        };
        self.mutate(key, mutation).map(|_| ())
    }

    /// `GetObject`, with an optional conditional header.
    pub fn get_object(
        &mut self,
        key: &str,
        cond: Option<&GetCondition>,
    ) -> Result<Object, S3Error> {
        self.begin_call()?;
        let stored = self.objects.get(key).ok_or(S3Error::NoSuchKey)?;
        match cond {
            Some(GetCondition::IfMatch(etag)) if !etag_eq(etag, &stored.etag) => {
                return Err(S3Error::PreconditionFailed);
            }
            Some(GetCondition::IfNoneMatch(etag)) if etag_eq(etag, &stored.etag) => {
                return Err(S3Error::NotModified);
            }
            _ => {}
        }
        Ok(Object {
            meta: meta(key, stored),
            body: stored.body.clone(),
        })
    }

    /// `HeadObject`.
    pub fn head_object(&mut self, key: &str) -> Result<ObjectMeta, S3Error> {
        self.begin_call()?;
        self.objects
            .get(key)
            .map(|stored| meta(key, stored))
            .ok_or(S3Error::NoSuchKey)
    }

    /// `ListObjectsV2`, in lexicographic key order. A continuation token
    /// takes precedence over `start_after`.
    pub fn list_objects_v2(&mut self, req: &ListRequest) -> Result<ListOutput, S3Error> {
        let after = match &req.continuation_token {
            Some(token) => Some(
                token
                    .strip_prefix(TOKEN_PREFIX)
                    .ok_or(S3Error::InvalidArgument)?
                    .to_string(),
            ),
            None => req.start_after.clone(),
        };
        self.begin_call()?;
        let max_keys = req.max_keys.unwrap_or(MAX_KEYS).min(MAX_KEYS);
        let mut matching = self
            .objects
            .iter()
            .filter(|(k, _)| k.starts_with(&req.prefix))
            .filter(|(k, _)| after.as_ref().is_none_or(|a| k.as_str() > a.as_str()));
        let contents: Vec<ObjectMeta> = matching
            .by_ref()
            .take(max_keys)
            .map(|(k, stored)| meta(k, stored))
            .collect();
        let is_truncated = max_keys > 0 && matching.next().is_some();
        let next_continuation_token = match contents.last() {
            Some(last) if is_truncated => Some(format!("{TOKEN_PREFIX}{}", last.key)),
            _ => None,
        };
        Ok(ListOutput {
            contents,
            is_truncated,
            next_continuation_token,
        })
    }

    /// `DeleteObjects`. Each key gets its own result; a missing key counts
    /// as deleted. A key can fail on its own with `InternalError`
    /// ([`FaultConfig::key_error_permille`]).
    pub fn delete_objects(&mut self, keys: &[&str]) -> Result<Vec<DeleteResult>, S3Error> {
        if keys.is_empty() || keys.len() > MAX_KEYS {
            return Err(S3Error::MalformedXml);
        }
        self.begin_call()?;
        let mut results = Vec::with_capacity(keys.len());
        for &key in keys {
            if uatu::chance(self.faults.key_error_permille, 1000) {
                self.stats.key_errors += 1;
                results.push(DeleteResult::Error {
                    key: key.to_string(),
                    error: S3Error::InternalError,
                });
                continue;
            }
            self.remove(key);
            results.push(DeleteResult::Deleted {
                key: key.to_string(),
            });
        }
        Ok(results)
    }

    /// Reads a key's body without landing parked work, drawing, or counting
    /// a call, for checking properties against the bucket.
    pub fn peek(&self, key: &str) -> Option<&[u8]> {
        self.objects.get(key).map(|s| s.body.as_slice())
    }

    /// The number of parked mutations, including ones that will be dropped.
    pub fn parked(&self) -> usize {
        self.parked.len()
    }

    /// Advances one call's worth of time without a request, landing the
    /// parked mutations that are due.
    pub fn step(&mut self) {
        self.tick += 1;
        self.land_due();
    }

    /// Lands (or drops) the parked mutation that is due first, ahead of its
    /// time. Returns false when nothing is parked.
    pub fn land_next(&mut self) -> bool {
        let Some(i) = self.next_parked() else {
            return false;
        };
        let p = self.parked.remove(i);
        self.land(p);
        true
    }

    /// Lands (or drops) every parked mutation, in the order they are due.
    pub fn settle(&mut self) {
        while self.land_next() {}
    }

    fn next_parked(&self) -> Option<usize> {
        (0..self.parked.len()).min_by_key(|&i| (self.parked[i].due, self.parked[i].seq))
    }

    fn land_due(&mut self) {
        while let Some(i) = self.next_parked() {
            if self.parked[i].due > self.tick {
                break;
            }
            let p = self.parked.remove(i);
            self.land(p);
        }
    }

    fn land(&mut self, p: Parked) {
        if !p.lands {
            self.stats.dropped += 1;
            return;
        }
        let was_missing = !self.objects.contains_key(&p.key);
        let is_put = matches!(p.mutation, Mutation::Put { .. });
        match self.apply(&p.key, p.mutation) {
            Ok(_) => {
                self.stats.late_landed += 1;
                if is_put && was_missing && p.deleted_while_parked {
                    self.stats.resurrected += 1;
                }
            }
            Err(_) => self.stats.late_rejected += 1,
        }
    }

    /// Starts a call: lands due work, then maybe fails it with a transient
    /// error.
    fn begin_call(&mut self) -> Result<(), S3Error> {
        self.stats.calls += 1;
        self.step();
        if uatu::chance(self.faults.transient_permille, 1000) {
            self.stats.transient_faults += 1;
            return Err(if uatu::bool() {
                S3Error::SlowDown
            } else {
                S3Error::InternalError
            });
        }
        Ok(())
    }

    fn mutate(&mut self, key: &str, mutation: Mutation) -> Result<Option<String>, S3Error> {
        self.begin_call()?;
        if mutation.is_conditional()
            && self
                .parked
                .iter()
                .any(|p| p.lands && p.key == key && p.mutation.is_conditional())
        {
            self.stats.conflicts += 1;
            return Err(S3Error::ConditionalRequestConflict);
        }
        if uatu::chance(self.faults.abandon_permille, 1000) {
            self.stats.abandoned += 1;
            self.park(key, mutation);
            return Err(S3Error::Timeout);
        }
        if uatu::chance(self.faults.retry_permille, 1000) {
            self.stats.retried += 1;
            self.park(key, mutation.clone());
            return self.apply(key, mutation);
        }
        let out = self.apply(key, mutation)?;
        if uatu::chance(self.faults.response_lost_permille, 1000) {
            self.stats.responses_lost += 1;
            return Err(S3Error::Timeout);
        }
        Ok(out)
    }

    fn park(&mut self, key: &str, mutation: Mutation) {
        let lands = !uatu::chance(self.faults.drop_permille, 1000);
        let (lo, hi) = self.faults.land_delay_calls;
        let delay = if hi > lo { uatu::range(lo..=hi) } else { lo };
        self.next_seq += 1;
        self.parked.push(Parked {
            seq: self.next_seq,
            due: self.tick + 1 + u64::from(delay),
            lands,
            key: key.to_string(),
            mutation,
            deleted_while_parked: false,
        });
    }

    /// Evaluates a mutation's preconditions against the bucket now and
    /// applies it. A put returns its ETag.
    fn apply(&mut self, key: &str, mutation: Mutation) -> Result<Option<String>, S3Error> {
        let current = self.objects.get(key).map(|s| s.etag.as_str());
        match mutation {
            Mutation::Put { body, cond } => {
                match (&cond, current) {
                    (PutCondition::IfNoneMatchStar, Some(_)) => {
                        return Err(S3Error::PreconditionFailed)
                    }
                    (PutCondition::IfMatch(_), None) => return Err(S3Error::NoSuchKey),
                    (PutCondition::IfMatch(want), Some(have)) if !etag_eq(want, have) => {
                        return Err(S3Error::PreconditionFailed)
                    }
                    _ => {}
                }
                let etag = etag_of(&body);
                self.objects.insert(
                    key.to_string(),
                    Stored {
                        body,
                        etag: etag.clone(),
                        last_modified_ms: self.now_ms,
                    },
                );
                Ok(Some(etag))
            }
            Mutation::Delete { if_match } => {
                if let Some(want) = &if_match {
                    match current {
                        None => return Err(S3Error::NoSuchKey),
                        Some(have) if want != "*" && !etag_eq(want, have) => {
                            return Err(S3Error::PreconditionFailed)
                        }
                        Some(_) => {}
                    }
                }
                self.remove(key);
                Ok(None)
            }
        }
    }

    fn remove(&mut self, key: &str) {
        if self.objects.remove(key).is_some() {
            for p in self.parked.iter_mut().filter(|p| p.key == key) {
                p.deleted_while_parked = true;
            }
        }
    }
}

fn meta(key: &str, stored: &Stored) -> ObjectMeta {
    ObjectMeta {
        key: key.to_string(),
        etag: stored.etag.clone(),
        size: stored.body.len() as u64,
        last_modified_ms: stored.last_modified_ms,
    }
}

/// A quoted 64-bit FNV-1a hash of the body. Like S3's MD5 ETag for a
/// single-part object, identical bodies get identical ETags.
fn etag_of(body: &[u8]) -> String {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in body {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    format!("\"{h:016x}\"")
}

fn etag_eq(a: &str, b: &str) -> bool {
    a.trim_matches('"') == b.trim_matches('"')
}

#[cfg(test)]
mod tests {
    use super::*;

    // Every config here uses 0 or 1000 per mille and a fixed landing delay,
    // so no test draws.
    fn faults(f: impl FnOnce(&mut FaultConfig)) -> FaultConfig {
        let mut c = FaultConfig::none();
        f(&mut c);
        c
    }

    fn body(s3: &mut SimS3, key: &str) -> Result<Vec<u8>, S3Error> {
        s3.get_object(key, None).map(|o| o.body)
    }

    #[test]
    fn put_get_head_delete() {
        let mut s3 = SimS3::new(FaultConfig::none());
        s3.now_ms = 1000;
        let etag = s3.put_object("k", b"v1", PutCondition::None).unwrap();
        assert!(etag.starts_with('"') && etag.ends_with('"'), "{etag}");
        let obj = s3.get_object("k", None).unwrap();
        assert_eq!(obj.body, b"v1");
        assert_eq!(obj.meta.etag, etag);
        assert_eq!(obj.meta.last_modified_ms, 1000);
        assert_eq!(s3.head_object("k").unwrap(), obj.meta);

        s3.put_object("k", b"v2", PutCondition::None).unwrap();
        let etag_again = s3.put_object("k", b"v1", PutCondition::None).unwrap();
        assert_eq!(etag_again, etag, "identical bodies get identical ETags");

        s3.delete_object("k", None).unwrap();
        assert_eq!(body(&mut s3, "k"), Err(S3Error::NoSuchKey));
        assert_eq!(s3.head_object("k"), Err(S3Error::NoSuchKey));
        assert_eq!(
            s3.delete_object("k", None),
            Ok(()),
            "deleting a missing key succeeds"
        );
    }

    #[test]
    fn conditional_puts() {
        let mut s3 = SimS3::new(FaultConfig::none());
        let stale = "\"0000000000000000\"".to_string();
        assert_eq!(
            s3.put_object("k", b"x", PutCondition::IfMatch(stale.clone())),
            Err(S3Error::NoSuchKey),
            "If-Match on a missing key is 404"
        );
        let e1 = s3
            .put_object("k", b"v1", PutCondition::IfNoneMatchStar)
            .unwrap();
        assert_eq!(
            s3.put_object("k", b"v2", PutCondition::IfNoneMatchStar),
            Err(S3Error::PreconditionFailed)
        );
        assert_eq!(
            s3.put_object("k", b"v2", PutCondition::IfMatch(stale)),
            Err(S3Error::PreconditionFailed)
        );
        let unquoted = e1.trim_matches('"').to_string();
        s3.put_object("k", b"v2", PutCondition::IfMatch(unquoted))
            .unwrap();
        assert_eq!(s3.peek("k"), Some(b"v2".as_slice()));
    }

    #[test]
    fn conditional_gets() {
        let mut s3 = SimS3::new(FaultConfig::none());
        let stale = "\"0000000000000000\"".to_string();
        assert_eq!(
            s3.get_object("k", Some(&GetCondition::IfMatch(stale.clone()))),
            Err(S3Error::NoSuchKey)
        );
        let etag = s3.put_object("k", b"v", PutCondition::None).unwrap();
        assert_eq!(
            s3.get_object("k", Some(&GetCondition::IfMatch(stale.clone()))),
            Err(S3Error::PreconditionFailed)
        );
        assert_eq!(
            s3.get_object("k", Some(&GetCondition::IfNoneMatch(etag.clone()))),
            Err(S3Error::NotModified)
        );
        assert!(s3
            .get_object("k", Some(&GetCondition::IfMatch(etag)))
            .is_ok());
        assert!(s3
            .get_object("k", Some(&GetCondition::IfNoneMatch(stale)))
            .is_ok());
    }

    #[test]
    fn conditional_deletes() {
        let mut s3 = SimS3::new(FaultConfig::none());
        assert_eq!(
            s3.delete_object("k", Some("\"1\"")),
            Err(S3Error::NoSuchKey)
        );
        let etag = s3.put_object("k", b"v", PutCondition::None).unwrap();
        assert_eq!(
            s3.delete_object("k", Some("\"1\"")),
            Err(S3Error::PreconditionFailed)
        );
        s3.delete_object("k", Some(&etag)).unwrap();
        assert_eq!(s3.peek("k"), None);
    }

    #[test]
    fn list_objects_v2_pages_in_key_order() {
        let mut s3 = SimS3::new(FaultConfig::none());
        for k in ["p/c", "p/a", "q/x", "p/e", "p/b", "p/d"] {
            s3.put_object(k, k.as_bytes(), PutCondition::None).unwrap();
        }
        let keys = |out: &ListOutput| {
            out.contents
                .iter()
                .map(|m| m.key.clone())
                .collect::<Vec<_>>()
        };

        let mut req = ListRequest {
            prefix: "p/".into(),
            max_keys: Some(2),
            ..ListRequest::default()
        };
        let mut pages = Vec::new();
        loop {
            let out = s3.list_objects_v2(&req).unwrap();
            pages.push(keys(&out));
            if !out.is_truncated {
                assert_eq!(out.next_continuation_token, None);
                break;
            }
            req.continuation_token = out.next_continuation_token;
        }
        assert_eq!(pages, [vec!["p/a", "p/b"], vec!["p/c", "p/d"], vec!["p/e"]]);

        let out = s3
            .list_objects_v2(&ListRequest {
                prefix: "p/".into(),
                start_after: Some("p/b".into()),
                ..ListRequest::default()
            })
            .unwrap();
        assert_eq!(keys(&out), ["p/c", "p/d", "p/e"]);
        assert!(!out.is_truncated);

        let first = s3
            .list_objects_v2(&ListRequest {
                max_keys: Some(4),
                ..ListRequest::default()
            })
            .unwrap();
        assert_eq!(keys(&first), ["p/a", "p/b", "p/c", "p/d"]);
        let out = s3
            .list_objects_v2(&ListRequest {
                start_after: Some("a".into()),
                continuation_token: first.next_continuation_token,
                ..ListRequest::default()
            })
            .unwrap();
        assert_eq!(
            keys(&out),
            ["p/e", "q/x"],
            "the token wins over start_after"
        );

        let out = s3
            .list_objects_v2(&ListRequest {
                max_keys: Some(0),
                ..ListRequest::default()
            })
            .unwrap();
        assert!(out.contents.is_empty() && !out.is_truncated);

        let bad = ListRequest {
            continuation_token: Some("nope".into()),
            ..ListRequest::default()
        };
        assert_eq!(s3.list_objects_v2(&bad), Err(S3Error::InvalidArgument));
    }

    #[test]
    fn list_sees_every_committed_write() {
        let mut s3 = SimS3::new(FaultConfig::none());
        for i in 0..20 {
            s3.put_object(&format!("k{i:02}"), b"", PutCondition::None)
                .unwrap();
            let out = s3.list_objects_v2(&ListRequest::default()).unwrap();
            assert_eq!(out.contents.len(), i + 1);
        }
    }

    #[test]
    fn delete_objects_reports_each_key() {
        let mut s3 = SimS3::new(FaultConfig::none());
        s3.put_object("a", b"1", PutCondition::None).unwrap();
        let got = s3.delete_objects(&["a", "missing"]).unwrap();
        assert_eq!(
            got,
            [
                DeleteResult::Deleted { key: "a".into() },
                DeleteResult::Deleted {
                    key: "missing".into()
                },
            ]
        );
        assert_eq!(s3.peek("a"), None);
        assert_eq!(s3.delete_objects(&[]), Err(S3Error::MalformedXml));
        let many = vec!["k"; MAX_KEYS + 1];
        assert_eq!(s3.delete_objects(&many), Err(S3Error::MalformedXml));

        s3.put_object("b", b"2", PutCondition::None).unwrap();
        s3.faults = faults(|f| f.key_error_permille = 1000);
        let got = s3.delete_objects(&["b"]).unwrap();
        assert_eq!(
            got,
            [DeleteResult::Error {
                key: "b".into(),
                error: S3Error::InternalError
            }]
        );
        assert_eq!(s3.peek("b"), Some(b"2".as_slice()));
        assert_eq!(s3.stats.key_errors, 1);
        assert_eq!(s3.stats.transient_faults, 0);
    }

    #[test]
    fn delete_if_match_star_matches_any_etag() {
        let mut s3 = SimS3::new(FaultConfig::none());
        assert_eq!(
            s3.delete_object("k", Some("*")),
            Err(S3Error::NoSuchKey),
            "a missing key is still 404"
        );
        s3.put_object("k", b"v", PutCondition::None).unwrap();
        s3.delete_object("k", Some("*")).unwrap();
        assert_eq!(s3.peek("k"), None);
    }

    #[test]
    fn a_dropped_request_causes_no_conflict() {
        let mut s3 = SimS3::new(faults(|f| {
            f.abandon_permille = 1000;
            f.drop_permille = 1000;
            f.land_delay_calls = (8, 8);
        }));
        assert_eq!(
            s3.put_object("k", b"v1", PutCondition::IfNoneMatchStar),
            Err(S3Error::Timeout)
        );
        s3.faults = FaultConfig::none();
        s3.put_object("k", b"v2", PutCondition::IfNoneMatchStar)
            .unwrap();
        assert_eq!(s3.stats.conflicts, 0);
    }

    #[test]
    fn transient_errors_change_nothing() {
        let mut s3 = SimS3::new(faults(|f| f.transient_permille = 1000));
        let err = s3.put_object("k", b"v", PutCondition::None).unwrap_err();
        assert!(
            matches!(err, S3Error::InternalError | S3Error::SlowDown),
            "{err}"
        );
        assert!(err.is_retryable());
        assert_eq!(s3.peek("k"), None);
        assert_eq!(s3.stats.transient_faults, 1);
    }

    #[test]
    fn response_lost_after_commit() {
        let mut s3 = SimS3::new(faults(|f| f.response_lost_permille = 1000));
        assert_eq!(
            s3.put_object("k", b"v", PutCondition::None),
            Err(S3Error::Timeout)
        );
        assert_eq!(s3.peek("k"), Some(b"v".as_slice()));
        assert_eq!(s3.parked(), 0);
    }

    #[test]
    fn abandoned_put_lands_after_delete() {
        let mut s3 = SimS3::new(FaultConfig::none());
        s3.put_object("k", b"v1", PutCondition::None).unwrap();
        s3.faults = faults(|f| {
            f.abandon_permille = 1000;
            f.land_delay_calls = (1, 1);
        });
        assert_eq!(
            s3.put_object("k", b"v2", PutCondition::None),
            Err(S3Error::Timeout)
        );
        assert_eq!(s3.parked(), 1);
        assert_eq!(s3.peek("k"), Some(b"v1".as_slice()), "nothing landed yet");

        s3.faults = FaultConfig::none();
        s3.delete_object("k", None).unwrap();
        assert_eq!(s3.peek("k"), None);
        assert_eq!(
            body(&mut s3, "k").unwrap(),
            b"v2",
            "the abandoned put landed"
        );
        assert_eq!(s3.parked(), 0);
        assert_eq!(s3.stats.late_landed, 1);
        assert_eq!(s3.stats.resurrected, 1);
    }

    #[test]
    fn preconditions_are_evaluated_when_a_parked_put_lands() {
        // Sent while the key exists, so If-None-Match: * would fail now, but
        // the key is gone by the time it lands.
        let mut s3 = SimS3::new(FaultConfig::none());
        s3.put_object("k", b"v1", PutCondition::None).unwrap();
        s3.faults = faults(|f| {
            f.abandon_permille = 1000;
            f.land_delay_calls = (1, 1);
        });
        assert_eq!(
            s3.put_object("k", b"v2", PutCondition::IfNoneMatchStar),
            Err(S3Error::Timeout)
        );
        s3.faults = FaultConfig::none();
        s3.delete_object("k", None).unwrap();
        s3.step();
        assert_eq!(s3.peek("k"), Some(b"v2".as_slice()));
        assert_eq!(s3.stats.late_landed, 1);

        // Sent with a matching If-Match, but the ETag moved before it lands.
        let e2 = s3.head_object("k").unwrap().etag;
        s3.faults = faults(|f| {
            f.abandon_permille = 1000;
            f.land_delay_calls = (5, 5);
        });
        assert_eq!(
            s3.put_object("k", b"v3", PutCondition::IfMatch(e2)),
            Err(S3Error::Timeout)
        );
        s3.faults = FaultConfig::none();
        s3.put_object("k", b"v4", PutCondition::None).unwrap();
        s3.settle();
        assert_eq!(s3.peek("k"), Some(b"v4".as_slice()));
        assert_eq!(s3.stats.late_rejected, 1);
    }

    #[test]
    fn abandoned_delete_lands_later() {
        let mut s3 = SimS3::new(FaultConfig::none());
        s3.put_object("k", b"v1", PutCondition::None).unwrap();
        s3.faults = faults(|f| {
            f.abandon_permille = 1000;
            f.land_delay_calls = (3, 3);
        });
        assert_eq!(s3.delete_object("k", None), Err(S3Error::Timeout));
        s3.faults = FaultConfig::none();
        assert_eq!(body(&mut s3, "k").unwrap(), b"v1");
        assert!(s3.land_next());
        assert_eq!(s3.peek("k"), None);
        assert!(!s3.land_next());
    }

    #[test]
    fn retry_acks_attempt_two_and_attempt_one_lands_later() {
        let mut s3 = SimS3::new(faults(|f| {
            f.retry_permille = 1000;
            f.land_delay_calls = (2, 2);
        }));
        let etag = s3.put_object("k", b"v1", PutCondition::None).unwrap();
        assert_eq!(s3.head_object("k").unwrap().etag, etag);
        assert_eq!(s3.parked(), 1);

        s3.faults = FaultConfig::none();
        s3.delete_object("k", None).unwrap();
        s3.settle();
        assert_eq!(
            s3.peek("k"),
            Some(b"v1".as_slice()),
            "attempt 1 brought it back"
        );
        assert_eq!(s3.stats.retried, 1);
        assert_eq!(s3.stats.resurrected, 1);
    }

    #[test]
    fn retried_create_only_put_fails_when_attempt_one_lands() {
        let mut s3 = SimS3::new(faults(|f| {
            f.retry_permille = 1000;
            f.land_delay_calls = (0, 0);
        }));
        s3.put_object("k", b"v1", PutCondition::IfNoneMatchStar)
            .unwrap();
        s3.faults = FaultConfig::none();
        s3.step();
        assert_eq!(s3.stats.late_rejected, 1);
        assert_eq!(s3.peek("k"), Some(b"v1".as_slice()));
    }

    #[test]
    fn conditional_write_conflicts_with_one_in_flight() {
        let mut s3 = SimS3::new(faults(|f| {
            f.abandon_permille = 1000;
            f.land_delay_calls = (3, 3);
        }));
        assert_eq!(
            s3.put_object("k", b"v1", PutCondition::IfNoneMatchStar),
            Err(S3Error::Timeout)
        );
        s3.faults = FaultConfig::none();
        let err = s3
            .put_object("k", b"v2", PutCondition::IfNoneMatchStar)
            .unwrap_err();
        assert_eq!(err, S3Error::ConditionalRequestConflict);
        assert_eq!(
            (err.status(), err.code()),
            (Some(409), Some("ConditionalRequestConflict"))
        );
        assert!(err.is_retryable());
        s3.put_object("other", b"x", PutCondition::IfNoneMatchStar)
            .unwrap();
        assert_eq!(s3.stats.conflicts, 1);

        // Once the first write lands, the retry gets an ordinary 412.
        s3.settle();
        assert_eq!(
            s3.put_object("k", b"v2", PutCondition::IfNoneMatchStar),
            Err(S3Error::PreconditionFailed)
        );
    }

    #[test]
    fn dropped_mutations_never_land() {
        let mut s3 = SimS3::new(faults(|f| {
            f.abandon_permille = 1000;
            f.drop_permille = 1000;
        }));
        assert_eq!(
            s3.put_object("k", b"v", PutCondition::None),
            Err(S3Error::Timeout)
        );
        s3.faults = FaultConfig::none();
        s3.settle();
        assert_eq!(s3.peek("k"), None);
        assert_eq!(s3.stats.dropped, 1);
    }

    #[test]
    fn error_statuses_and_codes() {
        let want = [
            (S3Error::NotModified, Some(304), Some("NotModified")),
            (S3Error::InvalidArgument, Some(400), Some("InvalidArgument")),
            (S3Error::MalformedXml, Some(400), Some("MalformedXML")),
            (S3Error::NoSuchKey, Some(404), Some("NoSuchKey")),
            (
                S3Error::PreconditionFailed,
                Some(412),
                Some("PreconditionFailed"),
            ),
            (S3Error::InternalError, Some(500), Some("InternalError")),
            (S3Error::SlowDown, Some(503), Some("SlowDown")),
            (S3Error::Timeout, None, None),
        ];
        for (err, status, code) in want {
            assert_eq!((err.status(), err.code()), (status, code), "{err:?}");
        }
        assert_eq!(
            S3Error::PreconditionFailed.to_string(),
            "412 PreconditionFailed"
        );
        assert!(!S3Error::PreconditionFailed.is_retryable());
    }
}
