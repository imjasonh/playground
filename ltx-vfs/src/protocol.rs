//! HTTP protocol between `ltx-vfs` clients, edge forwarders, and the node that
//! holds a branch's writer lease.
//!
//! A client sends `POST /v1/query` with a JSON [`QueryRequest`]. The node
//! answers with a JSON [`QueryResponse`], or with a JSON [`ErrorResponse`] and
//! the status that [`ErrorCode::http_status`] returns.
//!
//! Every response carries [`TXID_HEADER`], the branch's transaction ID after
//! the query. A client that sends the highest value it has seen back in
//! [`MIN_TXID_HEADER`] reads its own writes: a node whose copy of the branch is
//! older refreshes it, and answers [`ErrorCode::StaleRead`] if it still can't
//! reach that transaction.
//!
//! A node that forwards a query adds its ID to [`FORWARDED_HEADER`] and
//! refuses a query that already names it, so a stale lease can't make two
//! nodes forward to each other forever. Every hop passes [`TRACEPARENT_HEADER`]
//! on as a child of the span it received (see [`TraceContext`]).

use crate::engine::EngineError;
use crate::engine::QueryResult;
use crate::engine::SqlValue;
use crate::sequencer::SequencerError;
use crate::store::StoreError;
use serde::Deserialize;
use serde::Serialize;
use std::fmt;

/// Path of the query endpoint.
pub const QUERY_PATH: &str = "/v1/query";

/// Request header with the lowest transaction ID the answer must reflect.
pub const MIN_TXID_HEADER: &str = "x-ltx-min-txid";

/// Response header with the branch's transaction ID after the query.
pub const TXID_HEADER: &str = "x-ltx-txid";

/// Request header listing, comma-separated, the IDs of the nodes that
/// forwarded the query.
pub const FORWARDED_HEADER: &str = "x-ltx-forwarded-by";

/// W3C Trace Context header.
pub const TRACEPARENT_HEADER: &str = "traceparent";

/// Body of `POST /v1/query`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct QueryRequest {
    /// One or more SQL statements. The response holds the rows of the last one.
    pub sql: String,
    /// Branch to run on. A missing branch means `main`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub branch: Option<String>,
    /// A key that the client generates for one logical request and sends again with each
    /// retry of it. A write with a key applies once: a retry of it within 24 hours returns
    /// the first response, with the same `txid`. See
    /// [`LtxDatabase::execute_standalone_keyed_async`](crate::engine::LtxDatabase::execute_standalone_keyed_async).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub idempotency_key: Option<String>,
}

impl QueryRequest {
    /// Returns the branch the query runs on.
    pub fn branch(&self) -> &str {
        self.branch.as_deref().unwrap_or("main")
    }
}

/// Body of a successful response.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct QueryResponse {
    pub columns: Vec<String>,
    pub rows: Vec<Vec<WireValue>>,
    pub changes: u64,
    pub txid: u64,
    pub branch: String,
}

impl From<QueryResult> for QueryResponse {
    fn from(r: QueryResult) -> Self {
        Self {
            columns: r.columns,
            rows: r
                .rows
                .into_iter()
                .map(|row| row.into_iter().map(WireValue).collect())
                .collect(),
            changes: r.changes,
            txid: r.tip_txid,
            branch: r.active_branch,
        }
    }
}

/// Why a query failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ErrorCode {
    /// The request isn't valid JSON, or the SQL doesn't compile.
    BadRequest,
    /// The branch doesn't exist.
    NotFound,
    /// The node couldn't reach the transaction in [`MIN_TXID_HEADER`]. Retry.
    StaleRead,
    /// Another node holds the lease and the query can't be forwarded. Retry.
    NotLeader,
    /// A forwarding loop: the query already passed through this node.
    LoopDetected,
    /// A concurrent commit won. Retry.
    Conflict,
    /// The object store failed. Retry.
    Unavailable,
    Internal,
}

impl ErrorCode {
    /// Returns the HTTP status that carries this error.
    pub fn http_status(self) -> u16 {
        match self {
            Self::BadRequest => 400,
            Self::NotFound => 404,
            Self::Conflict => 409,
            Self::StaleRead | Self::NotLeader | Self::Unavailable => 503,
            Self::LoopDetected => 508,
            Self::Internal => 500,
        }
    }

    /// Reports whether the client can send the same request again.
    pub fn is_retryable(self) -> bool {
        matches!(
            self,
            Self::StaleRead | Self::NotLeader | Self::Conflict | Self::Unavailable
        )
    }

    /// Returns the code that reports `err` to a client, the same on every
    /// runtime.
    ///
    /// A failure that sending the request again can fix is retryable: another
    /// node holding or taking the lease (`not_leader`, so the client
    /// re-routes), a lost race (`conflict`), or an object store or I/O
    /// failure (`unavailable`). A deploy whose schemas conflict is
    /// `bad_request`, because it fails the same way until someone changes a
    /// branch.
    pub fn for_engine_error(err: &EngineError) -> Self {
        // SQLite's primary result codes, from the low byte of an extended code.
        const SQLITE_INTERNAL: i32 = 2;
        const SQLITE_BUSY: i32 = 5;
        const SQLITE_LOCKED: i32 = 6;
        const SQLITE_IOERR: i32 = 10;
        const SQLITE_CORRUPT: i32 = 11;
        const SQLITE_CANTOPEN: i32 = 14;
        const SQLITE_PROTOCOL: i32 = 15;
        const SQLITE_NOTADB: i32 = 26;
        match err {
            // A commit that the VFS couldn't finish, for example because
            // another node holds the lease, fails SQLite's sync with
            // SQLITE_BUSY.
            EngineError::Sqlite { code, .. } => match code & 0xff {
                SQLITE_BUSY | SQLITE_LOCKED => Self::Conflict,
                SQLITE_IOERR | SQLITE_CANTOPEN | SQLITE_PROTOCOL => Self::Unavailable,
                SQLITE_CORRUPT | SQLITE_NOTADB | SQLITE_INTERNAL => Self::Internal,
                _ => Self::BadRequest,
            },
            EngineError::Sequencer(e) => match e {
                SequencerError::Store(StoreError::Transient(_)) => Self::Unavailable,
                SequencerError::Store(StoreError::Permanent(_))
                | SequencerError::Ltx(_)
                | SequencerError::CorruptMetadata(_)
                | SequencerError::PageSizeMismatch { .. } => Self::Internal,
                SequencerError::InvalidBranch(_)
                | SequencerError::BranchAlreadyExists(_)
                | SequencerError::ProtectedBranch(_) => Self::BadRequest,
                SequencerError::BranchNotFound(_) => Self::NotFound,
                SequencerError::LeaseHeldByOther { .. } | SequencerError::Fenced { .. } => {
                    Self::NotLeader
                }
                SequencerError::CasConflict(_) | SequencerError::GcRaceDetected(_) => {
                    Self::Conflict
                }
            },
            EngineError::SchemaConflict(_) | EngineError::InvalidArgument(_) => Self::BadRequest,
            EngineError::StaleRead { .. } => Self::StaleRead,
        }
    }
}

/// Body of a failed response.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ErrorResponse {
    pub code: ErrorCode,
    pub message: String,
}

/// Parses a [`MIN_TXID_HEADER`] value. A missing or empty header means 0.
pub fn parse_min_txid(value: Option<&str>) -> Result<u64, String> {
    match value.map(str::trim) {
        None | Some("") => Ok(0),
        Some(v) => v
            .parse()
            .map_err(|_| format!("{MIN_TXID_HEADER} isn't a transaction ID: {v:?}")),
    }
}

/// Reports whether `node_id` appears in a [`FORWARDED_HEADER`] value.
pub fn forwarded_through(value: Option<&str>, node_id: &str) -> bool {
    value.is_some_and(|v| v.split(',').any(|hop| hop.trim() == node_id))
}

/// Returns the [`FORWARDED_HEADER`] value after `node_id` forwards the query.
pub fn add_forwarding_hop(value: Option<&str>, node_id: &str) -> String {
    match value.map(str::trim) {
        None | Some("") => node_id.to_string(),
        Some(v) => format!("{v},{node_id}"),
    }
}

/// A SQL value in JSON.
///
/// JSON numbers can't hold every SQLite value exactly, so some values are
/// objects with one member:
///
/// | SQLite value | JSON |
/// | --- | --- |
/// | `NULL` | `null` |
/// | integer in ±(2^53 − 1) | number without a fraction or exponent |
/// | other integer | `{"$int": "<decimal>"}` |
/// | finite real | number with a fraction or exponent |
/// | infinite or NaN real | `{"$real": "inf"}`, `{"$real": "-inf"}`, or `{"$real": "nan"}` |
/// | text | string |
/// | blob | `{"$hex": "<lowercase hex>"}` |
#[derive(Debug, Clone, PartialEq)]
pub struct WireValue(pub SqlValue);

/// Largest integer that a JavaScript `number` holds exactly.
pub const MAX_SAFE_INTEGER: i64 = (1 << 53) - 1;

impl Serialize for WireValue {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let tagged = |s: S, tag: &str, value: &str| {
            let mut m = s.serialize_map(Some(1))?;
            m.serialize_entry(tag, value)?;
            m.end()
        };
        match &self.0 {
            SqlValue::Null => s.serialize_unit(),
            SqlValue::Integer(v) if v.unsigned_abs() <= MAX_SAFE_INTEGER as u64 => {
                s.serialize_i64(*v)
            }
            SqlValue::Integer(v) => tagged(s, "$int", &v.to_string()),
            SqlValue::Real(v) if v.is_nan() => tagged(s, "$real", "nan"),
            SqlValue::Real(v) if v.is_infinite() && *v > 0.0 => tagged(s, "$real", "inf"),
            SqlValue::Real(v) if v.is_infinite() => tagged(s, "$real", "-inf"),
            SqlValue::Real(v) => s.serialize_f64(*v),
            SqlValue::Text(v) => s.serialize_str(v),
            SqlValue::Blob(v) => tagged(s, "$hex", &encode_hex(v)),
        }
    }
}

impl<'de> Deserialize<'de> for WireValue {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        use serde::de::Error;
        let value = serde_json::Value::deserialize(d)?;
        let sql = match value {
            serde_json::Value::Null => SqlValue::Null,
            serde_json::Value::Bool(b) => SqlValue::Integer(i64::from(b)),
            serde_json::Value::Number(n) => match n.as_i64() {
                Some(i) => SqlValue::Integer(i),
                None => SqlValue::Real(
                    n.as_f64()
                        .ok_or_else(|| D::Error::custom("number out of range"))?,
                ),
            },
            serde_json::Value::String(t) => SqlValue::Text(t),
            serde_json::Value::Object(m) if m.len() == 1 => {
                let (tag, v) = m.into_iter().next().expect("one member");
                let v = v
                    .as_str()
                    .ok_or_else(|| D::Error::custom(format!("{tag} must be a string")))?;
                match tag.as_str() {
                    "$int" => SqlValue::Integer(v.parse().map_err(D::Error::custom)?),
                    "$real" => SqlValue::Real(match v {
                        "inf" => f64::INFINITY,
                        "-inf" => f64::NEG_INFINITY,
                        "nan" => f64::NAN,
                        _ => return Err(D::Error::custom(format!("bad $real {v:?}"))),
                    }),
                    "$hex" => SqlValue::Blob(decode_hex(v).map_err(D::Error::custom)?),
                    _ => return Err(D::Error::custom(format!("unknown value tag {tag}"))),
                }
            }
            other => return Err(D::Error::custom(format!("not a SQL value: {other}"))),
        };
        Ok(Self(sql))
    }
}

fn encode_hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        out.push(DIGITS[usize::from(b >> 4)] as char);
        out.push(DIGITS[usize::from(b & 0xf)] as char);
    }
    out
}

fn decode_hex(s: &str) -> Result<Vec<u8>, String> {
    let digit = |b: u8| match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(format!("bad hex digit {:?}", char::from(b))),
    };
    let bytes = s.as_bytes();
    if !bytes.len().is_multiple_of(2) {
        return Err("hex has an odd number of digits".to_string());
    }
    bytes
        .as_chunks::<2>()
        .0
        .iter()
        .map(|[hi, lo]| Ok(digit(*hi)? << 4 | digit(*lo)?))
        .collect()
}

/// A W3C Trace Context `traceparent` value, version `00`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TraceContext {
    pub trace_id: [u8; 16],
    pub span_id: [u8; 8],
    pub sampled: bool,
}

impl TraceContext {
    /// Starts a trace whose IDs come from `random`, which must return 24 bytes
    /// that aren't all zero in either ID.
    pub fn new_root(random: [u8; 24]) -> Self {
        let mut trace_id = [0; 16];
        let mut span_id = [0; 8];
        trace_id.copy_from_slice(&random[..16]);
        span_id.copy_from_slice(&random[16..]);
        Self {
            trace_id,
            span_id,
            sampled: true,
        }
    }

    /// Returns a span in the same trace whose parent is `self`.
    pub fn child(&self, span_id: [u8; 8]) -> Self {
        Self { span_id, ..*self }
    }

    /// Parses a `traceparent` header. Returns `None` for a value that the
    /// specification says to ignore.
    pub fn parse(value: &str) -> Option<Self> {
        let mut parts = value.trim().split('-');
        let version = parts.next()?;
        let trace = parts.next()?;
        let span = parts.next()?;
        let flags = parts.next()?;
        if version.len() != 2 || version == "ff" || u8::from_str_radix(version, 16).is_err() {
            return None;
        }
        // Version 00 has exactly four fields; later versions may add more.
        if version == "00" && parts.next().is_some() {
            return None;
        }
        let lower = |s: &str| {
            s.bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        };
        if trace.len() != 32 || span.len() != 16 || flags.len() != 2 {
            return None;
        }
        if !lower(trace) || !lower(span) || !lower(flags) {
            return None;
        }
        let trace_id: [u8; 16] = decode_hex(trace).ok()?.try_into().ok()?;
        let span_id: [u8; 8] = decode_hex(span).ok()?.try_into().ok()?;
        if trace_id == [0; 16] || span_id == [0; 8] {
            return None;
        }
        let flags = u8::from_str_radix(flags, 16).ok()?;
        Some(Self {
            trace_id,
            span_id,
            sampled: flags & 1 == 1,
        })
    }

    /// Returns the trace ID as 32 lowercase hex digits.
    pub fn trace_id_hex(&self) -> String {
        encode_hex(&self.trace_id)
    }

    /// Returns the span ID as 16 lowercase hex digits.
    pub fn span_id_hex(&self) -> String {
        encode_hex(&self.span_id)
    }
}

impl fmt::Display for TraceContext {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "00-{}-{}-{:02x}",
            self.trace_id_hex(),
            self.span_id_hex(),
            u8::from(self.sampled)
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn round_trip(v: SqlValue) -> (String, SqlValue) {
        let json = serde_json::to_string(&WireValue(v)).unwrap();
        let back: WireValue = serde_json::from_str(&json).unwrap();
        (json, back.0)
    }

    #[test]
    fn wire_values_round_trip_and_keep_javascript_numbers_exact() {
        let cases = [
            (SqlValue::Null, "null"),
            (SqlValue::Integer(42), "42"),
            (SqlValue::Integer(MAX_SAFE_INTEGER), "9007199254740991"),
            (
                SqlValue::Integer(MAX_SAFE_INTEGER + 1),
                r#"{"$int":"9007199254740992"}"#,
            ),
            (
                SqlValue::Integer(i64::MIN),
                r#"{"$int":"-9223372036854775808"}"#,
            ),
            (SqlValue::Real(1.5), "1.5"),
            (SqlValue::Real(2.0), "2.0"),
            (SqlValue::Real(f64::INFINITY), r#"{"$real":"inf"}"#),
            (SqlValue::Text("héllo".to_string()), r#""héllo""#),
            (SqlValue::Blob(vec![0, 0xab, 0xff]), r#"{"$hex":"00abff"}"#),
        ];
        for (value, want) in cases {
            let (json, back) = round_trip(value.clone());
            assert_eq!(json, want);
            assert_eq!(back, value);
        }
        let (json, back) = round_trip(SqlValue::Real(f64::NAN));
        assert_eq!(json, r#"{"$real":"nan"}"#);
        assert!(matches!(back, SqlValue::Real(v) if v.is_nan()));
    }

    #[test]
    fn wire_values_reject_unknown_tags() {
        for bad in [
            r#"{"$big":"1"}"#,
            r#"{"$hex":"abc"}"#,
            r#"[1]"#,
            r#"{"$int":1}"#,
        ] {
            assert!(serde_json::from_str::<WireValue>(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn query_request_defaults_to_main() {
        let req: QueryRequest = serde_json::from_str(r#"{"sql":"SELECT 1"}"#).unwrap();
        assert_eq!(req.branch(), "main");
        assert_eq!(
            serde_json::to_string(&req).unwrap(),
            r#"{"sql":"SELECT 1"}"#
        );
    }

    #[test]
    fn min_txid_and_forwarding_headers() {
        assert_eq!(parse_min_txid(None), Ok(0));
        assert_eq!(parse_min_txid(Some(" 17 ")), Ok(17));
        assert!(parse_min_txid(Some("-1")).is_err());

        let hops = add_forwarding_hop(None, "edge-1");
        let hops = add_forwarding_hop(Some(&hops), "node-a");
        assert_eq!(hops, "edge-1,node-a");
        assert!(forwarded_through(Some(&hops), "node-a"));
        assert!(!forwarded_through(Some(&hops), "node"));
        assert!(!forwarded_through(None, "node-a"));
    }

    #[test]
    fn error_codes_map_to_statuses() {
        let body = ErrorResponse {
            code: ErrorCode::StaleRead,
            message: "behind".to_string(),
        };
        let json = serde_json::to_string(&body).unwrap();
        assert_eq!(json, r#"{"code":"stale_read","message":"behind"}"#);
        assert_eq!(ErrorCode::StaleRead.http_status(), 503);
        assert!(ErrorCode::StaleRead.is_retryable());
        assert!(!ErrorCode::BadRequest.is_retryable());
    }

    #[test]
    fn every_engine_error_has_one_code() {
        let sqlite = |code| EngineError::Sqlite {
            code,
            message: String::new(),
        };
        let seq = EngineError::Sequencer;
        let s = String::new;
        let cases = [
            (sqlite(1), ErrorCode::BadRequest),
            (sqlite(19 | (8 << 8)), ErrorCode::BadRequest),
            (sqlite(5), ErrorCode::Conflict),
            (sqlite(6), ErrorCode::Conflict),
            (sqlite(10 | (12 << 8)), ErrorCode::Unavailable),
            (sqlite(14), ErrorCode::Unavailable),
            (sqlite(15), ErrorCode::Unavailable),
            (sqlite(2), ErrorCode::Internal),
            (sqlite(11), ErrorCode::Internal),
            (sqlite(26), ErrorCode::Internal),
            (
                seq(SequencerError::Store(StoreError::Transient(s()))),
                ErrorCode::Unavailable,
            ),
            (
                seq(SequencerError::Store(StoreError::Permanent(s()))),
                ErrorCode::Internal,
            ),
            (
                seq(SequencerError::Ltx(crate::ltx::LtxError::InvalidPageSize(
                    3,
                ))),
                ErrorCode::Internal,
            ),
            (
                seq(SequencerError::InvalidBranch(s())),
                ErrorCode::BadRequest,
            ),
            (
                seq(SequencerError::BranchNotFound(s())),
                ErrorCode::NotFound,
            ),
            (
                seq(SequencerError::BranchAlreadyExists(s())),
                ErrorCode::BadRequest,
            ),
            (
                seq(SequencerError::ProtectedBranch(s())),
                ErrorCode::BadRequest,
            ),
            (
                seq(SequencerError::LeaseHeldByOther {
                    branch: s(),
                    holder: s(),
                    epoch: 1,
                    expires_at_ms: 1,
                }),
                ErrorCode::NotLeader,
            ),
            (
                seq(SequencerError::Fenced {
                    branch: s(),
                    local_epoch: 1,
                    remote_epoch: 2,
                }),
                ErrorCode::NotLeader,
            ),
            (seq(SequencerError::CasConflict(s())), ErrorCode::Conflict),
            (
                seq(SequencerError::GcRaceDetected(s())),
                ErrorCode::Conflict,
            ),
            (
                seq(SequencerError::CorruptMetadata(s())),
                ErrorCode::Internal,
            ),
            (
                seq(SequencerError::PageSizeMismatch {
                    manifest: 4096,
                    configured: 8192,
                }),
                ErrorCode::Internal,
            ),
            (EngineError::SchemaConflict(s()), ErrorCode::BadRequest),
            (
                EngineError::StaleRead {
                    required_txid: 2,
                    actual_txid: 1,
                },
                ErrorCode::StaleRead,
            ),
            (EngineError::InvalidArgument(s()), ErrorCode::BadRequest),
        ];

        // Fails to compile when a variant is added, until the table covers it.
        fn variant(e: &EngineError) -> &'static str {
            match e {
                EngineError::Sqlite { .. } => "Sqlite",
                EngineError::Sequencer(s) => match s {
                    SequencerError::Store(_) => "Store",
                    SequencerError::Ltx(_) => "Ltx",
                    SequencerError::InvalidBranch(_) => "InvalidBranch",
                    SequencerError::BranchNotFound(_) => "BranchNotFound",
                    SequencerError::BranchAlreadyExists(_) => "BranchAlreadyExists",
                    SequencerError::ProtectedBranch(_) => "ProtectedBranch",
                    SequencerError::LeaseHeldByOther { .. } => "LeaseHeldByOther",
                    SequencerError::Fenced { .. } => "Fenced",
                    SequencerError::CasConflict(_) => "CasConflict",
                    SequencerError::GcRaceDetected(_) => "GcRaceDetected",
                    SequencerError::CorruptMetadata(_) => "CorruptMetadata",
                    SequencerError::PageSizeMismatch { .. } => "PageSizeMismatch",
                },
                EngineError::SchemaConflict(_) => "SchemaConflict",
                EngineError::StaleRead { .. } => "StaleRead",
                EngineError::InvalidArgument(_) => "InvalidArgument",
            }
        }
        let covered: std::collections::BTreeSet<_> =
            cases.iter().map(|(e, _)| variant(e)).collect();
        assert_eq!(covered.len(), 16, "{covered:?}");

        for (err, want) in &cases {
            assert_eq!(ErrorCode::for_engine_error(err), *want, "{err:?}");
        }
    }

    #[test]
    fn traceparent_parses_formats_and_rejects_invalid_values() {
        let header = "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01";
        let tc = TraceContext::parse(header).unwrap();
        assert!(tc.sampled);
        assert_eq!(tc.to_string(), header);
        let child = tc.child([1, 2, 3, 4, 5, 6, 7, 8]);
        assert_eq!(
            child.to_string(),
            "00-4bf92f3577b34da6a3ce929d0e0e4736-0102030405060708-01"
        );

        for bad in [
            "",
            "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7",
            "ff-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01",
            "00-00000000000000000000000000000000-00f067aa0ba902b7-01",
            "00-4bf92f3577b34da6a3ce929d0e0e4736-0000000000000000-01",
            "00-4BF92F3577B34DA6A3CE929D0E0E4736-00f067aa0ba902b7-01",
            "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-extra",
        ] {
            assert_eq!(TraceContext::parse(bad), None, "{bad:?}");
        }
        // A later version may append fields.
        assert!(
            TraceContext::parse("01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-00-x")
                .is_some_and(|t| !t.sampled)
        );
    }
}
