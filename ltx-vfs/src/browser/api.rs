//! The parts of the JavaScript API that don't touch a Web API: the
//! configuration that `Database.open` takes, how results and errors become
//! JSON, and the name and commit clock of the per-branch writer lock.

use crate::engine::EngineError;
use crate::engine::QueryResult;
use crate::protocol::ErrorCode;
use crate::protocol::ErrorResponse;
use crate::protocol::QueryResponse;
use crate::sequencer::NodeConfig;
use crate::sequencer::SequencerError;
use crate::store::StoreError;
use serde::Deserialize;

/// Default OPFS cache budget: 256 MiB.
pub const DEFAULT_OPFS_BYTES: u64 = 256 << 20;

/// The JSON part of the object passed to `Database.open`. Function members
/// (`fetch` and `sign`) are read separately.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct BrowserConfig {
    /// Base URL of the S3-compatible endpoint, such as `http://localhost:9000`.
    pub endpoint: String,
    pub bucket: String,
    /// Key prefix inside the bucket.
    #[serde(default)]
    pub prefix: String,
    pub db_id: String,
    /// Writer identity that the origin's tabs share in leases. Defaults to an
    /// ID kept in `localStorage`.
    #[serde(default)]
    pub writer_id: Option<String>,
    /// OPFS cache budget in bytes. `0` turns the OPFS cache off.
    #[serde(default = "default_opfs_bytes")]
    pub opfs_bytes: u64,
    #[serde(default)]
    pub tier1_frames: Option<usize>,
    /// In-memory Tier 2 budget in bytes.
    #[serde(default)]
    pub memory_cache_bytes: Option<usize>,
    #[serde(default)]
    pub lease_ttl_ms: Option<i64>,
}

fn default_opfs_bytes() -> u64 {
    DEFAULT_OPFS_BYTES
}

impl BrowserConfig {
    /// Parses the JSON config and checks its required members.
    pub fn parse(json: &str) -> Result<Self, String> {
        let cfg: Self = serde_json::from_str(json).map_err(|e| format!("bad config: {e}"))?;
        for (name, value) in [
            ("endpoint", &cfg.endpoint),
            ("bucket", &cfg.bucket),
            ("dbId", &cfg.db_id),
        ] {
            if value.trim().is_empty() {
                return Err(format!("bad config: {name} is empty"));
            }
        }
        if cfg.db_id.contains('/') {
            return Err("bad config: dbId can't contain '/'".to_string());
        }
        Ok(cfg)
    }

    /// Returns the engine configuration for writer `writer_id`.
    pub fn node_config(&self, writer_id: &str) -> NodeConfig {
        let defaults = NodeConfig::default();
        NodeConfig {
            node_id: writer_id.to_string(),
            db_id: self.db_id.clone(),
            tier1_frames: self.tier1_frames.unwrap_or(defaults.tier1_frames),
            tier2_bytes: self.memory_cache_bytes.unwrap_or(defaults.tier2_bytes),
            lease_ttl_ms: self.lease_ttl_ms.unwrap_or(defaults.lease_ttl_ms),
            ..defaults
        }
    }
}

/// Returns the JSON of a successful query, in the `POST /v1/query` encoding.
pub fn query_response_json(result: QueryResult) -> String {
    serde_json::to_string(&QueryResponse::from(result)).expect("QueryResponse serializes")
}

/// Classifies an engine error with the codes of the HTTP protocol.
pub fn error_response(err: &EngineError) -> ErrorResponse {
    const SQLITE_BUSY: i32 = 5;
    const SQLITE_LOCKED: i32 = 6;
    const SQLITE_IOERR: i32 = 10;
    let code = match err {
        EngineError::Sqlite { code, .. } => match code & 0xff {
            SQLITE_BUSY | SQLITE_LOCKED => ErrorCode::Conflict,
            SQLITE_IOERR => ErrorCode::Unavailable,
            _ => ErrorCode::BadRequest,
        },
        EngineError::StaleRead { .. } => ErrorCode::StaleRead,
        EngineError::SchemaConflict(_) | EngineError::InvalidArgument(_) => ErrorCode::BadRequest,
        EngineError::Sequencer(e) => match e {
            SequencerError::Store(StoreError::Transient(_)) => ErrorCode::Unavailable,
            SequencerError::Store(StoreError::Permanent(_))
            | SequencerError::Ltx(_)
            | SequencerError::CorruptMetadata(_)
            | SequencerError::PageSizeMismatch { .. } => ErrorCode::Internal,
            SequencerError::InvalidBranch(_)
            | SequencerError::BranchAlreadyExists(_)
            | SequencerError::ProtectedBranch(_) => ErrorCode::BadRequest,
            SequencerError::BranchNotFound(_) => ErrorCode::NotFound,
            SequencerError::LeaseHeldByOther { .. } => ErrorCode::NotLeader,
            SequencerError::Fenced { .. }
            | SequencerError::CasConflict(_)
            | SequencerError::GcRaceDetected(_) => ErrorCode::Conflict,
        },
    };
    ErrorResponse {
        code,
        message: err.to_string(),
    }
}

/// Returns the Web Lock name for writes to `branch` of `db_id`.
///
/// Every tab of an origin shares one writer ID, so the object-store lease
/// treats the tabs as one node, and this lock keeps two of them from
/// committing to a branch at once.
pub fn lock_name(db_id: &str, branch: &str) -> String {
    format!("ltx-vfs:{db_id}:{branch}")
}

/// Returns the time to commit at: `now_ms`, or one past the last commit time
/// recorded for this database if the clock hasn't passed it.
///
/// Segment and manifest keys hold the writer ID, the commit time, and a
/// counter that each tab starts at zero. Tabs share the writer ID, so two of
/// them must never commit at the same millisecond.
pub fn commit_time_ms(now_ms: i64, last_commit_ms: Option<i64>) -> i64 {
    last_commit_ms.map_or(now_ms, |last| now_ms.max(last.saturating_add(1)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::SqlValue;
    use crate::ltx::LtxError;

    #[test]
    fn config_parses_with_defaults_and_rejects_mistakes() {
        let cfg = BrowserConfig::parse(
            r#"{"endpoint":"http://localhost:9000","bucket":"b","dbId":"app"}"#,
        )
        .unwrap();
        assert_eq!(cfg.prefix, "");
        assert_eq!(cfg.opfs_bytes, DEFAULT_OPFS_BYTES);
        let node = cfg.node_config("browser-1");
        assert_eq!(node.node_id, "browser-1");
        assert_eq!(node.db_id, "app");
        assert_eq!(node.lease_ttl_ms, NodeConfig::default().lease_ttl_ms);

        let cfg = BrowserConfig::parse(
            r#"{"endpoint":"e","bucket":"b","dbId":"d","opfsBytes":0,"tier1Frames":8,
                "memoryCacheBytes":1024,"leaseTtlMs":9000,"writerId":"w","prefix":"p"}"#,
        )
        .unwrap();
        let node = cfg.node_config("w");
        assert_eq!((cfg.opfs_bytes, node.tier1_frames), (0, 8));
        assert_eq!((node.tier2_bytes, node.lease_ttl_ms), (1024, 9000));

        for bad in [
            r#"{"bucket":"b","dbId":"d"}"#,
            r#"{"endpoint":"e","bucket":"b","dbId":" "}"#,
            r#"{"endpoint":"e","bucket":"b","dbId":"a/b"}"#,
            r#"{"endpoint":"e","bucket":"b","dbId":"d","opfs":true}"#,
        ] {
            assert!(BrowserConfig::parse(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn query_results_use_the_wire_encoding() {
        let json = query_response_json(QueryResult {
            columns: vec!["n".to_string(), "b".to_string()],
            rows: vec![vec![SqlValue::Integer(1 << 60), SqlValue::Blob(vec![0xab])]],
            changes: 0,
            tip_txid: 4,
            active_branch: "main".to_string(),
        });
        assert_eq!(
            json,
            r#"{"columns":["n","b"],"rows":[[{"$int":"1152921504606846976"},{"$hex":"ab"}]],"changes":0,"txid":4,"branch":"main"}"#
        );
    }

    #[test]
    fn engine_errors_map_to_protocol_codes() {
        let cases = [
            (
                EngineError::Sqlite {
                    code: 1,
                    message: "syntax".to_string(),
                },
                ErrorCode::BadRequest,
            ),
            (
                EngineError::Sqlite {
                    code: 10 | (1 << 8),
                    message: "io".to_string(),
                },
                ErrorCode::Unavailable,
            ),
            (
                EngineError::StaleRead {
                    required_txid: 2,
                    actual_txid: 1,
                },
                ErrorCode::StaleRead,
            ),
            (
                SequencerError::Store(StoreError::Transient("x".to_string())).into(),
                ErrorCode::Unavailable,
            ),
            (
                SequencerError::BranchNotFound("dev".to_string()).into(),
                ErrorCode::NotFound,
            ),
            (
                SequencerError::LeaseHeldByOther {
                    branch: "main".to_string(),
                    holder: "phone".to_string(),
                    epoch: 3,
                    expires_at_ms: 9,
                }
                .into(),
                ErrorCode::NotLeader,
            ),
            (
                SequencerError::CasConflict("ref".to_string()).into(),
                ErrorCode::Conflict,
            ),
            (
                SequencerError::Ltx(LtxError::InvalidPageSize(3)).into(),
                ErrorCode::Internal,
            ),
        ];
        for (err, code) in cases {
            let resp = error_response(&err);
            assert_eq!(resp.code, code, "{err}");
            assert_eq!(resp.message, err.to_string());
        }
    }

    #[test]
    fn lock_names_and_commit_times() {
        assert_eq!(lock_name("app", "main"), "ltx-vfs:app:main");
        assert_eq!(commit_time_ms(100, None), 100);
        assert_eq!(commit_time_ms(100, Some(50)), 100);
        assert_eq!(commit_time_ms(100, Some(100)), 101);
        assert_eq!(commit_time_ms(100, Some(200)), 201);
        assert_eq!(commit_time_ms(0, Some(i64::MAX)), i64::MAX);
    }
}
