//! The `POST /v1/query` handler for a Worker isolate or a Durable Object.
//!
//! [`EdgeNode::handle`] runs a read on its own [`LtxDatabase`]. It sends a
//! write to the node that holds the branch's writer lease, or runs it itself
//! when no node holds a live lease, which takes the lease. With
//! [`WriteRoute::Sequencer`], it sends every write to one sequencer instead,
//! such as the Durable Object for the database, which then follows the lease.
//! Object storage stays the only durable state: a node keeps nothing that it
//! can't rebuild from the store.
//!
//! The handler works on plain request and response values, and reaches other
//! nodes through a [`Forwarder`], so native tests run it against in-memory
//! stores and in-process forwarders.

use crate::engine::EngineError;
use crate::engine::LtxDatabase;
use crate::pagemap::validate_branch_name;
use crate::pagemap::LeaseDoc;
use crate::protocol::add_forwarding_hop;
use crate::protocol::forwarded_through;
use crate::protocol::parse_min_txid;
use crate::protocol::ErrorCode;
use crate::protocol::ErrorResponse;
use crate::protocol::QueryRequest;
use crate::protocol::QueryResponse;
use crate::protocol::TraceContext;
use crate::protocol::QUERY_PATH;
use crate::sequencer::read_metadata;
use crate::sequencer::DbKeys;
use crate::sequencer::NodeConfig;
use crate::sequencer::SequencerError;
use crate::store::AsyncObjectStore;
use crate::store::BoxFuture;
use crate::store::StoreError;
use crate::workers::classify::is_read_only;
use crate::workers::lock::LocalMutex;
use std::fmt;

/// The parts of a `POST /v1/query` request that the handler reads.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EdgeRequest {
    pub body: Vec<u8>,
    /// The `x-ltx-min-txid` header.
    pub min_txid: Option<String>,
    /// The `x-ltx-forwarded-by` header.
    pub forwarded_by: Option<String>,
    /// The `traceparent` header.
    pub traceparent: Option<String>,
}

/// A response to `POST /v1/query`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EdgeResponse {
    pub status: u16,
    /// A JSON `QueryResponse` or `ErrorResponse`.
    pub body: Vec<u8>,
    /// The `x-ltx-txid` header, when the node knows the branch's transaction.
    pub txid: Option<u64>,
}

impl EdgeResponse {
    fn json(status: u16, body: &impl serde::Serialize, txid: Option<u64>) -> Self {
        Self {
            status,
            body: serde_json::to_vec(body).expect("protocol types serialize"),
            txid,
        }
    }

    fn error(code: ErrorCode, message: impl Into<String>, txid: Option<u64>) -> Self {
        let body = ErrorResponse {
            code,
            message: message.into(),
        };
        Self::json(code.http_status(), &body, txid)
    }
}

/// Where a node sends a query it doesn't run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ForwardTarget {
    /// The query endpoint of the lease holder, from its `leader_url`.
    Leader(String),
    /// The sequencer for a database ID, such as the Durable Object that
    /// `idFromName(db_id)` names.
    Sequencer(String),
}

impl fmt::Display for ForwardTarget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Leader(url) => write!(f, "leader {url}"),
            Self::Sequencer(db_id) => write!(f, "the sequencer for {db_id}"),
        }
    }
}

/// A query on its way to another node. The forwarder sends `body` and the
/// headers as they are.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForwardRequest {
    pub body: Vec<u8>,
    pub min_txid: Option<String>,
    pub forwarded_by: String,
    pub traceparent: String,
}

/// Sends a query to another node and returns its response.
pub trait Forwarder {
    /// Returns `Err` only when no response came back.
    fn forward<'a>(
        &'a self,
        target: ForwardTarget,
        request: ForwardRequest,
    ) -> BoxFuture<'a, Result<EdgeResponse, String>>;
}

/// Returns the query endpoint under a node's `leader_url`.
pub fn query_url(leader_url: &str) -> String {
    format!("{}{QUERY_PATH}", leader_url.trim_end_matches('/'))
}

/// Reports whether an `authorization` header is `Bearer {token}`. An empty
/// token matches nothing. The comparison takes the same time for every
/// header of the token's length.
pub fn is_authorized(authorization: Option<&str>, token: &str) -> bool {
    let Some(given) = authorization.and_then(|h| h.strip_prefix("Bearer ")) else {
        return false;
    };
    !token.is_empty()
        && given.len() == token.len()
        && given
            .bytes()
            .zip(token.bytes())
            .fold(0, |diff, (a, b)| diff | (a ^ b))
            == 0
}

/// How a node routes the writes it receives.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WriteRoute {
    /// Forward to the lease holder, or run locally when no node holds a live
    /// lease.
    Lease,
    /// Forward every write to the database's sequencer.
    Sequencer,
}

/// One node that serves `POST /v1/query` for one database.
pub struct EdgeNode {
    node_id: String,
    keys: DbKeys,
    route: WriteRoute,
    db: LocalMutex<LtxDatabase>,
}

impl EdgeNode {
    /// Creates a node. `cfg.node_id` must be unique to this isolate, because
    /// it names the lease holder and goes into the keys of the objects that
    /// the node writes.
    pub fn new(cfg: NodeConfig, route: WriteRoute, now_ms: i64) -> Self {
        let node_id = cfg.node_id.clone();
        let keys = DbKeys::new(cfg.db_id.clone());
        let db = LtxDatabase::new_sans_io(format!("{node_id}.db"), cfg, now_ms);
        Self {
            node_id,
            keys,
            route,
            db: LocalMutex::new(db),
        }
    }

    pub fn node_id(&self) -> &str {
        &self.node_id
    }

    /// Answers one query. `random` seeds the span of a forwarded query; its
    /// first 16 bytes and its last 8 must not be all zero.
    pub async fn handle<S, F>(
        &self,
        store: &S,
        forwarder: &F,
        req: EdgeRequest,
        now_ms: i64,
        random: [u8; 24],
    ) -> EdgeResponse
    where
        S: AsyncObjectStore + ?Sized,
        F: Forwarder + ?Sized,
    {
        let query: QueryRequest = match serde_json::from_slice(&req.body) {
            Ok(q) => q,
            Err(e) => {
                return EdgeResponse::error(ErrorCode::BadRequest, format!("bad body: {e}"), None)
            }
        };
        let min_txid = match parse_min_txid(req.min_txid.as_deref()) {
            Ok(t) => t,
            Err(e) => return EdgeResponse::error(ErrorCode::BadRequest, e, None),
        };
        if forwarded_through(req.forwarded_by.as_deref(), &self.node_id) {
            return EdgeResponse::error(
                ErrorCode::LoopDetected,
                format!("query already passed through {}", self.node_id),
                None,
            );
        }
        if let Err(e) = validate_branch_name(query.branch()) {
            return EdgeResponse::error(ErrorCode::BadRequest, e, None);
        }
        if is_read_only(&query.sql) {
            return self.run_locally(store, &query, min_txid, now_ms).await;
        }
        if self.route == WriteRoute::Sequencer {
            let target = ForwardTarget::Sequencer(self.keys.db_id.clone());
            return self.forward(forwarder, target, &req, random).await;
        }
        let lease_key = self.keys.full_key(&self.keys.lease_rel(query.branch()));
        let lease = match read_metadata::<LeaseDoc, S>(store, &lease_key).await {
            Ok(lease) => lease.map(|(doc, _)| doc),
            Err(e) => return engine_error(EngineError::Sequencer(e)),
        };
        match lease {
            Some(lease) if lease.leader_id != self.node_id && now_ms < lease.expires_at_ms => {
                match lease.leader_url {
                    Some(url) => {
                        let target = ForwardTarget::Leader(query_url(&url));
                        self.forward(forwarder, target, &req, random).await
                    }
                    None => EdgeResponse::error(
                        ErrorCode::NotLeader,
                        format!(
                            "{} holds the lease on branch '{}' and has no leader_url",
                            lease.leader_id,
                            query.branch()
                        ),
                        None,
                    ),
                }
            }
            _ => self.run_locally(store, &query, min_txid, now_ms).await,
        }
    }

    async fn run_locally<S: AsyncObjectStore + ?Sized>(
        &self,
        store: &S,
        query: &QueryRequest,
        min_txid: u64,
        now_ms: i64,
    ) -> EdgeResponse {
        let mut db = self.db.lock().await;
        let min_txid = (min_txid > 0).then_some(min_txid);
        match db
            .execute_standalone_async(store, Some(query.branch()), min_txid, &query.sql, now_ms)
            .await
        {
            Ok(result) => {
                let txid = result.tip_txid;
                EdgeResponse::json(200, &QueryResponse::from(result), Some(txid))
            }
            Err(e) => engine_error(e),
        }
    }

    async fn forward<F: Forwarder + ?Sized>(
        &self,
        forwarder: &F,
        target: ForwardTarget,
        req: &EdgeRequest,
        random: [u8; 24],
    ) -> EdgeResponse {
        let span: [u8; 8] = random[16..].try_into().expect("8 bytes");
        let trace = match req.traceparent.as_deref().and_then(TraceContext::parse) {
            Some(parent) => parent.child(span),
            None => TraceContext::new_root(random),
        };
        let request = ForwardRequest {
            body: req.body.clone(),
            min_txid: req.min_txid.clone(),
            forwarded_by: add_forwarding_hop(req.forwarded_by.as_deref(), &self.node_id),
            traceparent: trace.to_string(),
        };
        let described = target.to_string();
        match forwarder.forward(target, request).await {
            Ok(response) => response,
            Err(e) => EdgeResponse::error(
                ErrorCode::Unavailable,
                format!("forwarding to {described} failed: {e}"),
                None,
            ),
        }
    }
}

/// Returns the protocol error code for an engine error.
pub fn error_code(e: &EngineError) -> ErrorCode {
    // SQLite's primary result codes.
    const SQLITE_BUSY: i32 = 5;
    const SQLITE_LOCKED: i32 = 6;
    const SQLITE_IOERR: i32 = 10;
    match e {
        EngineError::Sqlite { code, .. } => match code & 0xff {
            SQLITE_BUSY | SQLITE_LOCKED => ErrorCode::Conflict,
            SQLITE_IOERR => ErrorCode::Unavailable,
            _ => ErrorCode::BadRequest,
        },
        EngineError::Sequencer(s) => match s {
            SequencerError::Store(StoreError::Transient(_)) => ErrorCode::Unavailable,
            SequencerError::Store(StoreError::Permanent(_)) => ErrorCode::Internal,
            SequencerError::Ltx(_)
            | SequencerError::CorruptMetadata(_)
            | SequencerError::PageSizeMismatch { .. } => ErrorCode::Internal,
            SequencerError::InvalidBranch(_)
            | SequencerError::BranchAlreadyExists(_)
            | SequencerError::ProtectedBranch(_) => ErrorCode::BadRequest,
            SequencerError::BranchNotFound(_) => ErrorCode::NotFound,
            SequencerError::LeaseHeldByOther { .. } | SequencerError::Fenced { .. } => {
                ErrorCode::NotLeader
            }
            SequencerError::CasConflict(_) | SequencerError::GcRaceDetected(_) => {
                ErrorCode::Conflict
            }
        },
        EngineError::SchemaConflict(_) => ErrorCode::Conflict,
        EngineError::StaleRead { .. } => ErrorCode::StaleRead,
        EngineError::InvalidArgument(_) => ErrorCode::BadRequest,
    }
}

fn engine_error(e: EngineError) -> EdgeResponse {
    let txid = match &e {
        EngineError::StaleRead { actual_txid, .. } => Some(*actual_txid),
        _ => None,
    };
    EdgeResponse::error(error_code(&e), e.to_string(), txid)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::SqlValue;
    use crate::protocol::WireValue;
    use crate::store::poll_immediate;
    use crate::workers::r2::tests::FakeR2;
    use crate::workers::r2::R2ObjectStore;
    use crate::workers::segment_cache::tests::MemRangeCache;
    use crate::workers::segment_cache::SegmentCacheStore;
    use std::cell::Cell;
    use std::cell::RefCell;
    use std::collections::BTreeMap;

    type Store = SegmentCacheStore<R2ObjectStore<FakeR2>, MemRangeCache>;

    fn store() -> Store {
        SegmentCacheStore::new(
            R2ObjectStore::new(FakeR2::new(3)),
            MemRangeCache::default(),
            "https://cache.test/bucket",
        )
    }

    fn node(id: &str, url: Option<&str>, route: WriteRoute) -> EdgeNode {
        let cfg = NodeConfig {
            node_id: id.to_string(),
            db_id: "tenant".to_string(),
            advertise_url: url.map(str::to_string),
            ..NodeConfig::default()
        };
        EdgeNode::new(cfg, route, 0)
    }

    const INCOMING_TRACE: &str = "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01";

    /// Delivers forwarded queries to nodes in this process and records them.
    struct Router<'n> {
        store: &'n Store,
        leaders: BTreeMap<String, &'n EdgeNode>,
        sequencer: Option<&'n EdgeNode>,
        now_ms: Cell<i64>,
        sent: RefCell<Vec<(ForwardTarget, ForwardRequest)>>,
    }

    impl<'n> Router<'n> {
        fn new(store: &'n Store) -> Self {
            Self {
                store,
                leaders: BTreeMap::new(),
                sequencer: None,
                now_ms: Cell::new(1_000),
                sent: RefCell::default(),
            }
        }

        fn send(&self, to: &EdgeNode, sql: &str, min_txid: Option<u64>) -> EdgeResponse {
            let req = EdgeRequest {
                body: serde_json::to_vec(&QueryRequest {
                    sql: sql.to_string(),
                    branch: None,
                })
                .unwrap(),
                min_txid: min_txid.map(|t| t.to_string()),
                forwarded_by: None,
                traceparent: Some(INCOMING_TRACE.to_string()),
            };
            self.deliver(to, req)
        }

        fn deliver(&self, to: &EdgeNode, req: EdgeRequest) -> EdgeResponse {
            poll_immediate(to.handle(self.store, self, req, self.now_ms.get(), [7; 24]))
        }
    }

    impl Forwarder for Router<'_> {
        fn forward<'a>(
            &'a self,
            target: ForwardTarget,
            request: ForwardRequest,
        ) -> BoxFuture<'a, Result<EdgeResponse, String>> {
            self.sent
                .borrow_mut()
                .push((target.clone(), request.clone()));
            let to = match &target {
                ForwardTarget::Leader(url) => self.leaders.get(url).copied(),
                ForwardTarget::Sequencer(_) => self.sequencer,
            };
            Box::pin(async move {
                let to = to.ok_or_else(|| format!("no route to {target}"))?;
                let req = EdgeRequest {
                    body: request.body,
                    min_txid: request.min_txid,
                    forwarded_by: Some(request.forwarded_by),
                    traceparent: Some(request.traceparent),
                };
                Ok(to
                    .handle(self.store, self, req, self.now_ms.get(), [9; 24])
                    .await)
            })
        }
    }

    fn ok(resp: &EdgeResponse) -> QueryResponse {
        assert_eq!(resp.status, 200, "{}", String::from_utf8_lossy(&resp.body));
        let body: QueryResponse = serde_json::from_slice(&resp.body).unwrap();
        assert_eq!(resp.txid, Some(body.txid));
        body
    }

    fn err(resp: &EdgeResponse) -> ErrorResponse {
        let body: ErrorResponse = serde_json::from_slice(&resp.body).unwrap();
        assert_eq!(resp.status, body.code.http_status());
        body
    }

    fn lease(store: &Store) -> LeaseDoc {
        let key = DbKeys::new("tenant").full_key("leases/main.json");
        poll_immediate(read_metadata::<LeaseDoc, _>(store, &key))
            .unwrap()
            .expect("lease exists")
            .0
    }

    #[test]
    fn writes_go_to_the_lease_holder_and_reads_run_anywhere() {
        let store = store();
        let a = node("node-a", Some("https://a.test/"), WriteRoute::Lease);
        let b = node("node-b", Some("https://b.test"), WriteRoute::Lease);
        let mut router = Router::new(&store);
        router.leaders.insert("https://a.test/v1/query".into(), &a);
        router.leaders.insert("https://b.test/v1/query".into(), &b);

        let created = ok(&router.send(&a, "CREATE TABLE t (id INTEGER PRIMARY KEY, v TEXT)", None));
        assert!(router.sent.borrow().is_empty());
        let held = lease(&store);
        assert_eq!(held.leader_id, "node-a");
        assert_eq!(held.leader_url.as_deref(), Some("https://a.test/"));

        let inserted = ok(&router.send(&b, "INSERT INTO t VALUES (1, 'one'), (2, x'00ff')", None));
        assert!(inserted.txid > created.txid);
        assert_eq!(inserted.changes, 2);
        {
            let sent = router.sent.borrow();
            let [(target, fwd)] = sent.as_slice() else {
                panic!("expected one forward, got {sent:?}");
            };
            assert_eq!(
                *target,
                ForwardTarget::Leader("https://a.test/v1/query".into())
            );
            assert_eq!(fwd.forwarded_by, "node-b");
            let trace = TraceContext::parse(&fwd.traceparent).unwrap();
            let parent = TraceContext::parse(INCOMING_TRACE).unwrap();
            assert_eq!(trace.trace_id, parent.trace_id);
            assert_ne!(trace.span_id, parent.span_id);
        }

        let read = ok(&router.send(&b, "SELECT id, v FROM t ORDER BY id", Some(inserted.txid)));
        assert_eq!(router.sent.borrow().len(), 1, "reads never forward");
        assert_eq!(
            read.rows,
            vec![
                vec![
                    WireValue(SqlValue::Integer(1)),
                    WireValue(SqlValue::Text("one".into()))
                ],
                vec![
                    WireValue(SqlValue::Integer(2)),
                    WireValue(SqlValue::Blob(vec![0, 0xff]))
                ],
            ]
        );
        assert!(
            !store.cache().entries.borrow().is_empty(),
            "the reader filled the segment cache"
        );

        let stale = router.send(&b, "SELECT 1", Some(inserted.txid + 10));
        assert_eq!(err(&stale).code, ErrorCode::StaleRead);
        assert_eq!(stale.txid, Some(inserted.txid));
    }

    #[test]
    fn a_lease_holder_without_a_url_answers_not_leader_until_its_lease_expires() {
        let store = store();
        let c = node("node-c", None, WriteRoute::Lease);
        let b = node("node-b", None, WriteRoute::Lease);
        let router = Router::new(&store);

        ok(&router.send(&c, "CREATE TABLE t (x)", None));
        let refused = router.send(&b, "INSERT INTO t VALUES (1)", None);
        let body = err(&refused);
        assert_eq!(body.code, ErrorCode::NotLeader);
        assert!(body.code.is_retryable());
        assert!(body.message.contains("node-c"), "{}", body.message);

        router.now_ms.set(lease(&store).expires_at_ms + 1);
        let taken = ok(&router.send(&b, "INSERT INTO t VALUES (1)", None));
        assert_eq!(lease(&store).leader_id, "node-b");
        let read = ok(&router.send(&c, "SELECT count(*) FROM t", Some(taken.txid)));
        assert_eq!(read.rows, vec![vec![WireValue(SqlValue::Integer(1))]]);
    }

    #[test]
    fn writes_go_to_the_sequencer() {
        let store = store();
        let edge = node("edge-1", None, WriteRoute::Sequencer);
        let seq = node("seq-tenant", None, WriteRoute::Lease);
        let mut router = Router::new(&store);
        router.sequencer = Some(&seq);

        let written =
            ok(&router.send(&edge, "CREATE TABLE t (x); INSERT INTO t VALUES (42)", None));
        assert_eq!(lease(&store).leader_id, "seq-tenant");
        assert_eq!(
            router.sent.borrow()[0].0,
            ForwardTarget::Sequencer("tenant".into())
        );
        assert_eq!(router.sent.borrow()[0].1.forwarded_by, "edge-1");

        let read = ok(&router.send(&edge, "SELECT x FROM t", Some(written.txid)));
        assert_eq!(read.rows, vec![vec![WireValue(SqlValue::Integer(42))]]);
        assert_eq!(router.sent.borrow().len(), 1);
    }

    #[test]
    fn refuses_loops_bad_requests_and_unreachable_leaders() {
        let store = store();
        let a = node("node-a", Some("https://a.test"), WriteRoute::Lease);
        let b = node("node-b", None, WriteRoute::Lease);
        let router = Router::new(&store);

        let looped = router.deliver(
            &a,
            EdgeRequest {
                body: br#"{"sql":"SELECT 1"}"#.to_vec(),
                forwarded_by: Some("edge-1, node-a".into()),
                ..EdgeRequest::default()
            },
        );
        assert_eq!(err(&looped).code, ErrorCode::LoopDetected);
        assert_eq!(looped.status, 508);

        let bad_json = router.deliver(
            &a,
            EdgeRequest {
                body: b"{".to_vec(),
                ..EdgeRequest::default()
            },
        );
        assert_eq!(err(&bad_json).code, ErrorCode::BadRequest);
        let bad_txid = router.deliver(
            &a,
            EdgeRequest {
                body: br#"{"sql":"SELECT 1"}"#.to_vec(),
                min_txid: Some("soon".into()),
                ..EdgeRequest::default()
            },
        );
        assert_eq!(err(&bad_txid).code, ErrorCode::BadRequest);
        assert_eq!(
            err(&router.send(&a, "SELEC 1", None)).code,
            ErrorCode::BadRequest
        );
        let bad_branch = router.deliver(
            &a,
            EdgeRequest {
                body: br#"{"sql":"SELECT 1","branch":"../x"}"#.to_vec(),
                ..EdgeRequest::default()
            },
        );
        assert_eq!(err(&bad_branch).code, ErrorCode::BadRequest);

        ok(&router.send(&a, "CREATE TABLE t (x)", None));
        let unreachable = router.send(&b, "INSERT INTO t VALUES (1)", None);
        let body = err(&unreachable);
        assert_eq!(body.code, ErrorCode::Unavailable);
        assert!(
            body.message.contains("https://a.test/v1/query"),
            "{}",
            body.message
        );
        assert_eq!(router.sent.borrow()[0].1.forwarded_by, "node-b");
    }

    #[test]
    fn engine_errors_map_to_protocol_codes() {
        let cases = [
            (
                EngineError::Sqlite {
                    code: 1,
                    message: "syntax".into(),
                },
                ErrorCode::BadRequest,
            ),
            (
                EngineError::Sqlite {
                    code: 5 | (1 << 8),
                    message: "busy".into(),
                },
                ErrorCode::Conflict,
            ),
            (
                EngineError::Sequencer(SequencerError::Store(StoreError::Transient("x".into()))),
                ErrorCode::Unavailable,
            ),
            (
                EngineError::Sequencer(SequencerError::BranchNotFound("x".into())),
                ErrorCode::NotFound,
            ),
            (
                EngineError::Sequencer(SequencerError::Fenced {
                    branch: "main".into(),
                    local_epoch: 1,
                    remote_epoch: 2,
                }),
                ErrorCode::NotLeader,
            ),
            (
                EngineError::Sequencer(SequencerError::CasConflict("x".into())),
                ErrorCode::Conflict,
            ),
            (
                EngineError::StaleRead {
                    required_txid: 2,
                    actual_txid: 1,
                },
                ErrorCode::StaleRead,
            ),
        ];
        for (e, want) in cases {
            assert_eq!(error_code(&e), want, "{e}");
        }
    }

    #[test]
    fn only_the_bearer_token_authorizes() {
        assert!(is_authorized(Some("Bearer s3cret"), "s3cret"));
        for header in [
            None,
            Some("s3cret"),
            Some("Bearer s3cre"),
            Some("Bearer s3cret2"),
            Some("bearer s3cret"),
        ] {
            assert!(!is_authorized(header, "s3cret"), "{header:?}");
        }
        assert!(!is_authorized(Some("Bearer "), ""));
    }

    #[test]
    fn query_urls_join_the_path_once() {
        assert_eq!(query_url("https://a.test"), "https://a.test/v1/query");
        assert_eq!(
            query_url("https://a.test/db/"),
            "https://a.test/db/v1/query"
        );
    }
}
