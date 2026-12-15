//! The database task and the forwarding logic that the HTTP and gRPC front
//! ends share.

use crate::engine::EngineError;
use crate::engine::LtxDatabase;
use crate::pagemap::LeaseDoc;
use crate::protocol::add_forwarding_hop;
use crate::protocol::forwarded_through;
use crate::protocol::parse_min_txid;
use crate::protocol::ErrorCode;
use crate::protocol::ErrorResponse;
use crate::protocol::QueryRequest;
use crate::protocol::QueryResponse;
use crate::protocol::TraceContext;
use crate::protocol::FORWARDED_HEADER;
use crate::protocol::MIN_TXID_HEADER;
use crate::protocol::QUERY_PATH;
use crate::protocol::TRACEPARENT_HEADER;
use crate::protocol::TXID_HEADER;
use crate::sequencer::NodeConfig;
use crate::sequencer::NodeEngine;
use crate::sequencer::SequencerError;
use crate::store::poll_immediate;
use crate::store::StoreError;
use crate::store::SyncAsAsyncStore;
use crate::store::SyncObjectStore;
use crate::trace::QueryTracer;
use crate::trace::SpanSink;
use crate::trace::TraceScope;
use libsqlite3_sys as ffi;
use ring::rand::SecureRandom;
use ring::rand::SystemRandom;
use std::collections::HashMap;
use std::io;
use std::sync::Arc;
use std::sync::Mutex;
use std::time::Duration;
use std::time::SystemTime;
use std::time::UNIX_EPOCH;
use tokio::sync::mpsc;
use tokio::sync::oneshot;

/// How long a forwarded query may take before the forwarding node gives up.
const FORWARD_TIMEOUT: Duration = Duration::from_secs(30);

/// How long a query's SQL may run. Shorter than [`FORWARD_TIMEOUT`], so that a
/// forwarded query fails on the leader before the forwarding node gives up.
const QUERY_TIMEOUT: Duration = Duration::from_secs(25);

/// Queries that wait for the database task before callers see backpressure.
const QUEUE_DEPTH: usize = 256;

/// A failed query: the protocol error and the branch's transaction ID to send
/// in [`TXID_HEADER`].
#[derive(Debug)]
pub(super) struct QueryFailure {
    pub(super) error: ErrorResponse,
    pub(super) txid: u64,
}

impl QueryFailure {
    pub(super) fn new(code: ErrorCode, message: impl Into<String>, txid: u64) -> Self {
        Self {
            error: ErrorResponse {
                code,
                message: message.into(),
            },
            txid,
        }
    }
}

/// The protocol's request headers.
struct QueryContext {
    /// The value of [`MIN_TXID_HEADER`], or 0.
    min_txid: u64,
    forwarded_by: Option<String>,
    trace: Option<TraceContext>,
}

impl QueryContext {
    fn parse<'h>(header: impl Fn(&str) -> Option<&'h str>) -> Result<Self, String> {
        Ok(Self {
            min_txid: parse_min_txid(header(MIN_TXID_HEADER))?,
            forwarded_by: header(FORWARDED_HEADER).map(str::to_string),
            trace: header(TRACEPARENT_HEADER).and_then(TraceContext::parse),
        })
    }
}

/// How a database traces its queries: the scope that its store's transport
/// reads, so store requests join the query's trace, and where finished spans
/// go.
#[derive(Clone)]
pub struct Tracing {
    pub scope: TraceScope,
    pub spans: Option<Arc<dyn SpanSink>>,
}

impl Tracing {
    /// Traces into a new scope with a random seed and exports nothing.
    pub fn local() -> Self {
        Self {
            scope: TraceScope::new(random_seed()),
            spans: None,
        }
    }
}

/// Returns a seed for [`TraceScope::new`] from the system's random source.
pub fn random_seed() -> u64 {
    let mut bytes = [0u8; 8];
    SystemRandom::new()
        .fill(&mut bytes)
        .expect("system random source");
    u64::from_le_bytes(bytes)
}

struct Job {
    request: QueryRequest,
    min_txid: u64,
    trace: Option<TraceContext>,
    reply: oneshot::Sender<Result<QueryResponse, DbFailure>>,
}

#[derive(Debug)]
struct DbFailure {
    failure: QueryFailure,
    /// The lease of another live node, when the write failed because that
    /// node holds the branch's lease.
    foreign_lease: Option<Box<LeaseDoc>>,
    /// The query's span, the parent of a forwarded attempt.
    span: Option<TraceContext>,
}

type Txids = Mutex<HashMap<String, u64>>;

/// Returns the last transaction ID the database thread saw on `branch`, or 0.
fn last_txid(txids: &Txids, branch: &str) -> u64 {
    let txids = txids.lock().expect("txid map mutex");
    txids.get(branch).copied().unwrap_or(0)
}

fn run_database(
    cfg: NodeConfig,
    store: Arc<dyn SyncObjectStore>,
    tracing: Tracing,
    query_timeout: Duration,
    mut jobs: mpsc::Receiver<Job>,
    txids: Arc<Txids>,
    opened: std::sync::mpsc::Sender<Result<(), EngineError>>,
) {
    let node_id = cfg.node_id.clone();
    let tracer = QueryTracer::new(&cfg, tracing.scope);
    let lease_reader = NodeEngine::new(NodeConfig {
        tier1_frames: 1,
        tier2_bytes: 0,
        tier2_cache: None,
        ..cfg.clone()
    });
    let filename = format!("ltx-server-{}-{}.db", cfg.db_id, cfg.node_id);
    let mut db = match LtxDatabase::open_sync(filename, cfg, Arc::clone(&store), "main", now_ms()) {
        Ok(db) => db,
        Err(err) => {
            let _ = opened.send(Err(err));
            return;
        }
    };
    let _ = opened.send(Ok(()));
    db.set_query_time_limit(Some(query_timeout));
    db.set_disallow_attach(true);
    let adapter = SyncAsAsyncStore(&*store);
    while let Some(job) = jobs.blocking_recv() {
        if job.reply.is_closed() {
            continue;
        }
        let branch = job.request.branch();
        let now = now_ms();
        let min_txid = (job.min_txid > 0).then_some(job.min_txid);
        let (result, span) = poll_immediate(tracer.trace(
            job.trace,
            Some(branch),
            min_txid,
            now,
            db.execute_standalone_async(&adapter, Some(branch), min_txid, &job.request.sql, now),
        ));
        let span_context = span.context();
        let result = match result {
            Ok(res) => {
                let mut known = txids.lock().expect("txid map mutex");
                known.insert(branch.to_string(), res.tip_txid);
                Ok(QueryResponse::from(res))
            }
            Err(err) => {
                let txid = match err {
                    EngineError::StaleRead { actual_txid, .. } => actual_txid,
                    _ => last_txid(&txids, branch),
                };
                let (code, lease_conflict) = classify(&err);
                let foreign_lease = lease_conflict
                    .then(|| poll_immediate(lease_reader.read_lease(&adapter, branch)))
                    .and_then(Result::ok)
                    .flatten()
                    .filter(|lease| lease.leader_id != node_id && lease.expires_at_ms > now)
                    .map(Box::new);
                let code = if foreign_lease.is_some() {
                    ErrorCode::NotLeader
                } else {
                    code
                };
                let message = match err {
                    EngineError::Sqlite { code, .. } if code & 0xff == ffi::SQLITE_INTERRUPT => {
                        format!("the query ran longer than {query_timeout:?}")
                    }
                    EngineError::Sqlite { code, .. } if code & 0xff == ffi::SQLITE_AUTH => {
                        "ATTACH is disabled in server mode".to_string()
                    }
                    err => err.to_string(),
                };
                Err(DbFailure {
                    failure: QueryFailure::new(code, message, txid),
                    foreign_lease,
                    span: span_context,
                })
            }
        };
        if let Some(spans) = &tracing.spans {
            spans.export(span);
        }
        let _ = job.reply.send(result);
    }
}

/// Maps an engine error to a protocol error code, and reports whether the
/// failure could come from another node holding the writer lease.
fn classify(err: &EngineError) -> (ErrorCode, bool) {
    match err {
        EngineError::StaleRead { .. } => (ErrorCode::StaleRead, false),
        EngineError::InvalidArgument(_) => (ErrorCode::BadRequest, false),
        EngineError::SchemaConflict(_) => (ErrorCode::Conflict, false),
        EngineError::Sequencer(err) => match err {
            SequencerError::BranchNotFound(_) => (ErrorCode::NotFound, false),
            SequencerError::InvalidBranch(_)
            | SequencerError::BranchAlreadyExists(_)
            | SequencerError::ProtectedBranch(_) => (ErrorCode::BadRequest, false),
            SequencerError::LeaseHeldByOther { .. } | SequencerError::Fenced { .. } => {
                (ErrorCode::Conflict, true)
            }
            SequencerError::CasConflict(_) | SequencerError::GcRaceDetected(_) => {
                (ErrorCode::Conflict, false)
            }
            SequencerError::Store(StoreError::Transient(_)) => (ErrorCode::Unavailable, false),
            SequencerError::Store(StoreError::Permanent(_))
            | SequencerError::Ltx(_)
            | SequencerError::CorruptMetadata(_)
            | SequencerError::PageSizeMismatch { .. } => (ErrorCode::Internal, false),
        },
        // A commit that the VFS couldn't finish, for example because another
        // node holds the lease, fails SQLite's sync with `SQLITE_BUSY`.
        EngineError::Sqlite { code, .. } => match code & 0xff {
            ffi::SQLITE_BUSY | ffi::SQLITE_LOCKED => (ErrorCode::Conflict, true),
            ffi::SQLITE_IOERR | ffi::SQLITE_CANTOPEN | ffi::SQLITE_PROTOCOL => {
                (ErrorCode::Unavailable, false)
            }
            ffi::SQLITE_CORRUPT | ffi::SQLITE_NOTADB | ffi::SQLITE_INTERNAL => {
                (ErrorCode::Internal, false)
            }
            _ => (ErrorCode::BadRequest, false),
        },
    }
}

/// Serves the query protocol for one database on one node.
///
/// A dedicated thread owns the database and runs its queries in order, and
/// makes the object store's blocking calls itself, so they never hold up an
/// async runtime worker. When a write fails because another live node holds
/// the branch's lease and advertised a `leader_url`, the service forwards the
/// query there, with this node added to [`FORWARDED_HEADER`] and the local
/// attempt's span as the parent in [`TRACEPARENT_HEADER`].
#[derive(Clone)]
pub struct LtxService {
    node_id: Arc<str>,
    jobs: mpsc::Sender<Job>,
    txids: Arc<Txids>,
}

impl LtxService {
    /// Opens the database and starts its thread. `cfg.node_id` must be unique
    /// among the nodes that share the bucket, and `cfg.advertise_url` is the
    /// base URL where other nodes reach this one.
    pub fn open(cfg: NodeConfig, store: Arc<dyn SyncObjectStore>) -> io::Result<Self> {
        Self::open_traced(cfg, store, Tracing::local())
    }

    /// Like [`Self::open`], and traces each query with `tracing`. Each query
    /// is one span, a child of the request's [`TRACEPARENT_HEADER`].
    pub fn open_traced(
        cfg: NodeConfig,
        store: Arc<dyn SyncObjectStore>,
        tracing: Tracing,
    ) -> io::Result<Self> {
        Self::open_with_query_timeout_traced(cfg, store, tracing, QUERY_TIMEOUT)
    }

    #[cfg(test)]
    pub(super) fn open_with_query_timeout(
        cfg: NodeConfig,
        store: Arc<dyn SyncObjectStore>,
        query_timeout: Duration,
    ) -> io::Result<Self> {
        Self::open_with_query_timeout_traced(cfg, store, Tracing::local(), query_timeout)
    }

    fn open_with_query_timeout_traced(
        cfg: NodeConfig,
        store: Arc<dyn SyncObjectStore>,
        tracing: Tracing,
        query_timeout: Duration,
    ) -> io::Result<Self> {
        let node_id = Arc::from(cfg.node_id.as_str());
        let (jobs, rx) = mpsc::channel(QUEUE_DEPTH);
        let txids = Arc::default();
        let thread_txids = Arc::clone(&txids);
        let (opened_tx, opened_rx) = std::sync::mpsc::channel();
        std::thread::Builder::new()
            .name(format!("ltx-db-{}", cfg.db_id))
            .spawn(move || {
                run_database(
                    cfg,
                    store,
                    tracing,
                    query_timeout,
                    rx,
                    thread_txids,
                    opened_tx,
                )
            })?;
        opened_rx
            .recv()
            .map_err(|_| io::Error::other("database thread exited before opening"))?
            .map_err(|err| io::Error::other(format!("open database: {err}")))?;
        Ok(Self {
            node_id,
            jobs,
            txids,
        })
    }

    pub(super) fn node_id(&self) -> &str {
        &self.node_id
    }

    pub(super) fn known_txid(&self, branch: &str) -> u64 {
        last_txid(&self.txids, branch)
    }

    pub(super) fn is_running(&self) -> bool {
        !self.jobs.is_closed()
    }

    /// Runs `request` here, or forwards it to the node that holds the lease.
    /// `header` returns the value of a request header.
    pub(super) async fn query<'h>(
        &self,
        request: QueryRequest,
        header: impl Fn(&str) -> Option<&'h str>,
    ) -> Result<QueryResponse, QueryFailure> {
        let fail =
            |code, message| QueryFailure::new(code, message, self.known_txid(request.branch()));
        let cx =
            QueryContext::parse(header).map_err(|message| fail(ErrorCode::BadRequest, message))?;
        if forwarded_through(cx.forwarded_by.as_deref(), &self.node_id) {
            let message = format!(
                "query already passed through node {} ({FORWARDED_HEADER}: {})",
                self.node_id,
                cx.forwarded_by.as_deref().unwrap_or_default()
            );
            return Err(fail(ErrorCode::LoopDetected, message));
        }
        let (lease, failure, span) =
            match self.run_here(request.clone(), cx.min_txid, cx.trace).await {
                Ok(response) => return Ok(response),
                Err(DbFailure {
                    foreign_lease: Some(lease),
                    failure,
                    span,
                }) => (lease, failure, span),
                Err(DbFailure { failure, .. }) => return Err(failure),
            };
        let Some(url) = lease.leader_url else {
            let message = format!(
                "node {} holds the lease and advertises no URL: {}",
                lease.leader_id, failure.error.message
            );
            return Err(QueryFailure::new(
                ErrorCode::NotLeader,
                message,
                failure.txid,
            ));
        };
        self.forward(url, request, cx, span).await
    }

    async fn run_here(
        &self,
        request: QueryRequest,
        min_txid: u64,
        trace: Option<TraceContext>,
    ) -> Result<QueryResponse, DbFailure> {
        let stopped = DbFailure {
            failure: QueryFailure::new(
                ErrorCode::Unavailable,
                "database task stopped",
                self.known_txid(request.branch()),
            ),
            foreign_lease: None,
            span: None,
        };
        let (reply, response) = oneshot::channel();
        let job = Job {
            request,
            min_txid,
            trace,
            reply,
        };
        if self.jobs.send(job).await.is_err() {
            return Err(stopped);
        }
        response.await.unwrap_or(Err(stopped))
    }

    async fn forward(
        &self,
        leader_url: String,
        request: QueryRequest,
        cx: QueryContext,
        span: Option<TraceContext>,
    ) -> Result<QueryResponse, QueryFailure> {
        let fallback_txid = self.known_txid(request.branch());
        let traceparent = span.or(cx.trace).map(|context| context.to_string());
        let forwarded_by = add_forwarding_hop(cx.forwarded_by.as_deref(), &self.node_id);
        let url = format!("{}{QUERY_PATH}", leader_url.trim_end_matches('/'));
        let body = serde_json::to_string(&request).expect("QueryRequest serializes");
        let min_txid = cx.min_txid;
        tokio::task::spawn_blocking(move || {
            post_query(
                &url,
                &body,
                &forwarded_by,
                traceparent.as_deref(),
                min_txid,
                fallback_txid,
            )
        })
        .await
        .unwrap_or_else(|err| {
            Err(QueryFailure::new(
                ErrorCode::Internal,
                format!("forwarding task failed: {err}"),
                fallback_txid,
            ))
        })
    }
}

/// Sends a query to another node and returns its answer as this node's.
fn post_query(
    url: &str,
    body: &str,
    forwarded_by: &str,
    traceparent: Option<&str>,
    min_txid: u64,
    fallback_txid: u64,
) -> Result<QueryResponse, QueryFailure> {
    let agent = ureq::AgentBuilder::new().timeout(FORWARD_TIMEOUT).build();
    let mut req = agent
        .post(url)
        .set("content-type", "application/json")
        .set(FORWARDED_HEADER, forwarded_by);
    if let Some(traceparent) = traceparent {
        req = req.set(TRACEPARENT_HEADER, traceparent);
    }
    if min_txid > 0 {
        req = req.set(MIN_TXID_HEADER, &min_txid.to_string());
    }
    let response = match req.send_string(body) {
        Ok(response) | Err(ureq::Error::Status(_, response)) => response,
        Err(err) => {
            return Err(QueryFailure::new(
                ErrorCode::NotLeader,
                format!("leader at {url} is unreachable: {err}"),
                fallback_txid,
            ));
        }
    };
    let status = response.status();
    let txid = response
        .header(TXID_HEADER)
        .and_then(|v| v.trim().parse().ok())
        .unwrap_or(fallback_txid);
    let text = response.into_string().map_err(|err| {
        QueryFailure::new(
            ErrorCode::Unavailable,
            format!("reading the leader's response: {err}"),
            txid,
        )
    })?;
    let bad_body = |err: serde_json::Error| {
        QueryFailure::new(
            ErrorCode::Internal,
            format!("leader at {url} answered {status} with an unexpected body: {err}"),
            txid,
        )
    };
    if status == 200 {
        serde_json::from_str(&text).map_err(bad_body)
    } else {
        let error: ErrorResponse = serde_json::from_str(&text).map_err(bad_body)?;
        Err(QueryFailure { error, txid })
    }
}

fn now_ms() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as i64)
        .unwrap_or_default()
}
