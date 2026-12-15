//! The database task and the forwarding logic that the HTTP and gRPC front
//! ends share.

use crate::engine::EngineError;
use crate::engine::LtxDatabase;
use crate::pagemap::LeaseDoc;
use crate::protocol::add_forwarding_hop;
use crate::protocol::forwarded_through;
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
use std::fmt;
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

/// Queries that wait for the database task before callers see backpressure.
const QUEUE_DEPTH: usize = 256;

/// A failed query: the protocol error and the branch's transaction ID to send
/// in [`TXID_HEADER`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QueryFailure {
    pub error: ErrorResponse,
    pub txid: u64,
}

impl QueryFailure {
    fn new(code: ErrorCode, message: impl Into<String>, txid: u64) -> Self {
        Self {
            error: ErrorResponse {
                code,
                message: message.into(),
            },
            txid,
        }
    }
}

impl fmt::Display for QueryFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}: {}", self.error.code, self.error.message)
    }
}

impl std::error::Error for QueryFailure {}

/// What a query carries besides its body: the protocol's request headers.
#[derive(Debug, Clone, Default)]
pub struct QueryContext {
    /// The value of [`MIN_TXID_HEADER`], or 0.
    pub min_txid: u64,
    /// The value of [`FORWARDED_HEADER`].
    pub forwarded_by: Option<String>,
    /// The parsed [`TRACEPARENT_HEADER`].
    pub trace: Option<TraceContext>,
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

/// A cloneable, `Send` handle to one database, which a dedicated thread owns.
///
/// The thread runs every query in order, and makes the object store's
/// blocking calls itself, so they never hold up an async runtime worker.
#[derive(Clone)]
pub struct DatabaseHandle {
    jobs: mpsc::Sender<Job>,
    txids: Arc<Mutex<HashMap<String, u64>>>,
}

impl DatabaseHandle {
    /// Opens the database that `cfg.db_id` names in `store`, on a new thread.
    pub fn open(cfg: NodeConfig, store: Arc<dyn SyncObjectStore>) -> io::Result<Self> {
        Self::open_traced(cfg, store, Tracing::local())
    }

    /// Like [`Self::open`], and traces each query with `tracing`.
    pub fn open_traced(
        cfg: NodeConfig,
        store: Arc<dyn SyncObjectStore>,
        tracing: Tracing,
    ) -> io::Result<Self> {
        let (jobs, rx) = mpsc::channel(QUEUE_DEPTH);
        let txids = Arc::new(Mutex::new(HashMap::new()));
        let (opened_tx, opened_rx) = std::sync::mpsc::channel();
        let thread_txids = Arc::clone(&txids);
        std::thread::Builder::new()
            .name(format!("ltx-db-{}", cfg.db_id))
            .spawn(move || run_database(cfg, store, tracing, rx, thread_txids, opened_tx))?;
        opened_rx
            .recv()
            .map_err(|_| io::Error::other("database thread exited before opening"))?
            .map_err(|err| io::Error::other(format!("open database: {err}")))?;
        Ok(Self { jobs, txids })
    }

    /// Returns the last transaction ID this handle saw on `branch`, or 0.
    pub fn known_txid(&self, branch: &str) -> u64 {
        self.txids
            .lock()
            .expect("txid map mutex")
            .get(branch)
            .copied()
            .unwrap_or(0)
    }

    /// Reports whether the database thread is still running.
    pub fn is_running(&self) -> bool {
        !self.jobs.is_closed()
    }

    async fn run(
        &self,
        request: QueryRequest,
        min_txid: u64,
        trace: Option<TraceContext>,
    ) -> Result<QueryResponse, DbFailure> {
        let branch = request.branch().to_string();
        let (reply, response) = oneshot::channel();
        let job = Job {
            request,
            min_txid,
            trace,
            reply,
        };
        let stopped = || DbFailure {
            failure: QueryFailure::new(
                ErrorCode::Unavailable,
                "database task stopped",
                self.known_txid(&branch),
            ),
            foreign_lease: None,
            span: None,
        };
        self.jobs.send(job).await.map_err(|_| stopped())?;
        response.await.map_err(|_| stopped())?
    }
}

fn run_database(
    cfg: NodeConfig,
    store: Arc<dyn SyncObjectStore>,
    tracing: Tracing,
    mut jobs: mpsc::Receiver<Job>,
    txids: Arc<Mutex<HashMap<String, u64>>>,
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
        Ok(db) => {
            let _ = opened.send(Ok(()));
            db
        }
        Err(err) => {
            let _ = opened.send(Err(err));
            return;
        }
    };
    let adapter = SyncAsAsyncStore(&*store);
    while let Some(job) = jobs.blocking_recv() {
        let branch = job.request.branch().to_string();
        let now = now_ms();
        let min_txid = (job.min_txid > 0).then_some(job.min_txid);
        let (result, span) = poll_immediate(tracer.trace(
            job.trace,
            Some(&branch),
            min_txid,
            now,
            db.execute_standalone_async(&adapter, Some(&branch), min_txid, &job.request.sql, now),
        ));
        let span_context = span.context();
        let mut known = txids.lock().expect("txid map mutex");
        let result = match result {
            Ok(res) => {
                known.insert(branch, res.tip_txid);
                Ok(QueryResponse::from(res))
            }
            Err(err) => {
                let txid = match &err {
                    EngineError::StaleRead { actual_txid, .. } => *actual_txid,
                    _ => known.get(&branch).copied().unwrap_or(0),
                };
                drop(known);
                let (code, retry_on_leader) = classify(&err);
                let foreign_lease = retry_on_leader
                    .then(|| poll_immediate(lease_reader.read_lease(&adapter, &branch)))
                    .and_then(Result::ok)
                    .flatten()
                    .filter(|lease| lease.leader_id != node_id && lease.expires_at_ms > now)
                    .map(Box::new);
                let code = match (&foreign_lease, code) {
                    (Some(_), _) => ErrorCode::NotLeader,
                    (None, code) => code,
                };
                Err(DbFailure {
                    failure: QueryFailure::new(code, err.to_string(), txid),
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
/// A query runs on this node. When a write fails because another live node
/// holds the branch's lease and advertised a `leader_url`, the service
/// forwards the query there, with this node added to [`FORWARDED_HEADER`] and
/// the local attempt's span as the parent in [`TRACEPARENT_HEADER`].
#[derive(Clone)]
pub struct LtxService {
    node_id: Arc<str>,
    db: DatabaseHandle,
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
        let node_id = Arc::from(cfg.node_id.as_str());
        Ok(Self {
            node_id,
            db: DatabaseHandle::open_traced(cfg, store, tracing)?,
        })
    }

    /// Returns this node's ID.
    pub fn node_id(&self) -> &str {
        &self.node_id
    }

    /// Returns the handle to the database task.
    pub fn database(&self) -> &DatabaseHandle {
        &self.db
    }

    /// Runs `request` here, or forwards it to the node that holds the lease.
    pub async fn query(
        &self,
        request: QueryRequest,
        cx: QueryContext,
    ) -> Result<QueryResponse, QueryFailure> {
        if forwarded_through(cx.forwarded_by.as_deref(), &self.node_id) {
            return Err(QueryFailure::new(
                ErrorCode::LoopDetected,
                format!(
                    "query already passed through node {} ({FORWARDED_HEADER}: {})",
                    self.node_id,
                    cx.forwarded_by.as_deref().unwrap_or_default()
                ),
                self.db.known_txid(request.branch()),
            ));
        }
        match self.db.run(request.clone(), cx.min_txid, cx.trace).await {
            Ok(response) => Ok(response),
            Err(DbFailure {
                foreign_lease: Some(lease),
                failure,
                span,
            }) => match lease.leader_url {
                Some(url) => self.forward(url, request, cx, span).await,
                None => Err(QueryFailure::new(
                    ErrorCode::NotLeader,
                    format!(
                        "node {} holds the lease and advertises no URL: {}",
                        lease.leader_id, failure.error.message
                    ),
                    failure.txid,
                )),
            },
            Err(DbFailure { failure, .. }) => Err(failure),
        }
    }

    async fn forward(
        &self,
        leader_url: String,
        request: QueryRequest,
        cx: QueryContext,
        span: Option<TraceContext>,
    ) -> Result<QueryResponse, QueryFailure> {
        let fallback_txid = self.db.known_txid(request.branch());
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

pub(crate) fn now_ms() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as i64)
        .unwrap_or_default()
}
