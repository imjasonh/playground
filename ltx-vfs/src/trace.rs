//! W3C trace propagation from a query to the object-store requests it makes.
//!
//! A [`TraceScope`] holds the trace context of the query in progress. A
//! [`QueryTracer`] sets it for the length of one [`LtxDatabase::execute_async`]
//! call and returns a [`QuerySpan`]. [`TracingAuth`] wraps the
//! [`AuthProvider`] of a cloud store and gives each request a child
//! `traceparent` of that query's span.
//!
//! The scope is a value shared between the tracer and the store's auth, not a
//! thread-local, so it works on `wasm32` and with any executor. Give each
//! database handle its own scope: requests made while two queries share a
//! scope can't be told apart.
//!
//! Spans are plain serializable records; this module doesn't export them.
//! OpenTelemetry's `SpanBuilder` assigns its own span IDs, which would break
//! the parent links that the `traceparent` headers already carry.

use crate::auth::AuthError;
use crate::auth::AuthProvider;
use crate::auth::SignableRequest;
use crate::engine::EngineError;
use crate::engine::LtxDatabase;
use crate::engine::QueryResult;
use crate::metrics::Clock;
use crate::protocol::TraceContext;
use crate::protocol::TRACEPARENT_HEADER;
use crate::sequencer::NodeConfig;
use crate::store::AsyncObjectStore;
use serde::Deserialize;
use serde::Serialize;
use std::sync::Arc;
use std::sync::Mutex;

/// A splitmix64 sequence of span and trace IDs. The library has no source of
/// randomness, so the caller seeds it, and two processes must not share a
/// seed.
#[derive(Debug, Clone)]
pub struct SpanIds {
    state: u64,
}

impl SpanIds {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Returns a span ID, which is never all zero.
    pub fn span_id(&mut self) -> [u8; 8] {
        loop {
            let v = self.next_u64();
            if v != 0 {
                return v.to_be_bytes();
            }
        }
    }

    /// Returns a sampled root context with a new trace ID and span ID.
    pub fn root(&mut self) -> TraceContext {
        let mut random = [0; 24];
        random[..8].copy_from_slice(&self.span_id());
        random[8..16].copy_from_slice(&self.span_id());
        random[16..].copy_from_slice(&self.span_id());
        TraceContext::new_root(random)
    }
}

#[derive(Debug)]
struct ScopeState {
    current: Option<TraceContext>,
    ids: SpanIds,
    requests: u64,
}

/// The trace context of the query in progress, shared by a [`QueryTracer`]
/// and the [`TracingAuth`] of its store.
#[derive(Debug, Clone)]
pub struct TraceScope {
    state: Arc<Mutex<ScopeState>>,
}

impl TraceScope {
    pub fn new(seed: u64) -> Self {
        Self {
            state: Arc::new(Mutex::new(ScopeState {
                current: None,
                ids: SpanIds::new(seed),
                requests: 0,
            })),
        }
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, ScopeState> {
        self.state.lock().expect("TraceScope mutex")
    }

    /// Returns the context of the query in progress.
    pub fn current(&self) -> Option<TraceContext> {
        self.lock().current
    }

    /// Makes `context` current and returns the context it replaces.
    pub fn replace(&self, context: Option<TraceContext>) -> Option<TraceContext> {
        std::mem::replace(&mut self.lock().current, context)
    }

    /// Returns a child of the current context for one outgoing request, or
    /// `None` when no query is in progress.
    pub fn request_context(&self) -> Option<TraceContext> {
        let mut state = self.lock();
        let current = state.current?;
        state.requests += 1;
        Some(current.child(state.ids.span_id()))
    }

    /// Returns how many requests have received a child context.
    pub fn requests(&self) -> u64 {
        self.lock().requests
    }

    fn start(&self, parent: Option<TraceContext>) -> TraceContext {
        let mut state = self.lock();
        match parent {
            Some(p) => p.child(state.ids.span_id()),
            None => state.ids.root(),
        }
    }
}

/// An [`AuthProvider`] that sets a `traceparent` header on each request made
/// while its scope has a current query, then authorizes with `inner`. The
/// header is set first so signatures that cover every header, such as SigV4,
/// include it.
pub struct TracingAuth {
    inner: Arc<dyn AuthProvider>,
    scope: TraceScope,
}

impl TracingAuth {
    pub fn new(inner: Arc<dyn AuthProvider>, scope: TraceScope) -> Self {
        Self { inner, scope }
    }
}

impl AuthProvider for TracingAuth {
    fn name(&self) -> &'static str {
        self.inner.name()
    }

    fn authorize(&self, req: &mut SignableRequest, now_secs: u64) -> Result<(), AuthError> {
        if let Some(context) = self.scope.request_context() {
            req.set_header(TRACEPARENT_HEADER, context.to_string());
        }
        self.inner.authorize(req, now_secs)
    }
}

/// One traced query. IDs are lowercase hex as in `traceparent`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct QuerySpan {
    pub name: String,
    pub trace_id: String,
    pub span_id: String,
    pub parent_span_id: Option<String>,
    pub sampled: bool,
    pub start_micros: u64,
    pub end_micros: u64,
    pub attributes: QueryAttributes,
}

impl QuerySpan {
    /// Returns the `traceparent` context of this span.
    pub fn context(&self) -> Option<TraceContext> {
        let flags = if self.sampled { "01" } else { "00" };
        TraceContext::parse(&format!("00-{}-{}-{flags}", self.trace_id, self.span_id))
    }
}

#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
pub struct QueryAttributes {
    pub node_id: String,
    pub db_id: String,
    pub branch: Option<String>,
    /// The `x-ltx-min-txid` the query waited for.
    pub min_txid: Option<u64>,
    pub tip_txid: Option<u64>,
    pub rows: u64,
    pub changes: u64,
    /// Object-store requests that carried a child of this span.
    pub store_requests: u64,
    pub error: Option<String>,
}

/// Restores the context a query replaced, also when its future is dropped
/// before it finishes.
struct CurrentGuard<'a> {
    scope: &'a TraceScope,
    previous: Option<TraceContext>,
}

impl Drop for CurrentGuard<'_> {
    fn drop(&mut self) {
        self.scope.replace(self.previous.take());
    }
}

/// Runs queries inside a span. Times come from the clock in the node's
/// [`crate::metrics::Telemetry`]; without one, the span starts and ends at
/// the query's `now_ms`.
#[derive(Clone)]
pub struct QueryTracer {
    scope: TraceScope,
    clock: Option<Arc<dyn Clock>>,
    node_id: String,
    db_id: String,
}

impl QueryTracer {
    pub fn new(cfg: &NodeConfig, scope: TraceScope) -> Self {
        Self {
            scope,
            clock: cfg.telemetry.clock.clone(),
            node_id: cfg.node_id.clone(),
            db_id: cfg.db_id.clone(),
        }
    }

    pub fn scope(&self) -> &TraceScope {
        &self.scope
    }

    fn now_micros(&self, now_ms: i64) -> u64 {
        match &self.clock {
            Some(c) => c.now_micros(),
            None => u64::try_from(now_ms).unwrap_or(0).saturating_mul(1000),
        }
    }

    /// Runs [`LtxDatabase::execute_async`] in a child span of `parent`, or in
    /// a new trace when `parent` is `None`.
    #[allow(clippy::too_many_arguments)]
    pub async fn execute<S: AsyncObjectStore + ?Sized>(
        &self,
        db: &mut LtxDatabase,
        store: &S,
        parent: Option<TraceContext>,
        branch: Option<&str>,
        min_txid: Option<u64>,
        sql: &str,
        now_ms: i64,
    ) -> (Result<QueryResult, EngineError>, QuerySpan) {
        let context = self.scope.start(parent);
        let requests_before = self.scope.requests();
        let start_micros = self.now_micros(now_ms);
        let current = CurrentGuard {
            scope: &self.scope,
            previous: self.scope.replace(Some(context)),
        };
        let result = db.execute_async(store, branch, min_txid, sql, now_ms).await;
        drop(current);
        let end_micros = self.now_micros(now_ms).max(start_micros);

        let mut attributes = QueryAttributes {
            node_id: self.node_id.clone(),
            db_id: self.db_id.clone(),
            branch: branch.map(str::to_string),
            min_txid,
            store_requests: self.scope.requests() - requests_before,
            ..QueryAttributes::default()
        };
        match &result {
            Ok(r) => {
                attributes.branch = Some(r.active_branch.clone());
                attributes.tip_txid = Some(r.tip_txid);
                attributes.rows = r.rows.len() as u64;
                attributes.changes = r.changes;
            }
            Err(e) => attributes.error = Some(e.to_string()),
        }
        let span = QuerySpan {
            name: "ltx.query".to_string(),
            trace_id: context.trace_id_hex(),
            span_id: context.span_id_hex(),
            parent_span_id: parent.map(|p| p.span_id_hex()),
            sampled: context.sampled,
            start_micros,
            end_micros,
            attributes,
        };
        (result, span)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::auth::HttpMethod;
    use crate::auth::NoAuth;
    use crate::metrics::Telemetry;
    use crate::store::poll_immediate;
    use crate::store::BoxFuture;
    use crate::store::CasWriteOutcome;
    use crate::store::MemObjectStore;
    use crate::store::ObjectMeta;
    use crate::store::PutCondition;
    use crate::store::StoreError;
    use crate::store::StoredObjectOpt;
    use crate::store::SyncAsAsyncStore;
    use crate::store::SyncObjectStore;
    use std::future::Future;
    use std::sync::atomic::AtomicU64;
    use std::sync::atomic::Ordering;
    use std::task::Context;
    use std::task::Waker;

    /// A store that authorizes each operation like an HTTP store and keeps
    /// the `traceparent` header it would have sent.
    struct HeaderStore {
        inner: MemObjectStore,
        auth: TracingAuth,
        sent: Mutex<Vec<Option<String>>>,
    }

    impl HeaderStore {
        fn send(&self, method: HttpMethod, key: &str) {
            let mut req = SignableRequest::new(method, format!("https://store.test/{key}"));
            self.auth.authorize(&mut req, 0).unwrap();
            self.sent
                .lock()
                .unwrap()
                .push(req.header(TRACEPARENT_HEADER).map(str::to_string));
        }
    }

    impl SyncObjectStore for HeaderStore {
        fn get_with_meta(&self, key: &str) -> Result<StoredObjectOpt, StoreError> {
            self.send(HttpMethod::Get, key);
            self.inner.get_with_meta(key)
        }
        fn get_range(
            &self,
            key: &str,
            offset: u64,
            len: u64,
        ) -> Result<Option<Vec<u8>>, StoreError> {
            self.send(HttpMethod::Get, key);
            self.inner.get_range(key, offset, len)
        }
        fn head(&self, key: &str) -> Result<Option<ObjectMeta>, StoreError> {
            self.send(HttpMethod::Head, key);
            self.inner.head(key)
        }
        fn put_conditional(
            &self,
            key: &str,
            data: Vec<u8>,
            condition: PutCondition,
            now_ms: i64,
        ) -> Result<CasWriteOutcome, StoreError> {
            self.send(HttpMethod::Put, key);
            self.inner.put_conditional(key, data, condition, now_ms)
        }
        fn delete(&self, key: &str) -> Result<(), StoreError> {
            self.send(HttpMethod::Delete, key);
            self.inner.delete(key)
        }
        fn list_prefix(&self, prefix: &str) -> Result<Vec<ObjectMeta>, StoreError> {
            self.send(HttpMethod::Get, prefix);
            self.inner.list_prefix(prefix)
        }
    }

    /// A store whose requests never finish.
    struct PendingStore;

    impl AsyncObjectStore for PendingStore {
        fn get_with_meta<'a>(
            &'a self,
            _key: &'a str,
        ) -> BoxFuture<'a, Result<StoredObjectOpt, StoreError>> {
            Box::pin(std::future::pending())
        }
        fn get_range<'a>(
            &'a self,
            _key: &'a str,
            _offset: u64,
            _len: u64,
        ) -> BoxFuture<'a, Result<Option<Vec<u8>>, StoreError>> {
            Box::pin(std::future::pending())
        }
        fn head<'a>(
            &'a self,
            _key: &'a str,
        ) -> BoxFuture<'a, Result<Option<ObjectMeta>, StoreError>> {
            Box::pin(std::future::pending())
        }
        fn put_conditional<'a>(
            &'a self,
            _key: &'a str,
            _data: Vec<u8>,
            _condition: PutCondition,
            _now_ms: i64,
        ) -> BoxFuture<'a, Result<CasWriteOutcome, StoreError>> {
            Box::pin(std::future::pending())
        }
        fn delete<'a>(&'a self, _key: &'a str) -> BoxFuture<'a, Result<(), StoreError>> {
            Box::pin(std::future::pending())
        }
        fn list_prefix<'a>(
            &'a self,
            _prefix: &'a str,
        ) -> BoxFuture<'a, Result<Vec<ObjectMeta>, StoreError>> {
            Box::pin(std::future::pending())
        }
    }

    struct TickClock(AtomicU64);

    impl Clock for TickClock {
        fn now_micros(&self) -> u64 {
            self.0.fetch_add(250, Ordering::Relaxed)
        }
    }

    #[test]
    fn span_ids_are_deterministic_and_nonzero() {
        let mut a = SpanIds::new(7);
        let mut b = SpanIds::new(7);
        let ids: Vec<[u8; 8]> = (0..1000).map(|_| a.span_id()).collect();
        assert!(ids.iter().all(|id| *id != [0; 8]));
        assert_eq!(ids[0], b.span_id());
        let mut sorted = ids.clone();
        sorted.sort();
        sorted.dedup();
        assert_eq!(sorted.len(), ids.len());
        let root = SpanIds::new(0).root();
        assert!(TraceContext::parse(&root.to_string()).is_some());
    }

    #[test]
    fn tracing_auth_sets_a_child_header_only_inside_a_query() {
        let scope = TraceScope::new(1);
        let auth = TracingAuth::new(Arc::new(NoAuth), scope.clone());
        assert_eq!(auth.name(), "none");

        let mut req = SignableRequest::new(HttpMethod::Get, "https://store.test/a");
        auth.authorize(&mut req, 0).unwrap();
        assert_eq!(req.header(TRACEPARENT_HEADER), None);

        let parent =
            TraceContext::parse("00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01").unwrap();
        scope.replace(Some(parent));
        let mut first = SignableRequest::new(HttpMethod::Get, "https://store.test/a");
        let mut second = SignableRequest::new(HttpMethod::Get, "https://store.test/b");
        auth.authorize(&mut first, 0).unwrap();
        auth.authorize(&mut second, 0).unwrap();
        let first = TraceContext::parse(first.header(TRACEPARENT_HEADER).unwrap()).unwrap();
        let second = TraceContext::parse(second.header(TRACEPARENT_HEADER).unwrap()).unwrap();
        assert_eq!(first.trace_id, parent.trace_id);
        assert_eq!(second.trace_id, parent.trace_id);
        assert_ne!(first.span_id, parent.span_id);
        assert_ne!(first.span_id, second.span_id);
        assert_eq!(scope.requests(), 2);
    }

    #[test]
    fn query_span_records_parent_times_and_min_txid() {
        let scope = TraceScope::new(42);
        let store = HeaderStore {
            inner: MemObjectStore::new(),
            auth: TracingAuth::new(Arc::new(NoAuth), scope.clone()),
            sent: Mutex::new(Vec::new()),
        };
        let adapter = SyncAsAsyncStore(&store);
        let cfg = NodeConfig {
            node_id: "node-a".to_string(),
            db_id: "orders".to_string(),
            telemetry: Telemetry {
                sink: None,
                clock: Some(Arc::new(TickClock(AtomicU64::new(1_000)))),
            },
            ..NodeConfig::default()
        };
        let tracer = QueryTracer::new(&cfg, scope.clone());
        let mut db = LtxDatabase::new_sans_io("traced.db", cfg, 1_000);
        let parent =
            TraceContext::parse("00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01").unwrap();

        let (result, span) = poll_immediate(tracer.execute(
            &mut db,
            &adapter,
            Some(parent),
            Some("main"),
            None,
            "CREATE TABLE t (id INTEGER PRIMARY KEY); INSERT INTO t VALUES (1), (2);",
            1_000,
        ));
        let committed = result.unwrap().tip_txid;
        assert_eq!(span.trace_id, "4bf92f3577b34da6a3ce929d0e0e4736");
        assert_eq!(span.parent_span_id.as_deref(), Some("00f067aa0ba902b7"));
        assert_ne!(span.span_id, "00f067aa0ba902b7");
        assert_eq!(span.start_micros, 1_000);
        assert!(span.end_micros > span.start_micros);
        assert_eq!(span.attributes.node_id, "node-a");
        assert_eq!(span.attributes.db_id, "orders");
        assert_eq!(span.attributes.tip_txid, Some(committed));
        assert_eq!(span.attributes.changes, 2);

        let sent = store.sent.lock().unwrap().clone();
        assert!(!sent.is_empty());
        assert_eq!(span.attributes.store_requests, sent.len() as u64);
        let mut request_spans = Vec::new();
        for header in &sent {
            let ctx =
                TraceContext::parse(header.as_deref().expect("every request is traced")).unwrap();
            assert_eq!(ctx.trace_id_hex(), span.trace_id);
            request_spans.push(ctx.span_id);
        }
        request_spans.sort();
        request_spans.dedup();
        assert_eq!(request_spans.len(), sent.len());
        assert_eq!(scope.current(), None);

        // A read that waits for the write records the txid it waited for.
        let (result, read) = poll_immediate(tracer.execute(
            &mut db,
            &adapter,
            None,
            Some("main"),
            Some(committed),
            "SELECT id FROM t",
            1_000,
        ));
        assert_eq!(result.unwrap().rows.len(), 2);
        assert_eq!(read.attributes.min_txid, Some(committed));
        assert_eq!(read.attributes.rows, 2);
        assert_eq!(read.parent_span_id, None);
        assert_ne!(read.trace_id, span.trace_id);
        assert_eq!(read.context().unwrap().span_id_hex(), read.span_id);

        let (result, stale) = poll_immediate(tracer.execute(
            &mut db,
            &adapter,
            None,
            Some("main"),
            Some(committed + 10),
            "SELECT id FROM t",
            1_000,
        ));
        assert!(matches!(result, Err(EngineError::StaleRead { .. })));
        assert_eq!(stale.attributes.min_txid, Some(committed + 10));
        assert!(stale.attributes.error.is_some());
        let json = serde_json::to_value(&stale).unwrap();
        assert_eq!(json["attributes"]["min_txid"], committed + 10);
    }

    #[test]
    fn a_dropped_query_restores_the_scope() {
        let scope = TraceScope::new(5);
        let cfg = NodeConfig::default();
        let tracer = QueryTracer::new(&cfg, scope.clone());
        let mut db = LtxDatabase::new_sans_io("dropped.db", cfg, 1);
        let mut query = Box::pin(tracer.execute(
            &mut db,
            &PendingStore,
            None,
            Some("main"),
            None,
            "SELECT 1",
            1,
        ));
        let mut cx = Context::from_waker(Waker::noop());
        assert!(query.as_mut().poll(&mut cx).is_pending());
        assert!(scope.current().is_some());
        drop(query);
        assert_eq!(scope.current(), None);
    }

    #[test]
    fn without_a_clock_the_span_uses_now_ms() {
        let store = MemObjectStore::new();
        let adapter = SyncAsAsyncStore(&store);
        let cfg = NodeConfig::default();
        let tracer = QueryTracer::new(&cfg, TraceScope::new(3));
        let mut db = LtxDatabase::new_sans_io("clockless.db", cfg, 5);
        let (result, span) = poll_immediate(tracer.execute(
            &mut db,
            &adapter,
            None,
            Some("main"),
            None,
            "SELECT 1",
            5,
        ));
        result.unwrap();
        assert_eq!((span.start_micros, span.end_micros), (5_000, 5_000));
        assert_eq!(span.attributes.store_requests, 0);
    }
}
