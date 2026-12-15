use super::grpc::metadata_txid;
use super::grpc::proto;
use super::grpc::status_error_code;
use super::grpc::QueryClient;
use super::http::HEALTH_PATH;
use super::*;
use crate::engine::SqlValue;
use crate::protocol::ErrorCode;
use crate::protocol::ErrorResponse;
use crate::protocol::QueryRequest;
use crate::protocol::QueryResponse;
use crate::protocol::TraceContext;
use crate::protocol::WireValue;
use crate::protocol::FORWARDED_HEADER;
use crate::protocol::MIN_TXID_HEADER;
use crate::protocol::TRACEPARENT_HEADER;
use crate::protocol::TXID_HEADER;
use crate::sequencer::NodeConfig;
use crate::store::FsObjectStore;
use crate::store::MemObjectStore;
use crate::store::SyncObjectStore;
use axum::http::HeaderMap;
use axum::routing::post;
use axum::Json;
use axum::Router;
use std::net::SocketAddr;
use std::path::Path;
use std::sync::Arc;
use std::sync::Mutex;
use std::time::Duration;
use tokio::sync::oneshot;

struct Node {
    url: String,
    _stop: oneshot::Sender<()>,
}

async fn listen() -> (TcpListener, String) {
    let listener = TcpListener::bind(SocketAddr::from(([127, 0, 0, 1], 0)))
        .await
        .unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    (listener, url)
}

async fn open_service(
    node_id: &str,
    advertise_url: Option<String>,
    store: Arc<dyn SyncObjectStore>,
    attach: AttachAllowlist,
    query_timeout: Duration,
) -> LtxService {
    let cfg = NodeConfig {
        node_id: node_id.to_string(),
        db_id: "app".to_string(),
        lease_ttl_ms: 60_000,
        advertise_url,
        ..NodeConfig::default()
    };
    tokio::task::spawn_blocking(move || {
        LtxService::open_with_query_timeout(cfg, store, attach, query_timeout)
    })
    .await
    .unwrap()
    .unwrap()
}

fn serve_node(listener: TcpListener, url: String, service: LtxService) -> Node {
    let (stop, stopped) = oneshot::channel::<()>();
    tokio::spawn(serve(listener, service, async {
        let _ = stopped.await;
    }));
    Node { url, _stop: stop }
}

async fn start_node_on(
    listener: TcpListener,
    url: String,
    node_id: &str,
    advertise_url: Option<String>,
    store: Arc<dyn SyncObjectStore>,
) -> Node {
    let service = open_service(
        node_id,
        advertise_url,
        store,
        AttachAllowlist::default(),
        Duration::from_secs(25),
    )
    .await;
    serve_node(listener, url, service)
}

async fn start_node(node_id: &str, store: Arc<dyn SyncObjectStore>) -> Node {
    let (listener, url) = listen().await;
    let advertise_url = Some(url.clone());
    start_node_on(listener, url, node_id, advertise_url, store).await
}

struct Reply {
    status: u16,
    txid: Option<u64>,
    body: String,
}

impl Reply {
    fn ok(&self) -> QueryResponse {
        assert_eq!(self.status, 200, "body: {}", self.body);
        let response: QueryResponse = serde_json::from_str(&self.body).unwrap();
        assert_eq!(self.txid, Some(response.txid));
        response
    }

    fn error(&self) -> ErrorResponse {
        assert_ne!(self.status, 200, "body: {}", self.body);
        assert!(self.txid.is_some(), "missing {TXID_HEADER}");
        serde_json::from_str(&self.body).unwrap()
    }
}

async fn post_body(
    url: &str,
    path: &str,
    body: String,
    headers: &[(&'static str, String)],
) -> Reply {
    let url = format!("{url}{path}");
    let headers = headers.to_vec();
    tokio::task::spawn_blocking(move || {
        let mut req = ureq::post(&url).set("content-type", "application/json");
        for (name, value) in &headers {
            req = req.set(name, value);
        }
        let response = match req.send_string(&body) {
            Ok(r) | Err(ureq::Error::Status(_, r)) => r,
            Err(err) => panic!("POST {url}: {err}"),
        };
        Reply {
            status: response.status(),
            txid: response.header(TXID_HEADER).map(|v| v.parse().unwrap()),
            body: response.into_string().unwrap(),
        }
    })
    .await
    .unwrap()
}

async fn sql(url: &str, sql: &str, headers: &[(&'static str, String)]) -> Reply {
    let body = serde_json::json!({ "sql": sql }).to_string();
    post_body(url, QUERY_PATH, body, headers).await
}

fn values(response: &QueryResponse) -> Vec<Vec<SqlValue>> {
    response
        .rows
        .iter()
        .map(|row| row.iter().map(|WireValue(v)| v.clone()).collect())
        .collect()
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn follower_forwards_writes_to_the_leader_and_reads_its_own_write() {
    let dir = tempfile::tempdir().unwrap();
    let store: Arc<dyn SyncObjectStore> = Arc::new(FsObjectStore::new(dir.path()).unwrap());
    let leader = start_node("node-a", Arc::clone(&store)).await;
    let follower = start_node("node-b", Arc::clone(&store)).await;

    let created = sql(
        &leader.url,
        "CREATE TABLE t(id INTEGER PRIMARY KEY, v TEXT)",
        &[],
    )
    .await
    .ok();
    assert!(created.txid > 0);

    let written = sql(&follower.url, "INSERT INTO t(v) VALUES ('from-b')", &[])
        .await
        .ok();
    assert_eq!(written.changes, 1);
    assert!(written.txid > created.txid);

    let read = sql(
        &follower.url,
        "SELECT v FROM t",
        &[(MIN_TXID_HEADER, written.txid.to_string())],
    )
    .await
    .ok();
    assert!(read.txid >= written.txid);
    assert_eq!(values(&read), vec![vec![SqlValue::Text("from-b".into())]]);

    let on_leader = sql(&leader.url, "SELECT count(*) FROM t", &[]).await.ok();
    assert_eq!(values(&on_leader), vec![vec![SqlValue::Integer(1)]]);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn forwarding_back_to_the_same_node_is_refused() {
    let store: Arc<dyn SyncObjectStore> = Arc::new(MemObjectStore::new());
    let (listener_b, url_b) = listen().await;
    let (listener_a, url_a) = listen().await;
    // Node A advertises node B's URL, so B forwards writes to itself.
    let a = start_node_on(
        listener_a,
        url_a,
        "node-a",
        Some(url_b.clone()),
        Arc::clone(&store),
    )
    .await;
    let b = start_node_on(
        listener_b,
        url_b.clone(),
        "node-b",
        Some(url_b),
        Arc::clone(&store),
    )
    .await;
    sql(&a.url, "CREATE TABLE t(v)", &[]).await.ok();

    let reply = sql(&b.url, "INSERT INTO t VALUES (1)", &[]).await;
    assert_eq!(reply.status, 508);
    let error = reply.error();
    assert_eq!(error.code, ErrorCode::LoopDetected);
    assert!(error.message.contains("node-b"), "{}", error.message);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn a_query_that_already_passed_through_the_node_is_refused() {
    let node = start_node("node-a", Arc::new(MemObjectStore::new())).await;
    let reply = sql(
        &node.url,
        "SELECT 1",
        &[(FORWARDED_HEADER, "node-x, node-a".to_string())],
    )
    .await;
    assert_eq!(reply.status, 508);
    assert_eq!(reply.error().code, ErrorCode::LoopDetected);
}

#[derive(Default)]
struct Captured {
    headers: Vec<HeaderMap>,
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn forwarded_queries_carry_the_hop_a_child_span_and_the_min_txid() {
    let captured = Arc::new(Mutex::new(Captured::default()));
    let (fake_listener, fake_url) = listen().await;
    let record = Arc::clone(&captured);
    let fake_leader = Router::new().route(
        QUERY_PATH,
        post(move |headers: HeaderMap| async move {
            record.lock().unwrap().headers.push(headers);
            (
                [(TXID_HEADER, "42")],
                Json(serde_json::json!({
                    "columns": [], "rows": [], "changes": 1, "txid": 42, "branch": "main"
                })),
            )
        }),
    );
    tokio::spawn(async move { axum::serve(fake_listener, fake_leader).await });

    let store: Arc<dyn SyncObjectStore> = Arc::new(MemObjectStore::new());
    let (listener_a, url_a) = listen().await;
    let a = start_node_on(
        listener_a,
        url_a,
        "node-a",
        Some(fake_url),
        Arc::clone(&store),
    )
    .await;
    let b = start_node("node-b", Arc::clone(&store)).await;
    let created = sql(&a.url, "CREATE TABLE t(v)", &[]).await.ok();

    let incoming = TraceContext::new_root([7; 24]);
    let reply = sql(
        &b.url,
        "INSERT INTO t VALUES (1)",
        &[
            (TRACEPARENT_HEADER, incoming.to_string()),
            (MIN_TXID_HEADER, created.txid.to_string()),
        ],
    )
    .await
    .ok();
    assert_eq!(reply.txid, 42);

    let headers = captured.lock().unwrap().headers.pop().unwrap();
    let header = |name: &str| headers.get(name).unwrap().to_str().unwrap().to_string();
    assert_eq!(header(FORWARDED_HEADER), "node-b");
    assert_eq!(header(MIN_TXID_HEADER), created.txid.to_string());
    let child = TraceContext::parse(&header(TRACEPARENT_HEADER)).unwrap();
    assert_eq!(child.trace_id, incoming.trace_id);
    assert_ne!(child.span_id, incoming.span_id);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn errors_carry_the_txid_and_protocol_codes() {
    let node = start_node("node-a", Arc::new(MemObjectStore::new())).await;
    let created = sql(&node.url, "CREATE TABLE t(v)", &[]).await.ok();

    let stale = sql(
        &node.url,
        "SELECT * FROM t",
        &[(MIN_TXID_HEADER, (created.txid + 1000).to_string())],
    )
    .await;
    assert_eq!(stale.status, 503);
    assert_eq!(stale.txid, Some(created.txid));
    assert_eq!(stale.error().code, ErrorCode::StaleRead);

    let bad_sql = sql(&node.url, "SELEC nonsense", &[]).await;
    assert_eq!(bad_sql.status, 400);
    assert_eq!(bad_sql.txid, Some(created.txid));
    assert_eq!(bad_sql.error().code, ErrorCode::BadRequest);

    let bad_json = post_body(&node.url, QUERY_PATH, "{".to_string(), &[]).await;
    assert_eq!(bad_json.status, 400);
    assert_eq!(bad_json.error().code, ErrorCode::BadRequest);

    let bad_header = sql(&node.url, "SELECT 1", &[(MIN_TXID_HEADER, "x".into())]).await;
    assert_eq!(bad_header.error().code, ErrorCode::BadRequest);

    let missing = post_body(
        &node.url,
        QUERY_PATH,
        serde_json::json!({ "sql": "SELECT 1", "branch": "nope" }).to_string(),
        &[],
    )
    .await;
    assert_eq!(missing.status, 404);
    assert_eq!(missing.error().code, ErrorCode::NotFound);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn a_request_that_leaves_a_transaction_open_is_rolled_back() {
    let node = start_node("node-a", Arc::new(MemObjectStore::new())).await;
    let created = sql(&node.url, "CREATE TABLE t(v)", &[]).await.ok();

    let open = sql(&node.url, "BEGIN; INSERT INTO t VALUES (1)", &[]).await;
    assert_eq!(open.status, 400);
    assert_eq!(open.error().code, ErrorCode::BadRequest);

    let after = sql(&node.url, "INSERT INTO t VALUES (2)", &[]).await.ok();
    assert_eq!(after.txid, created.txid + 1);
    let rows = sql(&node.url, "SELECT v FROM t", &[]).await.ok();
    assert_eq!(values(&rows), vec![vec![SqlValue::Integer(2)]]);

    let committed = sql(&node.url, "BEGIN; INSERT INTO t VALUES (3); COMMIT", &[])
        .await
        .ok();
    assert_eq!(committed.txid, after.txid + 1);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn a_request_cannot_change_the_session_of_the_next_one() {
    let node = start_node("node-a", Arc::new(MemObjectStore::new())).await;
    let created = sql(&node.url, "CREATE TABLE t(v)", &[]).await.ok();

    sql(&node.url, "PRAGMA query_only = 1", &[]).await.ok();
    sql(&node.url, "PRAGMA foreign_keys = 0", &[]).await.ok();
    sql(&node.url, "ATTACH DATABASE ':memory:' AS scratch", &[])
        .await
        .ok();
    sql(&node.url, "CREATE TEMP TABLE scratch_t(x)", &[])
        .await
        .ok();

    let write = sql(&node.url, "INSERT INTO t VALUES (1)", &[]).await.ok();
    assert_eq!(write.txid, created.txid + 1);

    let state = sql(
        &node.url,
        "SELECT (SELECT count(*) FROM pragma_database_list WHERE name = 'scratch'), \
         (SELECT count(*) FROM sqlite_temp_schema), \
         (SELECT foreign_keys FROM pragma_foreign_keys)",
        &[],
    )
    .await
    .ok();
    assert_eq!(
        values(&state),
        vec![vec![
            SqlValue::Integer(0),
            SqlValue::Integer(0),
            SqlValue::Integer(1)
        ]]
    );

    let failed_in_transaction =
        sql(&node.url, "BEGIN; INSERT INTO t VALUES (2); SELEC 1", &[]).await;
    assert_eq!(failed_in_transaction.status, 400);
    let rows = sql(&node.url, "SELECT v FROM t", &[]).await.ok();
    assert_eq!(values(&rows), vec![vec![SqlValue::Integer(1)]]);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn temp_objects_are_dropped_after_a_request_that_made_the_connection_read_only() {
    let node = start_node("node-a", Arc::new(MemObjectStore::new())).await;
    let created = sql(&node.url, "CREATE TABLE t(v)", &[]).await.ok();

    sql(
        &node.url,
        "CREATE TEMP TABLE scratch_t(x); PRAGMA query_only = 1",
        &[],
    )
    .await
    .ok();

    let state = sql(
        &node.url,
        "SELECT (SELECT count(*) FROM sqlite_temp_schema), \
         (SELECT query_only FROM pragma_query_only)",
        &[],
    )
    .await
    .ok();
    assert_eq!(
        values(&state),
        vec![vec![SqlValue::Integer(0), SqlValue::Integer(0)]]
    );
    let write = sql(&node.url, "INSERT INTO t VALUES (1)", &[]).await.ok();
    assert_eq!(write.txid, created.txid + 1);
}

const RUNAWAY_SQL: &str =
    "WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c) SELECT count(*) FROM c";

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn a_runaway_query_stops_at_the_time_limit() {
    let store = Arc::new(MemObjectStore::new());
    let service = open_service(
        "node-a",
        None,
        store,
        AttachAllowlist::default(),
        Duration::from_millis(200),
    )
    .await;
    let (listener, url) = listen().await;
    let node = serve_node(listener, url, service);
    let created = sql(&node.url, "CREATE TABLE t(v)", &[]).await.ok();

    let runaway = sql(
        &node.url,
        &format!("BEGIN; INSERT INTO t VALUES (1); {RUNAWAY_SQL}"),
        &[],
    )
    .await;
    assert_eq!(runaway.status, 400);
    let error = runaway.error();
    assert_eq!(error.code, ErrorCode::BadRequest);
    assert!(
        error.message.contains("ran longer than"),
        "{}",
        error.message
    );

    let write = sql(&node.url, "INSERT INTO t VALUES (2)", &[]).await.ok();
    assert_eq!(write.txid, created.txid + 1);
    let rows = sql(&node.url, "SELECT v FROM t", &[]).await.ok();
    assert_eq!(values(&rows), vec![vec![SqlValue::Integer(2)]]);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn a_query_whose_caller_gave_up_does_not_run() {
    let store = Arc::new(MemObjectStore::new());
    let service = open_service(
        "node-a",
        None,
        store,
        AttachAllowlist::default(),
        Duration::from_millis(300),
    )
    .await;
    let query = |sql: &str| QueryRequest {
        sql: sql.to_string(),
        branch: None,
    };
    let no_headers = |_: &str| None;
    service
        .query(query("CREATE TABLE t(v)"), no_headers)
        .await
        .unwrap();

    let runaway = tokio::spawn({
        let service = service.clone();
        async move { service.query(query(RUNAWAY_SQL), no_headers).await }
    });
    tokio::time::sleep(Duration::from_millis(50)).await;
    let abandoned = tokio::time::timeout(
        Duration::from_millis(50),
        service.query(query("INSERT INTO t VALUES (1)"), no_headers),
    )
    .await;
    assert!(abandoned.is_err(), "the insert finished during the runaway");
    runaway.await.unwrap().unwrap_err();

    let rows = service
        .query(query("SELECT count(*) FROM t"), no_headers)
        .await
        .unwrap();
    assert_eq!(values(&rows), vec![vec![SqlValue::Integer(0)]]);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn health_check_reports_the_node() {
    let node = start_node("node-a", Arc::new(MemObjectStore::new())).await;
    let url = format!("{}{HEALTH_PATH}", node.url);
    let (status, body) = tokio::task::spawn_blocking(move || {
        let response = ureq::get(&url).call().unwrap();
        (response.status(), response.into_string().unwrap())
    })
    .await
    .unwrap();
    assert_eq!(status, 200);
    let body: serde_json::Value = serde_json::from_str(&body).unwrap();
    assert_eq!(body["status"], "ok");
    assert_eq!(body["node_id"], "node-a");
}

fn grpc_request(sql: &str, min_txid: Option<u64>) -> tonic::Request<proto::QueryRequest> {
    let mut request = tonic::Request::new(proto::QueryRequest {
        sql: sql.to_string(),
        branch: None,
    });
    if let Some(min_txid) = min_txid {
        request
            .metadata_mut()
            .insert(MIN_TXID_HEADER, min_txid.to_string().parse().unwrap());
    }
    request
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn grpc_query_matches_the_json_protocol() {
    let store: Arc<dyn SyncObjectStore> = Arc::new(MemObjectStore::new());
    let leader = start_node("node-a", Arc::clone(&store)).await;
    let follower = start_node("node-b", Arc::clone(&store)).await;
    let mut a = QueryClient::connect(leader.url.clone()).await.unwrap();
    let mut b = QueryClient::connect(follower.url.clone()).await.unwrap();

    a.query(grpc_request("CREATE TABLE t(i, r, s, x, n)", None))
        .await
        .unwrap();
    let insert = b
        .query(grpc_request(
            "INSERT INTO t VALUES (-5, 1.5, 'text', x'00ff', NULL)",
            None,
        ))
        .await
        .unwrap();
    let txid = metadata_txid(insert.metadata()).unwrap();
    assert_eq!(insert.get_ref().txid, txid);
    assert_eq!(insert.get_ref().changes, 1);

    let select = b
        .query(grpc_request("SELECT i, r, s, x, n FROM t", Some(txid)))
        .await
        .unwrap()
        .into_inner();
    assert_eq!(select.columns, ["i", "r", "s", "x", "n"]);
    assert_eq!(select.branch, "main");
    let row: Vec<SqlValue> = select.rows[0]
        .values
        .iter()
        .cloned()
        .map(SqlValue::from)
        .collect();
    assert_eq!(
        row,
        [
            SqlValue::Integer(-5),
            SqlValue::Real(1.5),
            SqlValue::Text("text".into()),
            SqlValue::Blob(vec![0, 255]),
            SqlValue::Null,
        ]
    );

    let status = b
        .query(grpc_request("SELECT 1", Some(txid + 1000)))
        .await
        .unwrap_err();
    assert_eq!(status.code(), tonic::Code::Unavailable);
    assert_eq!(status_error_code(&status), Some(ErrorCode::StaleRead));
    assert_eq!(metadata_txid(status.metadata()), Some(txid));
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn grpc_bad_min_txid_carries_the_error_code_and_txid() {
    let node = start_node("node-a", Arc::new(MemObjectStore::new())).await;
    let created = sql(&node.url, "CREATE TABLE t(v)", &[]).await.ok();
    let mut client = QueryClient::connect(node.url.clone()).await.unwrap();

    let mut request = grpc_request("SELECT 1", None);
    request
        .metadata_mut()
        .insert(MIN_TXID_HEADER, "x".parse().unwrap());
    let status = client.query(request).await.unwrap_err();
    assert_eq!(status.code(), tonic::Code::InvalidArgument);
    assert_eq!(status_error_code(&status), Some(ErrorCode::BadRequest));
    assert_eq!(metadata_txid(status.metadata()), Some(created.txid));
}

/// A node whose database lives in `main` and that may also attach the
/// `reports` database in `allowed`.
async fn start_attach_node(main: &Path, allowed: &Path) -> Node {
    let store: Arc<dyn SyncObjectStore> = Arc::new(FsObjectStore::new(main).unwrap());
    let attach = AttachAllowlist::default()
        .allow(bucket(main), "app")
        .allow(bucket(allowed), "reports");
    let service = open_service("node-a", None, store, attach, Duration::from_secs(25)).await;
    let (listener, url) = listen().await;
    serve_node(listener, url, service)
}

fn bucket(dir: &Path) -> String {
    dir.to_str().unwrap().to_string()
}

/// `ATTACH` statements that the node in [`start_attach_node`] refuses: another
/// bucket, another database, and a local file.
fn refused_attaches(allowed: &Path, other: &Path, local: &Path) -> Vec<String> {
    let (allowed, other, local) = (bucket(allowed), bucket(other), bucket(local));
    vec![
        format!("ATTACH 'file:reports.db?bucket={other}&db=reports' AS r"),
        format!("ATTACH 'file:secret.db?bucket={allowed}&db=secret' AS r"),
        format!("ATTACH 'file:{local}/local.db?vfs=unix' AS r"),
    ]
}

fn assert_refused(reply: &Reply) {
    assert_eq!(reply.status, 400, "body: {}", reply.body);
    let error = reply.error();
    assert_eq!(error.code, ErrorCode::BadRequest);
    assert!(error.message.contains("ATTACH"), "{}", error.message);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn attach_opens_only_allowed_databases() {
    let (main, allowed, other, local) = (
        tempfile::tempdir().unwrap(),
        tempfile::tempdir().unwrap(),
        tempfile::tempdir().unwrap(),
        tempfile::tempdir().unwrap(),
    );
    let node = start_attach_node(main.path(), allowed.path()).await;
    sql(
        &node.url,
        "CREATE TABLE t(v); INSERT INTO t VALUES (1)",
        &[],
    )
    .await
    .ok();

    for statement in refused_attaches(allowed.path(), other.path(), local.path()) {
        let reply = sql(&node.url, &format!("{statement}; SELECT 1"), &[]).await;
        assert_refused(&reply);
    }
    let message = sql(
        &node.url,
        &refused_attaches(allowed.path(), other.path(), local.path())[1],
        &[],
    )
    .await
    .error()
    .message;
    assert!(message.contains("LTX_ATTACH_ALLOW"), "{message}");

    let reports = sql(
        &node.url,
        &format!(
            "ATTACH 'file:reports.db?bucket={}&db=reports' AS r; \
             CREATE TABLE r.totals(n); INSERT INTO r.totals VALUES (7); \
             SELECT n FROM r.totals",
            bucket(allowed.path())
        ),
        &[],
    )
    .await
    .ok();
    assert_eq!(values(&reports), vec![vec![SqlValue::Integer(7)]]);

    let itself = sql(
        &node.url,
        &format!(
            "ATTACH 'file:app.db?bucket={}' AS itself; SELECT v FROM itself.t",
            bucket(main.path())
        ),
        &[],
    )
    .await
    .ok();
    assert_eq!(values(&itself), vec![vec![SqlValue::Integer(1)]]);
    let scratch = sql(
        &node.url,
        "ATTACH '' AS scratch; CREATE TABLE scratch.s(x); SELECT count(*) FROM scratch.s",
        &[],
    )
    .await
    .ok();
    assert_eq!(values(&scratch), vec![vec![SqlValue::Integer(0)]]);
    let own = sql(
        &node.url,
        "INSERT INTO t VALUES (2); SELECT count(*) FROM t",
        &[],
    )
    .await
    .ok();
    assert_eq!(values(&own), vec![vec![SqlValue::Integer(2)]]);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn attach_restrictions_have_no_way_around() {
    let (main, allowed, local) = (
        tempfile::tempdir().unwrap(),
        tempfile::tempdir().unwrap(),
        tempfile::tempdir().unwrap(),
    );
    let node = start_attach_node(main.path(), allowed.path()).await;
    sql(&node.url, "CREATE TABLE t(v)", &[]).await.ok();
    let local_file = local.path().join("local.db");
    let file = bucket(&local_file);
    let allowed = bucket(allowed.path());

    for statement in [
        // An encoded or repeated vfs= parameter, or a repeated bucket=.
        format!("ATTACH 'file:{file}?vfs=%75nix' AS l"),
        format!("ATTACH 'file:reports.db?bucket={allowed}&db=reports&vfs=ltx&vfs=unix' AS l"),
        format!("ATTACH 'file:reports.db?bucket={allowed}&bucket=/tmp&db=reports' AS l"),
        // A temporary database on the local file system.
        "ATTACH 'file:?vfs=unix' AS l".to_string(),
        // A file name that isn't a string literal.
        format!("ATTACH 'file:' || '{file}?vfs=unix' AS l"),
        // VACUUM INTO attaches its target.
        format!("VACUUM INTO 'file:{file}?vfs=unix'"),
        // Pragmas don't turn the check off.
        format!("PRAGMA trusted_schema = 1; PRAGMA temp_store = FILE; ATTACH 'file:{file}?vfs=unix' AS l"),
    ] {
        let reply = sql(&node.url, &statement, &[]).await;
        assert_refused(&reply);
    }
    for statement in [
        // ATTACH isn't a statement that a trigger, temporary or not, can run.
        format!("CREATE TEMP TRIGGER a AFTER INSERT ON t BEGIN ATTACH '{file}' AS l; END"),
        format!("CREATE TRIGGER a AFTER INSERT ON t BEGIN ATTACH '{file}' AS l; END"),
        // The function that ATTACH runs is internal.
        format!("SELECT sqlite_attach('file:{file}?vfs=unix', 'l', NULL)"),
    ] {
        let reply = sql(&node.url, &statement, &[]).await;
        assert_eq!(reply.status, 400, "{statement}: {}", reply.body);
    }
    assert!(!local_file.exists());
    assert_eq!(std::fs::read_dir(local.path()).unwrap().count(), 0);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn grpc_attach_opens_only_allowed_databases() {
    let (main, allowed, other, local) = (
        tempfile::tempdir().unwrap(),
        tempfile::tempdir().unwrap(),
        tempfile::tempdir().unwrap(),
        tempfile::tempdir().unwrap(),
    );
    let node = start_attach_node(main.path(), allowed.path()).await;
    let mut client = QueryClient::connect(node.url.clone()).await.unwrap();
    client
        .query(grpc_request("CREATE TABLE t(v)", None))
        .await
        .unwrap();

    for statement in refused_attaches(allowed.path(), other.path(), local.path()) {
        let status = client
            .query(grpc_request(&statement, None))
            .await
            .unwrap_err();
        assert_eq!(status.code(), tonic::Code::InvalidArgument, "{statement}");
        assert_eq!(status_error_code(&status), Some(ErrorCode::BadRequest));
        assert!(status.message().contains("ATTACH"), "{}", status.message());
    }

    let reports = client
        .query(grpc_request(
            &format!(
                "ATTACH 'file:reports.db?bucket={}&db=reports' AS r; SELECT count(*) FROM r.sqlite_schema",
                bucket(allowed.path())
            ),
            None,
        ))
        .await
        .unwrap()
        .into_inner();
    assert_eq!(reports.rows.len(), 1);
    client
        .query(grpc_request("INSERT INTO t VALUES (1)", None))
        .await
        .unwrap();
    assert_eq!(std::fs::read_dir(local.path()).unwrap().count(), 0);
}
