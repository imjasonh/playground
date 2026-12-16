//! A Cloudflare Worker that serves `POST /v1/query` for one ltx-vfs database
//! stored in R2. Callers send the `LTX_AUTH_TOKEN` secret as a bearer token.
//!
//! Each isolate keeps one `EdgeNode` with its own node ID and runs reads on
//! it. With the `LTX_SEQUENCER` Durable Object binding, every write goes to
//! the one `LtxSequencer` instance for the database. Without it, an isolate
//! runs a write itself when no other node holds a live writer lease.
//!
//! With the `LTX_METRICS` Analytics Engine binding, each request writes the
//! node's metrics since the last request to that dataset.

use ltx_vfs::metrics::InstrumentedStore;
use ltx_vfs::sequencer::NodeConfig;
use ltx_vfs::workers::analytics::AnalyticsReporter;
use ltx_vfs::workers::bindings::now_ms;
use ltx_vfs::workers::bindings::random_bytes;
use ltx_vfs::workers::bindings::serve_query;
use ltx_vfs::workers::bindings::CacheApi;
use ltx_vfs::workers::bindings::WorkerBucket;
use ltx_vfs::workers::bindings::WorkerClock;
use ltx_vfs::workers::bindings::WorkerForwarder;
use ltx_vfs::workers::edge::EdgeNode;
use ltx_vfs::workers::edge::WriteRoute;
use ltx_vfs::workers::r2::R2ObjectStore;
use ltx_vfs::workers::segment_cache::SegmentCacheStore;
use std::cell::OnceCell;
use std::rc::Rc;
use std::sync::Arc;
use worker::console_warn;
use worker::durable_object;
use worker::event;
use worker::Context;
use worker::DurableObject;
use worker::Env;
use worker::ObjectNamespace;
use worker::Request;
use worker::Response;
use worker::State;

const BUCKET_BINDING: &str = "LTX_BUCKET";
const SEQUENCER_BINDING: &str = "LTX_SEQUENCER";
const TOKEN_SECRET: &str = "LTX_AUTH_TOKEN";
const METRICS_BINDING: &str = "LTX_METRICS";

type Store = SegmentCacheStore<InstrumentedStore<R2ObjectStore<WorkerBucket>>, CacheApi>;

thread_local! {
    static EDGE_NODE: OnceCell<Rc<Node>> = const { OnceCell::new() };
}

/// An `EdgeNode` and the reporter that counts its work.
struct Node {
    edge: EdgeNode,
    metrics: AnalyticsReporter,
}

impl Node {
    fn new(env: &Env, role: &str, route: WriteRoute) -> worker::Result<Self> {
        let suffix: String = random_bytes::<8>()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let node_id = format!("{role}-{suffix}");
        let db_id = env.var("LTX_DB_ID")?.to_string();
        let metrics = AnalyticsReporter::new(db_id.clone(), vec![node_id.clone()]);
        let cfg = NodeConfig {
            node_id,
            db_id,
            telemetry: metrics.telemetry(Some(Arc::new(WorkerClock))),
            ..NodeConfig::default()
        };
        Ok(Self {
            edge: EdgeNode::new(cfg, route, now_ms()),
            metrics,
        })
    }

    fn store(&self, env: &Env) -> worker::Result<Store> {
        let bucket = R2ObjectStore::new(WorkerBucket(env.bucket(BUCKET_BINDING)?));
        let counted = InstrumentedStore::new(
            Arc::new(bucket),
            self.metrics.telemetry(Some(Arc::new(WorkerClock))),
        );
        let cache_url = env.var("LTX_CACHE_URL")?.to_string();
        Ok(SegmentCacheStore::new(
            counted,
            CacheApi::default(),
            cache_url,
        ))
    }

    async fn serve(
        &self,
        env: &Env,
        sequencer: Option<ObjectNamespace>,
        token: Option<&str>,
        req: Request,
    ) -> worker::Result<Response> {
        let response = serve_query(
            &self.edge,
            &self.store(env)?,
            &WorkerForwarder(sequencer),
            token,
            req,
        )
        .await;
        if let Ok(dataset) = env.analytics_engine(METRICS_BINDING) {
            if let Err(e) = self.metrics.report(&dataset) {
                console_warn!("ltx-vfs: writing to {METRICS_BINDING} failed: {e}");
            }
        }
        response
    }
}

#[event(fetch)]
async fn fetch(req: Request, env: Env, _ctx: Context) -> worker::Result<Response> {
    let sequencer = env.durable_object(SEQUENCER_BINDING).ok();
    let node = match EDGE_NODE.with(|cell| cell.get().cloned()) {
        Some(node) => node,
        None => {
            let route = if sequencer.is_some() {
                WriteRoute::Sequencer
            } else {
                WriteRoute::Lease
            };
            let node = Rc::new(Node::new(&env, "edge", route)?);
            EDGE_NODE.with(|cell| cell.get_or_init(|| node).clone())
        }
    };
    let token = env.secret(TOKEN_SECRET)?.to_string();
    node.serve(&env, sequencer, Some(&token), req).await
}

/// The write sequencer for one database. Its state lives in R2, not in
/// Durable Object storage, so a new instance picks up where the last one
/// stopped once the old lease expires or moves.
#[durable_object]
pub struct LtxSequencer {
    env: Env,
    node: OnceCell<Node>,
}

impl DurableObject for LtxSequencer {
    fn new(_state: State, env: Env) -> Self {
        Self {
            env,
            node: OnceCell::new(),
        }
    }

    async fn fetch(&self, req: Request) -> worker::Result<Response> {
        let node = match self.node.get() {
            Some(node) => node,
            None => {
                let node = Node::new(&self.env, "seq", WriteRoute::Lease)?;
                self.node.get_or_init(|| node)
            }
        };
        node.serve(&self.env, None, None, req).await
    }
}
