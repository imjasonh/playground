//! A Cloudflare Worker that serves `POST /v1/query` for one ltx-vfs database
//! stored in R2. Callers send the `LTX_AUTH_TOKEN` secret as a bearer token.
//!
//! Each isolate keeps one `EdgeNode` with its own node ID and runs reads on
//! it. With the `LTX_SEQUENCER` Durable Object binding, every write goes to
//! the one `LtxSequencer` instance for the database. Without it, an isolate
//! runs a write itself when no other node holds a live writer lease.

use ltx_vfs::sequencer::NodeConfig;
use ltx_vfs::workers::bindings::now_ms;
use ltx_vfs::workers::bindings::random_bytes;
use ltx_vfs::workers::bindings::serve_query;
use ltx_vfs::workers::bindings::CacheApi;
use ltx_vfs::workers::bindings::WorkerBucket;
use ltx_vfs::workers::bindings::WorkerForwarder;
use ltx_vfs::workers::edge::EdgeNode;
use ltx_vfs::workers::edge::WriteRoute;
use ltx_vfs::workers::r2::R2ObjectStore;
use ltx_vfs::workers::segment_cache::SegmentCacheStore;
use std::cell::OnceCell;
use std::rc::Rc;
use worker::durable_object;
use worker::event;
use worker::Context;
use worker::DurableObject;
use worker::Env;
use worker::Request;
use worker::Response;
use worker::State;

const BUCKET_BINDING: &str = "LTX_BUCKET";
const SEQUENCER_BINDING: &str = "LTX_SEQUENCER";
const TOKEN_SECRET: &str = "LTX_AUTH_TOKEN";

type Store = SegmentCacheStore<R2ObjectStore<WorkerBucket>, CacheApi>;

thread_local! {
    static EDGE_NODE: OnceCell<Rc<EdgeNode>> = const { OnceCell::new() };
}

fn node_config(env: &Env, role: &str) -> worker::Result<NodeConfig> {
    let suffix: String = random_bytes::<8>()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    Ok(NodeConfig {
        node_id: format!("{role}-{suffix}"),
        db_id: env.var("LTX_DB_ID")?.to_string(),
        ..NodeConfig::default()
    })
}

fn store(env: &Env) -> worker::Result<Store> {
    let bucket = R2ObjectStore::new(WorkerBucket(env.bucket(BUCKET_BINDING)?));
    let cache_url = env.var("LTX_CACHE_URL")?.to_string();
    Ok(SegmentCacheStore::new(
        bucket,
        CacheApi::default(),
        cache_url,
    ))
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
            let node = Rc::new(EdgeNode::new(node_config(&env, "edge")?, route, now_ms()));
            EDGE_NODE.with(|cell| cell.get_or_init(|| node).clone())
        }
    };
    let token = env.secret(TOKEN_SECRET)?.to_string();
    serve_query(
        &node,
        &store(&env)?,
        &WorkerForwarder::new(sequencer),
        Some(&token),
        req,
    )
    .await
}

/// The write sequencer for one database. Its state lives in R2, not in
/// Durable Object storage, so a new instance picks up where the last one
/// stopped once the old lease expires or moves.
#[durable_object]
pub struct LtxSequencer {
    env: Env,
    node: OnceCell<EdgeNode>,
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
                let node =
                    EdgeNode::new(node_config(&self.env, "seq")?, WriteRoute::Lease, now_ms());
                self.node.get_or_init(|| node)
            }
        };
        serve_query(
            node,
            &store(&self.env)?,
            &WorkerForwarder::new(None),
            None,
            req,
        )
        .await
    }
}
