//! Serves one database over the ltx-vfs query protocol (JSON and gRPC) on
//! `$PORT`, for Cloud Run and other container platforms.

use clap::Parser;
use ltx_vfs::cache::Tier2Cache;
use ltx_vfs::cloud_store::open_store_from_uri;
use ltx_vfs::ltx::DEFAULT_PAGE_SIZE;
use ltx_vfs::sequencer::NodeConfig;
use ltx_vfs::server;
use ltx_vfs::server::AttachAllowlist;
use ltx_vfs::server::LtxService;
use ltx_vfs::tier2_slab::Tier2RingSlab;
use ring::rand::SecureRandom;
use ring::rand::SystemRandom;
use serde_json::json;
use std::net::Ipv4Addr;
use std::process::ExitCode;
use std::sync::Arc;
use tokio::net::TcpListener;

#[derive(Parser)]
#[command(
    name = "ltx-vfs-server",
    about = "Serve one ltx-vfs database over HTTP and gRPC"
)]
struct Args {
    /// Bucket URI (`gs://bucket[/prefix]`, `s3://bucket[/prefix]`, or
    /// `memory://`) or a directory.
    #[arg(long, env = "LTX_BUCKET")]
    bucket: String,

    /// Database ID in the bucket.
    #[arg(long, env = "LTX_DB", default_value = "app")]
    db: String,

    /// Node ID, unique among the nodes that share the bucket. Defaults to a
    /// random ID.
    #[arg(long, env = "LTX_NODE_ID")]
    node_id: Option<String>,

    /// Base URL where other nodes reach this one, written into the leases it
    /// holds so that they forward writes here.
    #[arg(long, env = "LTX_ADVERTISE_URL")]
    advertise_url: Option<String>,

    /// TCP port to listen on.
    #[arg(long, env = "PORT", default_value_t = 8080)]
    port: u16,

    /// Bytes of Tier 2 page cache.
    #[arg(long, env = "LTX_TIER2_BYTES", default_value_t = 64 * 1024 * 1024)]
    tier2_bytes: usize,

    /// File for a memory-mapped Tier 2 ring slab that survives restarts. When
    /// unset, Tier 2 lives on the heap.
    #[arg(long, env = "LTX_TIER2_SLAB")]
    tier2_slab: Option<String>,

    /// Other databases that queries may `ATTACH`, as comma-separated
    /// `bucket/db` pairs, such as `gs://other-bucket/reports`. Queries may
    /// always attach the served database.
    #[arg(long, env = "LTX_ATTACH_ALLOW", default_value = "")]
    attach_allow: AttachAllowlist,
}

fn random_node_id() -> String {
    let mut bytes = [0u8; 6];
    SystemRandom::new()
        .fill(&mut bytes)
        .expect("system random source");
    let hex: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
    format!("node-{hex}")
}

async fn shutdown_signal() {
    let ctrl_c = async {
        if tokio::signal::ctrl_c().await.is_err() {
            std::future::pending::<()>().await;
        }
    };
    #[cfg(unix)]
    let terminate = async {
        match tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate()) {
            Ok(mut signal) => {
                signal.recv().await;
            }
            Err(_) => std::future::pending::<()>().await,
        }
    };
    #[cfg(not(unix))]
    let terminate = std::future::pending::<()>();
    tokio::select! {
        () = ctrl_c => {}
        () = terminate => {}
    }
}

async fn run(args: Args) -> Result<(), String> {
    let store = open_store_from_uri(&args.bucket).map_err(|err| format!("open bucket: {err}"))?;
    let tier2_cache = match &args.tier2_slab {
        Some(path) => {
            let (slab, recovery) = Tier2RingSlab::open_with_recovery(
                path,
                args.tier2_bytes,
                DEFAULT_PAGE_SIZE as usize,
            )
            .map_err(|err| format!("open Tier 2 slab {path}: {err}"))?;
            eprintln!(
                "{}",
                json!({
                    "message": "opened Tier 2 slab",
                    "path": path,
                    "recovered": recovery.recovered,
                    "discarded": recovery.discarded,
                })
            );
            Some(Arc::new(slab) as Arc<dyn Tier2Cache>)
        }
        None => None,
    };
    let cfg = NodeConfig {
        node_id: args.node_id.unwrap_or_else(random_node_id),
        db_id: args.db,
        tier2_bytes: args.tier2_bytes,
        advertise_url: args.advertise_url,
        tier2_cache,
        ..NodeConfig::default()
    };
    let node_id = cfg.node_id.clone();
    let advertise_url = cfg.advertise_url.clone();
    let attach = args.attach_allow.allow(args.bucket, cfg.db_id.clone());
    let service =
        LtxService::open(cfg, store, attach).map_err(|err| format!("open database: {err}"))?;
    let listener = TcpListener::bind((Ipv4Addr::UNSPECIFIED, args.port))
        .await
        .map_err(|err| format!("listen on port {}: {err}", args.port))?;
    eprintln!(
        "{}",
        json!({
            "message": "serving",
            "port": args.port,
            "node_id": node_id,
            "advertise_url": advertise_url,
        })
    );
    server::serve(listener, service, shutdown_signal())
        .await
        .map_err(|err| format!("serve: {err}"))
}

#[tokio::main]
async fn main() -> ExitCode {
    match run(Args::parse()).await {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("{}", json!({ "severity": "ERROR", "message": err }));
            ExitCode::FAILURE
        }
    }
}
