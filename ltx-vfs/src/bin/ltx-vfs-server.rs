//! Serves one database over the ltx-vfs query protocol (JSON and gRPC) on
//! `$PORT`, for Cloud Run and other container platforms.
//!
//! With the standard `OTEL_*` variables set (see [`ltx_vfs::otlp`]), it
//! exports a span per query, with the store requests under it, and the
//! engine's metrics over OTLP/HTTP, and flushes both when it stops.

use clap::Parser;
use ltx_vfs::cache::Tier2Cache;
use ltx_vfs::cloud_store::open_traced_store_from_uri;
use ltx_vfs::ltx::DEFAULT_PAGE_SIZE;
use ltx_vfs::metrics::InstrumentedStore;
use ltx_vfs::otlp::resource_from_env;
use ltx_vfs::otlp::OtlpConfig;
use ltx_vfs::otlp::OtlpTelemetry;
use ltx_vfs::sequencer::NodeConfig;
use ltx_vfs::server;
use ltx_vfs::server::random_seed;
use ltx_vfs::server::LtxService;
use ltx_vfs::server::Tracing;
use ltx_vfs::store::SyncObjectStore;
use ltx_vfs::tier2_slab::Tier2RingSlab;
use ltx_vfs::trace::SpanSink;
use ltx_vfs::trace::TraceScope;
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
    let node_id = args.node_id.unwrap_or_else(random_node_id);
    let otlp_config = OtlpConfig::from_env()?;
    let otlp = if otlp_config.is_enabled() {
        let resource = resource_from_env("ltx-vfs-server", &node_id);
        Some(Arc::new(OtlpTelemetry::start(&otlp_config, resource)?))
    } else {
        None
    };
    eprintln!(
        "{}",
        json!({
            "message": "telemetry",
            "traces_endpoint": otlp_config.traces_endpoint,
            "metrics_endpoint": otlp_config.metrics_endpoint,
            "flush_each_request": otlp_config.flush_each_request,
        })
    );
    let telemetry = otlp.as_ref().map(|o| o.telemetry()).unwrap_or_default();
    let scope = TraceScope::new(random_seed());
    let mut store = open_traced_store_from_uri(&args.bucket, scope.clone())
        .map_err(|err| format!("open bucket: {err}"))?;
    if telemetry.sink.is_some() {
        store =
            Arc::new(InstrumentedStore::new(store, telemetry.clone())) as Arc<dyn SyncObjectStore>;
    }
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
        node_id,
        db_id: args.db,
        tier2_bytes: args.tier2_bytes,
        advertise_url: args.advertise_url,
        tier2_cache,
        telemetry,
        ..NodeConfig::default()
    };
    let node_id = cfg.node_id.clone();
    let advertise_url = cfg.advertise_url.clone();
    let tracing = Tracing {
        scope,
        spans: otlp.clone().map(|o| o as Arc<dyn SpanSink>),
    };
    let service = LtxService::open_traced(cfg, store, tracing)
        .map_err(|err| format!("open database: {err}"))?;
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
    let served = server::serve(listener, service, shutdown_signal()).await;
    // Cloud Run sends SIGTERM and allows 10 seconds before SIGKILL; export
    // what's buffered before exiting.
    if let Some(otlp) = otlp {
        let _ = tokio::task::spawn_blocking(move || otlp.shutdown()).await;
    }
    served.map_err(|err| format!("serve: {err}"))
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
