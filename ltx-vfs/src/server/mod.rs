//! A network service in front of one database: the JSON query protocol of
//! [`crate::protocol`], the same `Query` call over gRPC, and a health check,
//! all on one port.
//!
//! Each node owns its database on a dedicated thread (see
//! [`DatabaseHandle`]). A node that receives a write while another live node
//! holds the branch's lease forwards the query to that node's advertised URL.

pub mod grpc;
mod http;
mod service;
#[cfg(test)]
mod tests;

pub use http::HEALTH_PATH;
pub use service::random_seed;
pub use service::DatabaseHandle;
pub use service::LtxService;
pub use service::QueryContext;
pub use service::QueryFailure;
pub use service::Tracing;

use crate::protocol::QUERY_PATH;
use axum::routing::get;
use axum::routing::post;
use axum::Router;
use std::future::Future;
use std::io;
use tokio::net::TcpListener;

/// Returns the routes for `service`: [`QUERY_PATH`], [`HEALTH_PATH`], and
/// [`grpc::QUERY_METHOD_PATH`].
pub fn router(service: LtxService) -> Router {
    Router::new()
        .route(QUERY_PATH, post(http::query))
        .route(HEALTH_PATH, get(http::health))
        .route(grpc::QUERY_METHOD_PATH, post(grpc::query))
        .with_state(service)
}

/// Serves `service` on `listener` over HTTP/1.1 and cleartext HTTP/2 until
/// `shutdown` completes, then finishes the requests in flight.
pub async fn serve(
    listener: TcpListener,
    service: LtxService,
    shutdown: impl Future<Output = ()> + Send + 'static,
) -> io::Result<()> {
    axum::serve(listener, router(service))
        .with_graceful_shutdown(shutdown)
        .await
}
