//! The JSON front end: `POST /v1/query` and `GET /healthz`.

use crate::protocol::ErrorCode;
use crate::protocol::QueryRequest;
use crate::protocol::TXID_HEADER;
use crate::server::service::LtxService;
use crate::server::service::QueryFailure;
use axum::body::Bytes;
use axum::extract::State;
use axum::http::HeaderMap;
use axum::http::StatusCode;
use axum::response::IntoResponse;
use axum::response::Response;
use axum::Json;
use serde_json::json;

pub(super) const HEALTH_PATH: &str = "/healthz";

pub(super) async fn query(
    State(service): State<LtxService>,
    headers: HeaderMap,
    body: Bytes,
) -> Response {
    let request: QueryRequest = match serde_json::from_slice(&body) {
        Ok(request) => request,
        Err(err) => {
            let message = format!("request body: {err}");
            let txid = service.known_txid("main");
            return failure_response(QueryFailure::new(ErrorCode::BadRequest, message, txid));
        }
    };
    let header = |name: &str| headers.get(name).and_then(|v| v.to_str().ok());
    match service.query(request, header).await {
        Ok(response) => {
            let txid = response.txid;
            ([(TXID_HEADER, txid.to_string())], Json(response)).into_response()
        }
        Err(failure) => failure_response(failure),
    }
}

fn failure_response(failure: QueryFailure) -> Response {
    let status = StatusCode::from_u16(failure.error.code.http_status())
        .unwrap_or(StatusCode::INTERNAL_SERVER_ERROR);
    (
        status,
        [(TXID_HEADER, failure.txid.to_string())],
        Json(failure.error),
    )
        .into_response()
}

pub(super) async fn health(State(service): State<LtxService>) -> Response {
    let (status, text) = if service.is_running() {
        (StatusCode::OK, "ok")
    } else {
        (StatusCode::SERVICE_UNAVAILABLE, "database task stopped")
    };
    let txid = service.known_txid("main").to_string();
    let body = json!({ "status": text, "node_id": service.node_id() });
    (status, [(TXID_HEADER, txid)], Json(body)).into_response()
}
