//! The JSON front end: `POST /v1/query` and `GET /healthz`.

use crate::protocol::parse_min_txid;
use crate::protocol::ErrorCode;
use crate::protocol::ErrorResponse;
use crate::protocol::QueryRequest;
use crate::protocol::TraceContext;
use crate::protocol::FORWARDED_HEADER;
use crate::protocol::MIN_TXID_HEADER;
use crate::protocol::TRACEPARENT_HEADER;
use crate::protocol::TXID_HEADER;
use crate::server::service::LtxService;
use crate::server::service::QueryContext;
use crate::server::service::QueryFailure;
use axum::body::Bytes;
use axum::extract::State;
use axum::http::HeaderMap;
use axum::http::StatusCode;
use axum::response::IntoResponse;
use axum::response::Response;
use axum::Json;
use serde::Serialize;

/// Path of the health check.
pub const HEALTH_PATH: &str = "/healthz";

pub(super) async fn query(
    State(service): State<LtxService>,
    headers: HeaderMap,
    body: Bytes,
) -> Response {
    let request: QueryRequest = match serde_json::from_slice(&body) {
        Ok(request) => request,
        Err(err) => {
            return failure_response(QueryFailure {
                error: ErrorResponse {
                    code: ErrorCode::BadRequest,
                    message: format!("request body: {err}"),
                },
                txid: service.database().known_txid("main"),
            });
        }
    };
    let header = |name: &str| headers.get(name).and_then(|v| v.to_str().ok());
    let min_txid = match parse_min_txid(header(MIN_TXID_HEADER)) {
        Ok(min_txid) => min_txid,
        Err(message) => {
            return failure_response(QueryFailure {
                error: ErrorResponse {
                    code: ErrorCode::BadRequest,
                    message,
                },
                txid: service.database().known_txid(request.branch()),
            });
        }
    };
    let cx = QueryContext {
        min_txid,
        forwarded_by: header(FORWARDED_HEADER).map(str::to_string),
        trace: header(TRACEPARENT_HEADER).and_then(TraceContext::parse),
    };
    match service.query(request, cx).await {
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

#[derive(Serialize)]
struct Health<'a> {
    status: &'a str,
    node_id: &'a str,
}

pub(super) async fn health(State(service): State<LtxService>) -> Response {
    let running = service.database().is_running();
    let status = if running {
        StatusCode::OK
    } else {
        StatusCode::SERVICE_UNAVAILABLE
    };
    let body = Health {
        status: if running {
            "ok"
        } else {
            "database task stopped"
        },
        node_id: service.node_id(),
    };
    (
        status,
        [(
            TXID_HEADER,
            service.database().known_txid("main").to_string(),
        )],
        Json(body),
    )
        .into_response()
}
