//! The gRPC front end: `ltx.v1.Query/Query`, defined in
//! `proto/ltx/v1/query.proto`.
//!
//! The messages are written by hand so that the build doesn't need `protoc`.
//! Request metadata carries the same headers as the JSON protocol, and
//! response metadata carries [`TXID_HEADER`]. A failed call's status carries
//! the protocol error code in [`ERROR_CODE_METADATA`].

use crate::engine::SqlValue;
use crate::protocol;
use crate::protocol::parse_min_txid;
use crate::protocol::ErrorCode;
use crate::protocol::TraceContext;
use crate::protocol::WireValue;
use crate::protocol::FORWARDED_HEADER;
use crate::protocol::MIN_TXID_HEADER;
use crate::protocol::TRACEPARENT_HEADER;
use crate::protocol::TXID_HEADER;
use crate::server::service::LtxService;
use crate::server::service::QueryContext;
use crate::server::service::QueryFailure;
use axum::body::Body;
use axum::extract::Request;
use axum::extract::State;
use axum::http::uri::PathAndQuery;
use axum::response::IntoResponse;
use axum::response::Response;
use std::future::Future;
use std::pin::Pin;
use tonic::metadata::MetadataMap;
use tonic::metadata::MetadataValue;
use tonic::server::UnaryService;
use tonic::transport::Channel;
use tonic::transport::Endpoint;
use tonic_prost::ProstCodec;

/// Path of the `Query` method.
pub const QUERY_METHOD_PATH: &str = "/ltx.v1.Query/Query";

/// Metadata key of a failed call's protocol error code, such as `stale_read`.
pub const ERROR_CODE_METADATA: &str = "x-ltx-error-code";

/// Messages of `proto/ltx/v1/query.proto`.
pub mod proto {
    /// A query: the same fields as the JSON `QueryRequest`.
    #[derive(Clone, PartialEq, ::prost::Message)]
    pub struct QueryRequest {
        #[prost(string, tag = "1")]
        pub sql: ::prost::alloc::string::String,
        #[prost(string, optional, tag = "2")]
        pub branch: ::core::option::Option<::prost::alloc::string::String>,
        #[prost(string, optional, tag = "3")]
        pub idempotency_key: ::core::option::Option<::prost::alloc::string::String>,
    }

    /// A SQL value. A value with no `kind` is `NULL`.
    #[derive(Clone, PartialEq, ::prost::Message)]
    pub struct Value {
        #[prost(oneof = "value::Kind", tags = "1, 2, 3, 4")]
        pub kind: ::core::option::Option<value::Kind>,
    }

    pub mod value {
        #[derive(Clone, PartialEq, ::prost::Oneof)]
        pub enum Kind {
            #[prost(sint64, tag = "1")]
            Integer(i64),
            #[prost(double, tag = "2")]
            Real(f64),
            #[prost(string, tag = "3")]
            Text(::prost::alloc::string::String),
            #[prost(bytes = "vec", tag = "4")]
            Blob(::prost::alloc::vec::Vec<u8>),
        }
    }

    #[derive(Clone, PartialEq, ::prost::Message)]
    pub struct Row {
        #[prost(message, repeated, tag = "1")]
        pub values: ::prost::alloc::vec::Vec<Value>,
    }

    /// A query's result: the same fields as the JSON `QueryResponse`.
    #[derive(Clone, PartialEq, ::prost::Message)]
    pub struct QueryResponse {
        #[prost(string, repeated, tag = "1")]
        pub columns: ::prost::alloc::vec::Vec<::prost::alloc::string::String>,
        #[prost(message, repeated, tag = "2")]
        pub rows: ::prost::alloc::vec::Vec<Row>,
        #[prost(uint64, tag = "3")]
        pub changes: u64,
        #[prost(uint64, tag = "4")]
        pub txid: u64,
        #[prost(string, tag = "5")]
        pub branch: ::prost::alloc::string::String,
    }
}

impl From<SqlValue> for proto::Value {
    fn from(value: SqlValue) -> Self {
        let kind = match value {
            SqlValue::Null => None,
            SqlValue::Integer(v) => Some(proto::value::Kind::Integer(v)),
            SqlValue::Real(v) => Some(proto::value::Kind::Real(v)),
            SqlValue::Text(v) => Some(proto::value::Kind::Text(v)),
            SqlValue::Blob(v) => Some(proto::value::Kind::Blob(v)),
        };
        Self { kind }
    }
}

impl From<proto::Value> for SqlValue {
    fn from(value: proto::Value) -> Self {
        match value.kind {
            None => Self::Null,
            Some(proto::value::Kind::Integer(v)) => Self::Integer(v),
            Some(proto::value::Kind::Real(v)) => Self::Real(v),
            Some(proto::value::Kind::Text(v)) => Self::Text(v),
            Some(proto::value::Kind::Blob(v)) => Self::Blob(v),
        }
    }
}

impl From<protocol::QueryResponse> for proto::QueryResponse {
    fn from(r: protocol::QueryResponse) -> Self {
        Self {
            columns: r.columns,
            rows: r
                .rows
                .into_iter()
                .map(|row| proto::Row {
                    values: row.into_iter().map(|WireValue(v)| v.into()).collect(),
                })
                .collect(),
            changes: r.changes,
            txid: r.txid,
            branch: r.branch,
        }
    }
}

fn grpc_code(code: ErrorCode) -> tonic::Code {
    match code {
        ErrorCode::BadRequest => tonic::Code::InvalidArgument,
        ErrorCode::NotFound => tonic::Code::NotFound,
        ErrorCode::StaleRead | ErrorCode::NotLeader | ErrorCode::Unavailable => {
            tonic::Code::Unavailable
        }
        ErrorCode::LoopDetected => tonic::Code::FailedPrecondition,
        ErrorCode::Conflict => tonic::Code::Aborted,
        ErrorCode::Internal => tonic::Code::Internal,
    }
}

fn error_code_name(code: ErrorCode) -> String {
    serde_json::to_value(code)
        .ok()
        .and_then(|v| v.as_str().map(str::to_string))
        .unwrap_or_default()
}

/// Returns the protocol error code that a failed call's status carries.
pub fn status_error_code(status: &tonic::Status) -> Option<ErrorCode> {
    let name = status.metadata().get(ERROR_CODE_METADATA)?.to_str().ok()?;
    serde_json::from_value(serde_json::Value::String(name.to_string())).ok()
}

/// Returns the transaction ID in a response's or status's metadata.
pub fn metadata_txid(metadata: &MetadataMap) -> Option<u64> {
    metadata.get(TXID_HEADER)?.to_str().ok()?.parse().ok()
}

fn insert_txid(metadata: &mut MetadataMap, txid: u64) {
    metadata.insert(
        TXID_HEADER,
        MetadataValue::try_from(txid.to_string()).expect("decimal is valid metadata"),
    );
}

fn failure_status(failure: QueryFailure) -> tonic::Status {
    let mut status = tonic::Status::new(grpc_code(failure.error.code), failure.error.message);
    insert_txid(status.metadata_mut(), failure.txid);
    if let Ok(code) = MetadataValue::try_from(error_code_name(failure.error.code)) {
        status.metadata_mut().insert(ERROR_CODE_METADATA, code);
    }
    status
}

struct QueryMethod(LtxService);

impl UnaryService<proto::QueryRequest> for QueryMethod {
    type Response = proto::QueryResponse;
    type Future = Pin<
        Box<dyn Future<Output = Result<tonic::Response<Self::Response>, tonic::Status>> + Send>,
    >;

    fn call(&mut self, request: tonic::Request<proto::QueryRequest>) -> Self::Future {
        let service = self.0.clone();
        Box::pin(async move {
            let header = |name: &str| {
                request
                    .metadata()
                    .get(name)
                    .and_then(|v| v.to_str().ok())
                    .map(str::to_string)
            };
            let min_txid = parse_min_txid(header(MIN_TXID_HEADER).as_deref())
                .map_err(tonic::Status::invalid_argument)?;
            let cx = QueryContext {
                min_txid,
                forwarded_by: header(FORWARDED_HEADER),
                trace: header(TRACEPARENT_HEADER).and_then(|v| TraceContext::parse(&v)),
            };
            let message = request.into_inner();
            let query = protocol::QueryRequest {
                sql: message.sql,
                branch: message.branch,
                idempotency_key: message.idempotency_key,
            };
            let response = service.query(query, cx).await.map_err(failure_status)?;
            let txid = response.txid;
            let mut response = tonic::Response::new(proto::QueryResponse::from(response));
            insert_txid(response.metadata_mut(), txid);
            Ok(response)
        })
    }
}

pub(super) async fn query(State(service): State<LtxService>, request: Request<Body>) -> Response {
    let mut grpc = tonic::server::Grpc::new(
        ProstCodec::<proto::QueryResponse, proto::QueryRequest>::default(),
    );
    grpc.unary(QueryMethod(service), request)
        .await
        .into_response()
}

/// A client for `ltx.v1.Query`.
#[derive(Debug, Clone)]
pub struct QueryClient {
    inner: tonic::client::Grpc<Channel>,
}

impl QueryClient {
    /// Connects to `endpoint`, such as `http://127.0.0.1:8080`.
    pub async fn connect(endpoint: impl Into<String>) -> Result<Self, tonic::transport::Error> {
        let channel = Endpoint::try_from(endpoint.into())?.connect().await?;
        Ok(Self {
            inner: tonic::client::Grpc::new(channel),
        })
    }

    /// Calls `Query`. Set [`MIN_TXID_HEADER`] and the other protocol headers
    /// in the request's metadata.
    pub async fn query(
        &mut self,
        request: tonic::Request<proto::QueryRequest>,
    ) -> Result<tonic::Response<proto::QueryResponse>, tonic::Status> {
        self.inner
            .ready()
            .await
            .map_err(|err| tonic::Status::unavailable(format!("connection not ready: {err}")))?;
        let codec = ProstCodec::<proto::QueryRequest, proto::QueryResponse>::default();
        self.inner
            .unary(request, PathAndQuery::from_static(QUERY_METHOD_PATH), codec)
            .await
    }
}
