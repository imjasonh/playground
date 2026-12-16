//! Glue between the runtime pieces and the `worker` crate. Builds only for
//! `wasm32`.
//!
//! - [`WorkerBucket`] is an [`R2Binding`] over a `worker::Bucket`.
//! - [`CacheApi`] is a [`RangeCache`] over `caches.default`.
//! - [`WorkerForwarder`] sends queries with `fetch`, or to a Durable Object.
//! - [`serve_query`] answers one `POST /v1/query` request with an
//!   [`EdgeNode`].
//! - [`WorkerClock`] times latencies, and `worker::AnalyticsEngineDataset` is
//!   a [`DatasetWriter`], for an [`crate::workers::analytics::AnalyticsReporter`].

use crate::metrics::analytics_engine::DataPoint;
use crate::metrics::Clock;
use crate::protocol::FORWARDED_HEADER;
use crate::protocol::MIN_TXID_HEADER;
use crate::protocol::QUERY_PATH;
use crate::protocol::TRACEPARENT_HEADER;
use crate::protocol::TXID_HEADER;
use crate::store::AsyncObjectStore;
use crate::store::BoxFuture;
use crate::store::ObjectMeta;
use crate::store::StoreError;
use crate::store::StoredObjectOpt;
use crate::workers::analytics::DatasetWriter;
use crate::workers::edge::is_authorized;
use crate::workers::edge::EdgeNode;
use crate::workers::edge::EdgeRequest;
use crate::workers::edge::EdgeResponse;
use crate::workers::edge::ForwardRequest;
use crate::workers::edge::ForwardTarget;
use crate::workers::edge::Forwarder;
use crate::workers::r2::Precondition;
use crate::workers::r2::R2Binding;
use crate::workers::r2::R2ListPage;
use crate::workers::r2::R2Range;
use crate::workers::segment_cache::RangeCache;
use std::fmt::Display;
use worker::js_sys;
use worker::js_sys::Reflect;
use worker::js_sys::Uint8Array;
use worker::wasm_bindgen::JsCast;
use worker::wasm_bindgen::JsValue;
use worker::wasm_bindgen_futures::JsFuture;
use worker::AnalyticsEngineDataPointBuilder;
use worker::AnalyticsEngineDataset;
use worker::Bucket;
use worker::Cache;
use worker::Fetch;
use worker::Headers;
use worker::Method;
use worker::ObjectNamespace;
use worker::Request;
use worker::RequestInit;
use worker::Response;

/// Cache lifetime of a segment range. Segments never change, and the cache
/// evicts entries it doesn't use.
const SEGMENT_CACHE_CONTROL: &str = "public, max-age=31536000, immutable";

fn transient(e: impl Display) -> StoreError {
    StoreError::Transient(e.to_string())
}

fn js_error(e: JsValue) -> StoreError {
    StoreError::Transient(format!("{e:?}"))
}

/// Returns the current time in milliseconds since the Unix epoch.
pub fn now_ms() -> i64 {
    worker::Date::now().as_millis() as i64
}

/// A [`Clock`] over `Date.now()`. The Workers runtime advances it only
/// across I/O, so it times store requests and commits in whole milliseconds,
/// and CPU work as zero.
pub struct WorkerClock;

impl Clock for WorkerClock {
    fn now_micros(&self) -> u64 {
        worker::Date::now().as_millis() * 1000
    }
}

impl DatasetWriter for AnalyticsEngineDataset {
    fn write_data_point(&self, point: &DataPoint) -> Result<(), String> {
        let indexes: Vec<&str> = point.indexes.iter().map(String::as_str).collect();
        let built = AnalyticsEngineDataPointBuilder::new()
            .indexes(indexes)
            .doubles(point.doubles.iter().copied())
            .blobs(point.blobs.iter().map(String::as_str))
            .build();
        AnalyticsEngineDataset::write_data_point(self, &built).map_err(|e| e.to_string())
    }
}

/// Returns `N` bytes from `crypto.getRandomValues`.
pub fn random_bytes<const N: usize>() -> [u8; N] {
    let buf = Uint8Array::new_with_length(N as u32);
    let crypto = Reflect::get(&js_sys::global(), &"crypto".into()).expect("globalThis.crypto");
    let fill: js_sys::Function = Reflect::get(&crypto, &"getRandomValues".into())
        .and_then(|f| f.dyn_into())
        .expect("crypto.getRandomValues");
    fill.call1(&crypto, &buf).expect("crypto.getRandomValues");
    let mut out = [0; N];
    buf.copy_to(&mut out);
    out
}

fn object_meta(o: &worker::Object) -> ObjectMeta {
    ObjectMeta {
        key: o.key(),
        etag: o.etag(),
        size: o.size(),
        last_modified_ms: o.uploaded().as_millis() as i64,
    }
}

/// Reads the metadata of the `R2Object` that the raw `put` resolved to.
fn raw_object_meta(value: &JsValue) -> Result<ObjectMeta, StoreError> {
    let object: &worker::worker_sys::R2Object = value.unchecked_ref();
    Ok(ObjectMeta {
        key: object.key().map_err(js_error)?,
        etag: object.etag().map_err(js_error)?,
        size: object.size().map_err(js_error)? as u64,
        last_modified_ms: object.uploaded().map_err(js_error)?.get_time() as i64,
    })
}

/// An [`R2Binding`] over a Workers R2 bucket binding.
pub struct WorkerBucket(pub Bucket);

impl R2Binding for WorkerBucket {
    fn head<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<Option<ObjectMeta>, StoreError>> {
        Box::pin(async move {
            Ok(self
                .0
                .head(key)
                .await
                .map_err(transient)?
                .as_ref()
                .map(object_meta))
        })
    }

    fn get<'a>(
        &'a self,
        key: &'a str,
        range: Option<R2Range>,
    ) -> BoxFuture<'a, Result<StoredObjectOpt, StoreError>> {
        Box::pin(async move {
            let mut get = self.0.get(key);
            if let Some(r) = range {
                get = get.range(worker::Range::OffsetWithLength {
                    offset: r.offset,
                    length: r.length,
                });
            }
            let Some(object) = get.execute().await.map_err(transient)? else {
                return Ok(None);
            };
            let meta = object_meta(&object);
            let bytes = match object.body() {
                Some(body) => body.bytes().await.map_err(transient)?,
                None => Vec::new(),
            };
            Ok(Some((bytes, meta)))
        })
    }

    fn put<'a>(
        &'a self,
        key: &'a str,
        data: Vec<u8>,
        only_if: Option<Precondition>,
    ) -> BoxFuture<'a, Result<Option<ObjectMeta>, StoreError>> {
        Box::pin(async move {
            // `worker`'s put builder takes only R2Conditional, which has no
            // `If-None-Match: *`. The raw binding also takes `Headers`.
            let raw: &worker::worker_sys::R2Bucket = self.0.as_ref().unchecked_ref();
            let options = js_sys::Object::new();
            if let Some(p) = only_if {
                let headers = Headers::new();
                headers.set(p.header, &p.value).map_err(transient)?;
                Reflect::set(&options, &"onlyIf".into(), &headers.0).map_err(js_error)?;
            }
            let value: JsValue = Uint8Array::from(data.as_slice()).into();
            let promise = raw
                .put(key.to_string(), value, options.into())
                .map_err(js_error)?;
            let result = JsFuture::from(promise).await.map_err(js_error)?;
            if result.is_null() {
                return Ok(None);
            }
            raw_object_meta(&result).map(Some)
        })
    }

    fn delete<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<(), StoreError>> {
        Box::pin(async move { self.0.delete(key).await.map_err(transient) })
    }

    fn list<'a>(
        &'a self,
        prefix: &'a str,
        cursor: Option<String>,
    ) -> BoxFuture<'a, Result<R2ListPage, StoreError>> {
        Box::pin(async move {
            let mut list = self.0.list().prefix(prefix);
            if let Some(c) = cursor {
                list = list.cursor(c);
            }
            let page = list.execute().await.map_err(transient)?;
            Ok(R2ListPage {
                objects: page.objects().iter().map(object_meta).collect(),
                truncated: page.truncated(),
                cursor: page.cursor(),
            })
        })
    }
}

/// A [`RangeCache`] over the data center's default cache, `caches.default`.
///
/// The Cache API keeps entries in the data center that wrote them. It caches
/// nothing for a Worker on a `workers.dev` route, so a deployment that wants
/// the cache runs on a custom domain.
#[derive(Default)]
pub struct CacheApi(Cache);

impl RangeCache for CacheApi {
    fn lookup<'a>(&'a self, url: &'a str) -> BoxFuture<'a, Result<Option<Vec<u8>>, StoreError>> {
        Box::pin(async move {
            match self.0.get(url, false).await.map_err(transient)? {
                Some(mut response) if response.status_code() == 200 => {
                    Ok(Some(response.bytes().await.map_err(transient)?))
                }
                _ => Ok(None),
            }
        })
    }

    fn insert<'a>(&'a self, url: &'a str, bytes: Vec<u8>) -> BoxFuture<'a, Result<(), StoreError>> {
        Box::pin(async move {
            let mut response = Response::from_bytes(bytes).map_err(transient)?;
            response
                .headers_mut()
                .set("cache-control", SEGMENT_CACHE_CONTROL)
                .map_err(transient)?;
            self.0.put(url, response).await.map_err(transient)
        })
    }
}

/// A [`Forwarder`] that reaches a leader's URL with `fetch`, and the
/// sequencer through the namespace of the sequencer Durable Object, if the
/// Worker has one. `idFromName(db_id)` picks the instance.
pub struct WorkerForwarder(pub Option<ObjectNamespace>);

impl WorkerForwarder {
    async fn send(
        &self,
        target: &ForwardTarget,
        request: ForwardRequest,
    ) -> worker::Result<EdgeResponse> {
        let headers = Headers::new();
        headers.set("content-type", "application/json")?;
        headers.set(FORWARDED_HEADER, &request.forwarded_by)?;
        headers.set(TRACEPARENT_HEADER, &request.traceparent)?;
        if let Some(min_txid) = &request.min_txid {
            headers.set(MIN_TXID_HEADER, min_txid)?;
        }
        let mut init = RequestInit::new();
        init.with_method(Method::Post)
            .with_headers(headers)
            .with_body(Some(Uint8Array::from(request.body.as_slice()).into()));
        let mut response = match target {
            ForwardTarget::Leader(url) => {
                Fetch::Request(Request::new_with_init(url, &init)?)
                    .send()
                    .await?
            }
            ForwardTarget::Sequencer(db_id) => {
                let namespace = self
                    .0
                    .as_ref()
                    .ok_or_else(|| worker::Error::RustError("no sequencer binding".into()))?;
                let stub = namespace.id_from_name(db_id)?.get_stub()?;
                let url = format!("https://sequencer{QUERY_PATH}");
                stub.fetch_with_request(Request::new_with_init(&url, &init)?)
                    .await?
            }
        };
        let txid = response
            .headers()
            .get(TXID_HEADER)?
            .and_then(|v| v.trim().parse().ok());
        Ok(EdgeResponse {
            status: response.status_code(),
            body: response.bytes().await?,
            txid,
        })
    }
}

impl Forwarder for WorkerForwarder {
    fn forward<'a>(
        &'a self,
        target: ForwardTarget,
        request: ForwardRequest,
    ) -> BoxFuture<'a, Result<EdgeResponse, String>> {
        Box::pin(async move { self.send(&target, request).await.map_err(|e| e.to_string()) })
    }
}

/// Answers `POST /v1/query` with `node`, and any other request with 404 or
/// 405. With a `token`, a request without `authorization: Bearer {token}`
/// gets 401. Pass `None` only where no caller outside the deployment can
/// reach the handler, such as a Durable Object.
pub async fn serve_query<S, F>(
    node: &EdgeNode,
    store: &S,
    forwarder: &F,
    token: Option<&str>,
    mut req: Request,
) -> worker::Result<Response>
where
    S: AsyncObjectStore + ?Sized,
    F: Forwarder + ?Sized,
{
    if let Some(token) = token {
        if !is_authorized(req.headers().get("authorization")?.as_deref(), token) {
            let mut response = Response::error("unauthorized", 401)?;
            response.headers_mut().set("www-authenticate", "Bearer")?;
            return Ok(response);
        }
    }
    if req.path() != QUERY_PATH {
        return Response::error("not found", 404);
    }
    if req.method() != Method::Post {
        return Response::error("method not allowed", 405);
    }
    let headers = req.headers();
    let edge_req = EdgeRequest {
        min_txid: headers.get(MIN_TXID_HEADER)?,
        forwarded_by: headers.get(FORWARDED_HEADER)?,
        traceparent: headers.get(TRACEPARENT_HEADER)?,
        body: req.bytes().await?,
    };
    let answer = node
        .handle(store, forwarder, edge_req, now_ms(), random_bytes())
        .await;
    let mut response = Response::from_bytes(answer.body)?.with_status(answer.status);
    let headers = response.headers_mut();
    headers.set("content-type", "application/json")?;
    if let Some(txid) = answer.txid {
        headers.set(TXID_HEADER, &txid.to_string())?;
    }
    Ok(response)
}
