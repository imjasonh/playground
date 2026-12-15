//! The `Database` class that JavaScript sees.

use crate::browser::api::commit_time_ms;
use crate::browser::api::error_response;
use crate::browser::api::lock_name;
use crate::browser::api::query_response_json;
use crate::browser::api::BrowserConfig;
use crate::browser::fetch::FetchTransport;
use crate::browser::fetch::JsSigner;
use crate::browser::http::FetchStore;
use crate::browser::http::PathStyleUrls;
use crate::browser::http::RequestSigner;
use crate::browser::opfs::OpfsRangeCache;
use crate::browser::tier2::Tier2Stats;
use crate::browser::tier2::Tier2Store;
use crate::browser::web_lock::acquire_exclusive;
use crate::cache::EngineMetrics;
use crate::classify::is_read_only;
use crate::engine::LtxDatabase;
use crate::protocol::ErrorCode;
use crate::protocol::ErrorResponse;
use crate::store::AsyncObjectStore;
use crate::store::StoreError;
use futures_util::lock::Mutex;
use js_sys::Array;
use js_sys::Function;
use js_sys::Reflect;
use serde::Serialize;
use std::cell::Cell;
use std::cell::RefCell;
use std::rc::Rc;
use wasm_bindgen::prelude::wasm_bindgen;
use wasm_bindgen::JsCast;
use wasm_bindgen::JsValue;
use wasm_bindgen_futures::future_to_promise;

const DEFAULT_BRANCH: &str = "main";
const WRITER_ID_KEY: &str = "ltx-vfs:writer-id";

type Fetch = FetchStore<FetchTransport>;

enum Store {
    Direct(Fetch),
    Cached(Tier2Store<Fetch, OpfsRangeCache>),
}

impl Store {
    fn objects(&self) -> &dyn AsyncObjectStore {
        match self {
            Self::Direct(store) => store,
            Self::Cached(store) => store,
        }
    }

    fn opfs_stats(&self) -> Option<Tier2Stats> {
        match self {
            Self::Direct(_) => None,
            Self::Cached(store) => Some(store.stats()),
        }
    }
}

/// A database in object storage, queried from a page or a worker.
///
/// Reads run without locks. Writes to a branch first take the Web Lock
/// `ltx-vfs:<dbId>:<branch>`, so the origin's tabs commit one at a time, and
/// the object-store lease keeps other devices out.
#[wasm_bindgen]
pub struct Database {
    inner: Rc<Inner>,
}

struct Inner {
    db_id: String,
    store: Store,
    engine: Mutex<LtxDatabase>,
    metrics: RefCell<EngineMetrics>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Metrics<'a> {
    engine: &'a EngineMetrics,
    opfs: Option<Tier2Stats>,
}

#[wasm_bindgen]
impl Database {
    /// Opens the database that `config` names. Resolves to a `Database`, or
    /// rejects with an `Error` that has `code` and `retryable` members.
    pub async fn open(config: JsValue) -> Result<Database, JsValue> {
        let json = js_sys::JSON::stringify(&config)
            .ok()
            .and_then(|s| s.as_string())
            .ok_or_else(|| bad_request("config must be an object"))?;
        let cfg = BrowserConfig::parse(&json).map_err(|e| bad_request(&e))?;
        let transport = match function_member(&config, "fetch")? {
            Some(fetch) => FetchTransport::with_function(fetch),
            None => FetchTransport::global(),
        };
        let signer = function_member(&config, "sign")?
            .map(|sign| Box::new(JsSigner::new(sign)) as Box<dyn RequestSigner>);
        let urls = PathStyleUrls::new(&cfg.endpoint, &cfg.bucket, &cfg.prefix);
        let fetch = FetchStore::new(transport, urls, signer);
        let store = if cfg.opfs_bytes == 0 {
            Store::Direct(fetch)
        } else {
            let opfs = OpfsRangeCache::open(&format!("ltx-vfs-{}", cfg.db_id))
                .await
                .map_err(|e| store_error(&e))?;
            Store::Cached(
                Tier2Store::open(fetch, opfs, cfg.opfs_bytes)
                    .await
                    .map_err(|e| store_error(&e))?,
            )
        };
        let writer_id = match cfg.writer_id.clone() {
            Some(id) => id,
            None => origin_writer_id().await.map_err(|e| store_error(&e))?,
        };
        let engine = LtxDatabase::new_sans_io(
            unique_db_filename(&cfg.db_id),
            cfg.node_config(&writer_id),
            now_ms(),
        );
        let metrics = RefCell::new(engine.metrics());
        Ok(Database {
            inner: Rc::new(Inner {
                db_id: cfg.db_id,
                store,
                engine: Mutex::new(engine),
                metrics,
            }),
        })
    }

    /// Runs `sql` on `branch` (`main` by default). Resolves to the
    /// `POST /v1/query` response object: `{columns, rows, changes, txid,
    /// branch}`, with integers outside ±2^53 as `{"$int": "..."}` and blobs as
    /// `{"$hex": "..."}`.
    ///
    /// Send a multi-statement transaction as one call: each call is its own
    /// lock scope.
    pub fn query(&self, sql: String, branch: Option<String>) -> js_sys::Promise {
        let inner = Rc::clone(&self.inner);
        future_to_promise(async move {
            let branch = branch.unwrap_or_else(|| DEFAULT_BRANCH.to_string());
            inner.query(&sql, &branch).await
        })
    }

    /// Returns the engine's counters as of the last query, and the OPFS
    /// cache's counters, or `null` for `opfs` when it's off.
    pub fn metrics(&self) -> Result<JsValue, JsValue> {
        let engine = self.inner.metrics.borrow();
        let json = serde_json::to_string(&Metrics {
            engine: &engine,
            opfs: self.inner.store.opfs_stats(),
        })
        .map_err(|e| JsValue::from_str(&e.to_string()))?;
        js_sys::JSON::parse(&json)
    }
}

impl Inner {
    async fn query(&self, sql: &str, branch: &str) -> Result<JsValue, JsValue> {
        let lock = if !is_read_only(sql) {
            Some(
                acquire_exclusive(&lock_name(&self.db_id, branch))
                    .await
                    .map_err(|e| store_error(&e))?,
            )
        } else {
            None
        };
        let mut engine = self.engine.lock().await;
        let now = if lock.is_some() {
            let clock_key = format!("ltx-vfs:{}:clock", self.db_id);
            let last = local_storage_get(&clock_key).and_then(|v| v.parse().ok());
            let now = commit_time_ms(now_ms(), last);
            local_storage_set(&clock_key, &now.to_string());
            now
        } else {
            now_ms()
        };
        let result = engine
            .execute_async(self.store.objects(), Some(branch), None, sql, now)
            .await;
        *self.metrics.borrow_mut() = engine.metrics();
        drop(engine);
        drop(lock);
        match result {
            Ok(result) => js_sys::JSON::parse(&query_response_json(result)),
            Err(e) => Err(error_value(&error_response(&e))),
        }
    }
}

/// Returns the writer ID shared by the origin's tabs, creating it on first
/// use. Without `localStorage`, as in a worker, each database gets its own.
///
/// Creating the ID takes a Web Lock, so tabs that open at once, as after a
/// session restore, agree on one ID instead of fencing each other out.
async fn origin_writer_id() -> Result<String, StoreError> {
    if let Some(id) = local_storage_get(WRITER_ID_KEY) {
        return Ok(id);
    }
    let id = format!(
        "browser-{:012x}",
        (js_sys::Math::random() * (1u64 << 48) as f64) as u64
    );
    if local_storage().is_none() {
        return Ok(id);
    }
    let _lock = acquire_exclusive(WRITER_ID_KEY).await?;
    if let Some(id) = local_storage_get(WRITER_ID_KEY) {
        return Ok(id);
    }
    local_storage_set(WRITER_ID_KEY, &id);
    Ok(id)
}

/// Returns a SQLite file name no other `Database` in this module instance
/// uses, since the engine registers each open database by name.
fn unique_db_filename(db_id: &str) -> String {
    thread_local! {
        static NEXT: Cell<u64> = const { Cell::new(0) };
    }
    let n = NEXT.with(|next| {
        let n = next.get();
        next.set(n + 1);
        n
    });
    format!("{db_id}-{n}.db")
}

fn now_ms() -> i64 {
    js_sys::Date::now() as i64
}

fn local_storage() -> Option<JsValue> {
    let storage = Reflect::get(&js_sys::global(), &"localStorage".into()).ok()?;
    storage.is_object().then_some(storage)
}

/// Calls `localStorage[method](...args)`. Returns `None` when there's no
/// `localStorage` or the call throws, as it does when storage is full.
fn local_storage_call(method: &str, args: &[&str]) -> Option<JsValue> {
    let storage = local_storage()?;
    let method: Function = Reflect::get(&storage, &method.into())
        .ok()?
        .dyn_into()
        .ok()?;
    let args: Array = args.iter().map(|arg| JsValue::from_str(arg)).collect();
    method.apply(&storage, &args).ok()
}

fn local_storage_get(key: &str) -> Option<String> {
    local_storage_call("getItem", &[key])?.as_string()
}

fn local_storage_set(key: &str, value: &str) {
    local_storage_call("setItem", &[key, value]);
}

/// Returns `config[name]` if it's a function, or `None` if it's missing.
fn function_member(config: &JsValue, name: &str) -> Result<Option<Function>, JsValue> {
    let value = Reflect::get(config, &name.into()).unwrap_or_default();
    if value.is_undefined() || value.is_null() {
        return Ok(None);
    }
    value
        .dyn_into()
        .map(Some)
        .map_err(|_| bad_request(&format!("config.{name} must be a function")))
}

fn bad_request(message: &str) -> JsValue {
    error_value(&ErrorResponse {
        code: ErrorCode::BadRequest,
        message: message.to_string(),
    })
}

fn store_error(err: &StoreError) -> JsValue {
    let code = match err {
        StoreError::Transient(_) => ErrorCode::Unavailable,
        StoreError::Permanent(_) => ErrorCode::Internal,
    };
    error_value(&ErrorResponse {
        code,
        message: err.to_string(),
    })
}

/// Returns an `Error` with `code` set to the protocol's error code and
/// `retryable` to whether the same call may succeed later.
fn error_value(resp: &ErrorResponse) -> JsValue {
    let err = js_sys::Error::new(&resp.message);
    let code = serde_json::to_value(resp.code)
        .ok()
        .and_then(|v| v.as_str().map(str::to_string))
        .unwrap_or_default();
    drop(Reflect::set(&err, &"code".into(), &code.into()));
    drop(Reflect::set(
        &err,
        &"retryable".into(),
        &resp.code.is_retryable().into(),
    ));
    err.into()
}
