//! Deterministic Wasm guest adapter for `git-server`.
//!
//! Compiled to `wasm32-unknown-unknown` and executed inside `uatu`'s
//! multi-VM `wasmtime` cluster. Every external I/O call (R2 byte store,
//! Durable Object state store) suspends the guest future cleanly at the Wasm
//! boundary, so the entire Worker state lives in Wasm linear memory and can be
//! snapshotted and forked at any I/O step.

#[path = "../../../../uatu/src/abi.rs"]
mod abi;
#[path = "../../src/protocol.rs"]
mod protocol;

use abi::{RawDelivery, RawPollOutcome};
use async_trait::async_trait;
use git_server::advert::MemAdvertCache;
use git_server::http::{GitHttp, Request};
use git_server::maintenance::{repack_with_budget, RepackBudget};
use git_server::protocol::BufferedBody;
use git_server::refs::{
    LoadResult, PushApplied, PushDelta, RepackSwap, RepoState, StateError, StateStore,
};
use git_server::repo::Repo;
use git_server::storage::{
    retry_transient, Result as StorageResult, StorageError, Store, Uploader,
};
use protocol::{GuestOp, GuestResult, HostReq, HostResp};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::future::Future;
use std::pin::Pin;
use std::rc::Rc;
use std::task::{Context, Poll, RawWaker, RawWakerVTable, Waker};

#[link(wasm_import_module = "env")]
extern "C" {
    /// Deterministic virtual wall-clock supplied by the host VM (epoch ms).
    fn host_now_ms() -> f64;
}

// ---------------------------------------------------------------------------
// Cooperative multi-slot I/O bridge (supports `try_join_all` / `join!`)
// ---------------------------------------------------------------------------

#[derive(Default)]
struct IoBridge {
    next_req_id: u64,
    outbound: Vec<(u64, HostReq)>,
    ready: BTreeMap<u64, HostResp>,
}

type BoxedTask = Pin<Box<dyn Future<Output = GuestResult>>>;

thread_local! {
    static ADVERTS: MemAdvertCache = MemAdvertCache::new();
    static IO_BRIDGE: RefCell<IoBridge> = RefCell::new(IoBridge::default());
    static ACTIVE_TASK: RefCell<Option<BoxedTask>> = RefCell::new(None);
}

struct HostCallFuture {
    req: Option<HostReq>,
    req_id: Option<u64>,
}

impl Future for HostCallFuture {
    type Output = HostResp;

    fn poll(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Self::Output> {
        if let Some(req) = self.req.take() {
            let id = IO_BRIDGE.with(|b| {
                let mut b = b.borrow_mut();
                b.next_req_id += 1;
                let id = b.next_req_id;
                b.outbound.push((id, req));
                id
            });
            self.req_id = Some(id);
            return Poll::Pending;
        }
        let id = self.req_id.expect("HostCallFuture polled without req_id");
        IO_BRIDGE.with(|b| {
            let mut b = b.borrow_mut();
            match b.ready.remove(&id) {
                Some(resp) => Poll::Ready(resp),
                None => Poll::Pending,
            }
        })
    }
}

async fn host_call(req: HostReq) -> HostResp {
    HostCallFuture {
        req: Some(req),
        req_id: None,
    }
    .await
}

fn noop_waker() -> Waker {
    fn clone(_: *const ()) -> RawWaker {
        RawWaker::new(std::ptr::null(), &VTABLE)
    }
    fn noop(_: *const ()) {}
    static VTABLE: RawWakerVTable = RawWakerVTable::new(clone, noop, noop, noop);
    unsafe { Waker::from_raw(RawWaker::new(std::ptr::null(), &VTABLE)) }
}

// ---------------------------------------------------------------------------
// Simulated R2 Store & Uploader (mirrors worker_entry::R2Store retry behavior)
// ---------------------------------------------------------------------------

struct SimStore;

struct SimUploader {
    upload_id: u64,
}

#[async_trait(?Send)]
impl Uploader for SimUploader {
    async fn write(&mut self, chunk: &[u8]) -> StorageResult<()> {
        let upload_id = self.upload_id;
        retry_transient(async || {
            match host_call(HostReq::R2UploadWrite {
                upload_id,
                chunk: chunk.to_vec(),
            })
            .await
            {
                HostResp::OkUnit => Ok(()),
                HostResp::StorageErr(e) => Err(StorageError(e)),
                other => Err(StorageError(format!(
                    "unexpected resp for R2UploadWrite: {other:?}"
                ))),
            }
        })
        .await
    }

    async fn complete(self: Box<Self>) -> StorageResult<u64> {
        let upload_id = self.upload_id;
        retry_transient(
            async || match host_call(HostReq::R2UploadComplete { upload_id }).await {
                HostResp::U64(n) => Ok(n),
                HostResp::StorageErr(e) => Err(StorageError(e)),
                other => Err(StorageError(format!(
                    "unexpected resp for R2UploadComplete: {other:?}"
                ))),
            },
        )
        .await
    }

    async fn abort(self: Box<Self>) -> StorageResult<()> {
        match host_call(HostReq::R2UploadAbort {
            upload_id: self.upload_id,
        })
        .await
        {
            HostResp::OkUnit => Ok(()),
            HostResp::StorageErr(e) => Err(StorageError(e)),
            other => Err(StorageError(format!(
                "unexpected resp for R2UploadAbort: {other:?}"
            ))),
        }
    }
}

#[async_trait(?Send)]
impl Store for SimStore {
    async fn put(&self, key: &str, data: Vec<u8>) -> StorageResult<()> {
        retry_transient(async || {
            match host_call(HostReq::R2Put {
                key: key.to_string(),
                data: data.clone(),
            })
            .await
            {
                HostResp::OkUnit => Ok(()),
                HostResp::StorageErr(e) => Err(StorageError(e)),
                other => Err(StorageError(format!(
                    "unexpected resp for R2Put: {other:?}"
                ))),
            }
        })
        .await
    }

    async fn get(&self, key: &str) -> StorageResult<Option<Vec<u8>>> {
        retry_transient(async || {
            match host_call(HostReq::R2Get {
                key: key.to_string(),
            })
            .await
            {
                HostResp::BytesOpt(b) => Ok(b),
                HostResp::StorageErr(e) => Err(StorageError(e)),
                other => Err(StorageError(format!(
                    "unexpected resp for R2Get: {other:?}"
                ))),
            }
        })
        .await
    }

    async fn get_range(&self, key: &str, offset: u64, len: u64) -> StorageResult<Option<Vec<u8>>> {
        retry_transient(async || {
            match host_call(HostReq::R2GetRange {
                key: key.to_string(),
                offset,
                len,
            })
            .await
            {
                HostResp::BytesOpt(b) => Ok(b),
                HostResp::StorageErr(e) => Err(StorageError(e)),
                other => Err(StorageError(format!(
                    "unexpected resp for R2GetRange: {other:?}"
                ))),
            }
        })
        .await
    }

    async fn size(&self, key: &str) -> StorageResult<Option<u64>> {
        retry_transient(async || {
            match host_call(HostReq::R2Size {
                key: key.to_string(),
            })
            .await
            {
                HostResp::U64Opt(n) => Ok(n),
                HostResp::StorageErr(e) => Err(StorageError(e)),
                other => Err(StorageError(format!(
                    "unexpected resp for R2Size: {other:?}"
                ))),
            }
        })
        .await
    }

    async fn delete(&self, key: &str) -> StorageResult<()> {
        retry_transient(async || {
            match host_call(HostReq::R2Delete {
                key: key.to_string(),
            })
            .await
            {
                HostResp::OkUnit => Ok(()),
                HostResp::StorageErr(e) => Err(StorageError(e)),
                other => Err(StorageError(format!(
                    "unexpected resp for R2Delete: {other:?}"
                ))),
            }
        })
        .await
    }

    async fn start_upload(&self, key: &str) -> StorageResult<Box<dyn Uploader>> {
        let upload_id = retry_transient(async || {
            match host_call(HostReq::R2UploadStart {
                key: key.to_string(),
            })
            .await
            {
                HostResp::UploadId(id) => Ok(id),
                HostResp::StorageErr(e) => Err(StorageError(e)),
                other => Err(StorageError(format!(
                    "unexpected resp for R2UploadStart: {other:?}"
                ))),
            }
        })
        .await?;
        Ok(Box::new(SimUploader { upload_id }))
    }
}

// ---------------------------------------------------------------------------
// Simulated Durable Object StateStore
// ---------------------------------------------------------------------------

struct SimStateStore;

#[async_trait(?Send)]
impl StateStore for SimStateStore {
    async fn load(&self, repo: &str) -> Result<LoadResult, StateError> {
        match host_call(HostReq::DoLoad {
            repo: repo.to_string(),
        })
        .await
        {
            HostResp::Json(j) => {
                let (state, version, lease_until_ms): (RepoState, u64, i64) =
                    serde_json::from_str(&j).map_err(|e| StateError::Backend(e.to_string()))?;
                Ok(LoadResult {
                    state,
                    version,
                    lease_until_ms,
                })
            }
            HostResp::StateConflict => Err(StateError::Conflict),
            HostResp::StateBackendErr(e) => Err(StateError::Backend(e)),
            other => Err(StateError::Backend(format!(
                "unexpected resp for DoLoad: {other:?}"
            ))),
        }
    }

    async fn apply_push(&self, repo: &str, delta: &PushDelta) -> Result<PushApplied, StateError> {
        let delta_json =
            serde_json::to_string(delta).map_err(|e| StateError::Backend(e.to_string()))?;
        match host_call(HostReq::DoApplyPush {
            repo: repo.to_string(),
            delta_json,
        })
        .await
        {
            HostResp::Json(j) => {
                serde_json::from_str(&j).map_err(|e| StateError::Backend(e.to_string()))
            }
            HostResp::StateConflict => Err(StateError::Conflict),
            HostResp::StateBackendErr(e) => Err(StateError::Backend(e)),
            other => Err(StateError::Backend(format!(
                "unexpected resp for DoApplyPush: {other:?}"
            ))),
        }
    }

    async fn apply_repack(&self, repo: &str, swap: &RepackSwap) -> Result<bool, StateError> {
        let swap_json =
            serde_json::to_string(swap).map_err(|e| StateError::Backend(e.to_string()))?;
        match host_call(HostReq::DoApplyRepack {
            repo: repo.to_string(),
            swap_json,
        })
        .await
        {
            HostResp::Bool(b) => Ok(b),
            HostResp::StateConflict => Err(StateError::Conflict),
            HostResp::StateBackendErr(e) => Err(StateError::Backend(e)),
            other => Err(StateError::Backend(format!(
                "unexpected resp for DoApplyRepack: {other:?}"
            ))),
        }
    }

    async fn repack_lease(
        &self,
        repo: &str,
        holder: &str,
        now_ms: i64,
        ttl_ms: i64,
    ) -> Result<bool, StateError> {
        match host_call(HostReq::DoRepackLease {
            repo: repo.to_string(),
            holder: holder.to_string(),
            now_ms,
            ttl_ms,
        })
        .await
        {
            HostResp::Bool(b) => Ok(b),
            HostResp::StateConflict => Err(StateError::Conflict),
            HostResp::StateBackendErr(e) => Err(StateError::Backend(e)),
            other => Err(StateError::Backend(format!(
                "unexpected resp for DoRepackLease: {other:?}"
            ))),
        }
    }

    async fn repack_unlease(&self, repo: &str, holder: &str) -> Result<(), StateError> {
        match host_call(HostReq::DoRepackUnlease {
            repo: repo.to_string(),
            holder: holder.to_string(),
        })
        .await
        {
            HostResp::OkUnit => Ok(()),
            HostResp::StateConflict => Err(StateError::Conflict),
            HostResp::StateBackendErr(e) => Err(StateError::Backend(e)),
            other => Err(StateError::Backend(format!(
                "unexpected resp for DoRepackUnlease: {other:?}"
            ))),
        }
    }
}

// ---------------------------------------------------------------------------
// Operation dispatch
// ---------------------------------------------------------------------------

async fn run_op(op: GuestOp) -> GuestResult {
    match op {
        GuestOp::Http {
            method,
            path,
            headers,
            body,
            nonce,
        } => {
            let store: Rc<dyn Store> = Rc::new(SimStore);
            let states: Rc<dyn StateStore> = Rc::new(SimStateStore);
            let adverts = ADVERTS.with(MemAdvertCache::clone);
            let hits_before = adverts.hits();
            let server = GitHttp::new(store, states).with_advert_cache(Rc::new(adverts.clone()));

            let (path_only, query) = match path.split_once('?') {
                Some((p, q)) => (p, Some(q)),
                None => (path.as_str(), None),
            };
            let header_val = |name: &str| -> Option<&str> {
                headers
                    .iter()
                    .find(|(k, _)| k.eq_ignore_ascii_case(name))
                    .map(|(_, v)| v.as_str())
            };
            let req = Request {
                method: &method,
                path: path_only,
                query,
                git_protocol: header_val("git-protocol"),
                content_encoding: header_val("content-encoding"),
                cf_ray: header_val("cf-ray"),
            };
            let mut stream = BufferedBody::new(body);
            let resp = server.handle(&req, &mut stream, &nonce).await;
            let status = resp.status;
            let mut out_headers = vec![("content-type".to_string(), resp.content_type)];
            if adverts.hits() > hits_before {
                out_headers.push(("x-uatu-advert-hit".to_string(), "1".to_string()));
            }
            match resp.body.into_bytes().await {
                Ok(bytes) => GuestResult::Http {
                    status,
                    headers: out_headers,
                    body: bytes,
                },
                Err(e) => GuestResult::Error(format!("response stream error: {e}")),
            }
        }
        GuestOp::Repack {
            repo,
            nonce,
            max_packs,
            max_bytes,
            max_objects,
            grace_ms,
        } => {
            let store = SimStore;
            let states = SimStateStore;
            let r = Repo {
                store: &store,
                states: &states,
                name: &repo,
            };
            let budget = RepackBudget {
                max_packs,
                max_bytes,
                max_objects,
                grace_ms,
            };
            match repack_with_budget(&r, &nonce, &budget).await {
                Ok(outcome) => GuestResult::Repack {
                    ok: true,
                    outcome: format!("{outcome:?}"),
                },
                Err(e) => GuestResult::Repack {
                    ok: false,
                    outcome: e,
                },
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Exported Wasm ABI
// ---------------------------------------------------------------------------

#[no_mangle]
pub extern "C" fn guest_alloc(len: u32) -> u32 {
    let mut buf = Vec::<u8>::with_capacity(len as usize);
    let ptr = buf.as_mut_ptr();
    std::mem::forget(buf);
    ptr as u32
}

#[no_mangle]
pub extern "C" fn guest_dealloc(ptr: u32, len: u32) {
    if ptr == 0 || len == 0 {
        return;
    }
    unsafe {
        let _ = Vec::from_raw_parts(ptr as *mut u8, 0, len as usize);
    }
}

#[no_mangle]
pub extern "C" fn guest_start(op_ptr: u32, op_len: u32) {
    // Wire git-server's clock to the deterministic host clock.
    git_server::metrics::set_clock_fn(|| unsafe { host_now_ms() });

    let bytes = unsafe { std::slice::from_raw_parts(op_ptr as *const u8, op_len as usize) };
    let op: GuestOp = serde_json::from_slice(bytes).expect("valid GuestOp json");

    IO_BRIDGE.with(|b| *b.borrow_mut() = IoBridge::default());
    ACTIVE_TASK.with(|t| *t.borrow_mut() = Some(Box::pin(run_op(op))));
}

#[no_mangle]
pub extern "C" fn guest_deliver(resp_ptr: u32, resp_len: u32) {
    let bytes = unsafe { std::slice::from_raw_parts(resp_ptr as *const u8, resp_len as usize) };
    let delivery: RawDelivery = serde_json::from_slice(bytes).expect("valid RawDelivery json");
    let resp: HostResp = serde_json::from_slice(&delivery.resp).expect("valid HostResp json");
    IO_BRIDGE.with(|b| {
        b.borrow_mut().ready.insert(delivery.req_id, resp);
    });
}

/// Poll the active task once. Returns `(ptr << 32) | len` pointing to a
/// JSON-encoded `RawPollOutcome` allocated in guest linear memory.
#[no_mangle]
pub extern "C" fn guest_poll() -> u64 {
    let waker = noop_waker();
    let mut cx = Context::from_waker(&waker);

    let outcome = ACTIVE_TASK.with(|cell| {
        let mut guard = cell.borrow_mut();
        let task = guard
            .as_mut()
            .expect("guest_poll called with no active task");
        match task.as_mut().poll(&mut cx) {
            Poll::Ready(res) => {
                *guard = None;
                let res_bytes = serde_json::to_vec(&res).expect("serialize GuestResult");
                RawPollOutcome::Ready(res_bytes)
            }
            Poll::Pending => {
                let reqs = IO_BRIDGE.with(|b| std::mem::take(&mut b.borrow_mut().outbound));
                let raw_reqs = reqs
                    .into_iter()
                    .map(|(id, req)| (id, serde_json::to_vec(&req).expect("serialize HostReq")))
                    .collect();
                RawPollOutcome::Pending(raw_reqs)
            }
        }
    });

    let encoded = serde_json::to_vec(&outcome).expect("serialize RawPollOutcome");
    let len = encoded.len() as u32;
    let ptr = encoded.as_ptr() as u32;
    std::mem::forget(encoded);
    ((ptr as u64) << 32) | (len as u64)
}
