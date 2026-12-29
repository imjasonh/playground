//! Deterministic Wasm guest adapter for `rails-server`.
//!
//! Compiled to `wasm32-unknown-unknown` and executed inside `uatu`'s
//! multi-VM `wasmtime` cluster. Every Durable Object storage and WebSocket call
//! suspends the guest future cleanly at the Wasm boundary so full VM state
//! (linear memory + mutable globals) can be snapshotted and forked at any step.

#[path = "../../../../uatu/src/abi.rs"]
mod abi;
#[path = "../../src/protocol.rs"]
mod protocol;

use abi::RawDelivery;
use abi::RawPollOutcome;
use async_trait::async_trait;
use protocol::GuestOp;
use protocol::GuestResult;
use protocol::HostReq;
use protocol::HostResp;
use rails_server::room::handle_worker_http;
use rails_server::room::HttpReply;
use rails_server::room::RoomBackend;
use rails_server::room::RoomDoClient;
use rails_server::room::RoomDoc;
use rails_server::room::RoomHandler;
use rails_server::room::WsAttachment;
use rails_server::room::WsId;
use std::cell::Cell;
use std::cell::RefCell;
use std::future::Future;
use std::pin::Pin;
use std::task::Context;
use std::task::Poll;
use std::task::RawWaker;
use std::task::RawWakerVTable;
use std::task::Waker;

#[link(wasm_import_module = "env")]
extern "C" {
    /// Deterministic virtual wall-clock supplied by the host VM (epoch ms).
    fn host_now_ms() -> f64;
}

// ---------------------------------------------------------------------------
// Cooperative I/O bridge
// ---------------------------------------------------------------------------

#[derive(Default)]
struct IoBridge {
    next_req_id: u64,
    outbound: Vec<(u64, HostReq)>,
    ready: Vec<(u64, HostResp)>,
}

type BoxedTask = Pin<Box<dyn Future<Output = GuestResult>>>;

thread_local! {
    static IO_BRIDGE: RefCell<IoBridge> = RefCell::new(IoBridge::default());
    static ACTIVE_TASK: RefCell<Option<BoxedTask>> = const { RefCell::new(None) };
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
            if let Some(pos) = b.ready.iter().position(|(k, _)| *k == id) {
                Poll::Ready(b.ready.swap_remove(pos).1)
            } else {
                Poll::Pending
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
    // SAFETY: VTABLE functions are stateless no-ops over a null pointer.
    unsafe { Waker::from_raw(RawWaker::new(std::ptr::null(), &VTABLE)) }
}

fn next_splitmix64(state: &Cell<u64>) -> u64 {
    let s = state.get().wrapping_add(0x9E37_79B9_7F4A_7C15);
    state.set(s);
    let mut z = s;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

async fn acquire_gate(room: &str) {
    loop {
        match host_call(HostReq::BeginGate {
            room: room.to_string(),
        })
        .await
        {
            HostResp::GateAcquired => return,
            HostResp::GateBusy => continue,
            _ => return,
        }
    }
}

async fn release_gate(room: &str) {
    let _ = host_call(HostReq::EndGate {
        room: room.to_string(),
    })
    .await;
}

// ---------------------------------------------------------------------------
// Simulated Durable Object RoomBackend & Worker RoomDoClient
// ---------------------------------------------------------------------------

struct SimRoomBackend {
    room: String,
    rng_state: Cell<u64>,
    accepted_ws: Cell<Option<WsId>>,
}

impl SimRoomBackend {
    fn new(room: String, rng_seed: u64) -> Self {
        Self {
            room,
            rng_state: Cell::new(rng_seed),
            accepted_ws: Cell::new(None),
        }
    }
}

#[async_trait(?Send)]
impl RoomBackend for SimRoomBackend {
    async fn load_doc(&self) -> Result<Option<RoomDoc>, String> {
        match host_call(HostReq::StorageGet {
            room: self.room.clone(),
        })
        .await
        {
            HostResp::JsonOpt(Some(raw)) => {
                let doc: RoomDoc = serde_json::from_str(&raw)
                    .map_err(|e| format!("corrupt room_doc json: {e}"))?;
                Ok(Some(doc))
            }
            HostResp::JsonOpt(None) => Ok(None),
            HostResp::DoErr(e) => Err(e),
            other => {
                let _ = other;
                Err("unexpected resp for StorageGet".to_string())
            }
        }
    }

    async fn save_doc(&self, doc: &RoomDoc) -> Result<(), String> {
        let json = serde_json::to_string(doc).map_err(|e| format!("serialize room_doc: {e}"))?;
        match host_call(HostReq::StoragePut {
            room: self.room.clone(),
            json,
        })
        .await
        {
            HostResp::OkUnit => Ok(()),
            HostResp::DoErr(e) => Err(e),
            _ => Err("unexpected resp for StoragePut".to_string()),
        }
    }

    async fn accept_ws(&self, initial_attachment: WsAttachment) -> Result<WsId, String> {
        let attachment_json = serde_json::to_string(&initial_attachment)
            .map_err(|e| format!("serialize attachment: {e}"))?;
        match host_call(HostReq::AcceptWs {
            room: self.room.clone(),
            attachment_json,
        })
        .await
        {
            HostResp::WsId(id) => {
                self.accepted_ws.set(Some(id));
                Ok(id)
            }
            HostResp::DoErr(e) => Err(e),
            _ => Err("unexpected resp for AcceptWs".to_string()),
        }
    }

    async fn list_sockets(&self) -> Result<Vec<(WsId, WsAttachment)>, String> {
        match host_call(HostReq::ListSockets {
            room: self.room.clone(),
        })
        .await
        {
            HostResp::Sockets(list) => Ok(list
                .into_iter()
                .map(|(id, raw)| {
                    let att = serde_json::from_str(&raw).unwrap_or_default();
                    (id, att)
                })
                .collect()),
            HostResp::DoErr(e) => Err(e),
            _ => Err("unexpected resp for ListSockets".to_string()),
        }
    }

    async fn set_attachment(&self, ws: WsId, attachment: WsAttachment) -> Result<(), String> {
        let attachment_json =
            serde_json::to_string(&attachment).map_err(|e| format!("serialize attachment: {e}"))?;
        match host_call(HostReq::SetAttachment {
            room: self.room.clone(),
            ws_id: ws,
            attachment_json,
        })
        .await
        {
            HostResp::OkUnit => Ok(()),
            HostResp::DoErr(e) => Err(e),
            _ => Err("unexpected resp for SetAttachment".to_string()),
        }
    }

    async fn send_ws(&self, ws: WsId, text: &str) -> Result<(), String> {
        match host_call(HostReq::SendWs {
            room: self.room.clone(),
            ws_id: ws,
            text: text.to_string(),
        })
        .await
        {
            HostResp::OkUnit => Ok(()),
            HostResp::DoErr(e) => Err(e),
            _ => Err("unexpected resp for SendWs".to_string()),
        }
    }

    fn random_u64(&self) -> u64 {
        next_splitmix64(&self.rng_state)
    }
}

struct SimDoClient {
    rng_state: Cell<u64>,
    accepted_ws: Cell<Option<WsId>>,
}

impl SimDoClient {
    fn new(rng_seed: u64) -> Self {
        Self {
            rng_state: Cell::new(rng_seed),
            accepted_ws: Cell::new(None),
        }
    }
}

#[async_trait(?Send)]
impl RoomDoClient for SimDoClient {
    async fn fetch_do(
        &self,
        room_code: &str,
        _method: &str,
        path: &str,
        query: Option<&str>,
    ) -> Result<HttpReply, String> {
        acquire_gate(room_code).await;
        let backend = SimRoomBackend::new(room_code.to_string(), self.random_u64());
        let handler = RoomHandler::new(&backend);
        let res = handler.handle_fetch(path, query).await;
        if let Some(ws_id) = backend.accepted_ws.get() {
            self.accepted_ws.set(Some(ws_id));
        }
        release_gate(room_code).await;
        res
    }

    fn random_u64(&self) -> u64 {
        next_splitmix64(&self.rng_state)
    }
}

// ---------------------------------------------------------------------------
// Operation dispatch
// ---------------------------------------------------------------------------

async fn run_op(op: GuestOp) -> GuestResult {
    // Touch deterministic host clock so clock skew/jumps are wired through ABI.
    // SAFETY: `host_now_ms` is a pure host-provided Wasm import.
    let _now = unsafe { host_now_ms() };

    match op {
        GuestOp::Http {
            method,
            path,
            query,
            rng_seed,
        } => {
            let client = SimDoClient::new(rng_seed);
            match handle_worker_http(&client, &method, &path, query.as_deref()).await {
                Ok(reply) => GuestResult::Http {
                    status: reply.status,
                    body: reply.body,
                    websocket: reply.websocket,
                    accepted_ws_id: client.accepted_ws.get(),
                },
                Err(e) => GuestResult::Error(e),
            }
        }
        GuestOp::WsMessage {
            room,
            ws_id,
            text,
            rng_seed,
        } => {
            acquire_gate(&room).await;
            let backend = SimRoomBackend::new(room.clone(), rng_seed);
            let handler = RoomHandler::new(&backend);
            let res = handler.handle_ws_message(ws_id, &text).await;
            release_gate(&room).await;
            match res {
                Ok(()) => GuestResult::WsHandled {
                    ok: true,
                    error: None,
                },
                Err(e) => GuestResult::WsHandled {
                    ok: false,
                    error: Some(e),
                },
            }
        }
        GuestOp::WsClose {
            room,
            ws_id,
            rng_seed,
        } => {
            acquire_gate(&room).await;
            let backend = SimRoomBackend::new(room.clone(), rng_seed);
            let handler = RoomHandler::new(&backend);
            let res = handler.handle_ws_close(ws_id).await;
            release_gate(&room).await;
            match res {
                Ok(()) => GuestResult::WsHandled {
                    ok: true,
                    error: None,
                },
                Err(e) => GuestResult::WsHandled {
                    ok: false,
                    error: Some(e),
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
    // SAFETY: Caller passes pointer/length previously returned by `guest_alloc`.
    unsafe {
        let _ = Vec::from_raw_parts(ptr as *mut u8, 0, len as usize);
    }
}

#[no_mangle]
pub extern "C" fn guest_start(op_ptr: u32, op_len: u32) {
    // SAFETY: Host allocates and initializes `op_len` bytes at `op_ptr`.
    let bytes = unsafe { std::slice::from_raw_parts(op_ptr as *const u8, op_len as usize) };
    let text = std::str::from_utf8(bytes).unwrap_or_else(|_| panic!("valid GuestOp utf8"));
    let op: GuestOp = serde_json::from_str(text).unwrap_or_else(|_| panic!("valid GuestOp json"));

    IO_BRIDGE.with(|b| *b.borrow_mut() = IoBridge::default());
    ACTIVE_TASK.with(|t| *t.borrow_mut() = Some(Box::pin(run_op(op))));
}

#[no_mangle]
pub extern "C" fn guest_deliver(resp_ptr: u32, resp_len: u32) {
    // SAFETY: Host allocates and initializes `resp_len` bytes at `resp_ptr`.
    let bytes = unsafe { std::slice::from_raw_parts(resp_ptr as *const u8, resp_len as usize) };
    let text = std::str::from_utf8(bytes).unwrap_or_else(|_| panic!("valid RawDelivery utf8"));
    let delivery: RawDelivery =
        serde_json::from_str(text).unwrap_or_else(|_| panic!("valid RawDelivery json"));
    let resp_text =
        std::str::from_utf8(&delivery.resp).unwrap_or_else(|_| panic!("valid HostResp utf8"));
    let resp: HostResp =
        serde_json::from_str(resp_text).unwrap_or_else(|_| panic!("valid HostResp json"));
    IO_BRIDGE.with(|b| {
        b.borrow_mut().ready.push((delivery.req_id, resp));
    });
}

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
                let res_bytes =
                    serde_json::to_vec(&res).unwrap_or_else(|_| panic!("serialize GuestResult"));
                RawPollOutcome::Ready(res_bytes)
            }
            Poll::Pending => {
                let reqs = IO_BRIDGE.with(|b| std::mem::take(&mut b.borrow_mut().outbound));
                let raw_reqs = reqs
                    .into_iter()
                    .map(|(id, req)| {
                        (
                            id,
                            serde_json::to_vec(&req)
                                .unwrap_or_else(|_| panic!("serialize HostReq")),
                        )
                    })
                    .collect();
                RawPollOutcome::Pending(raw_reqs)
            }
        }
    });

    let encoded =
        serde_json::to_vec(&outcome).unwrap_or_else(|_| panic!("serialize RawPollOutcome"));
    let len = encoded.len() as u32;
    let ptr = encoded.as_ptr() as u32;
    std::mem::forget(encoded);
    ((ptr as u64) << 32) | (len as u64)
}
