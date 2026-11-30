//! `rails-server`-specific wire protocol layered over `uatu`'s generic
//! opaque-bytes guest ABI (`src/abi.rs`).

use serde::Deserialize;
use serde::Serialize;

/// An operation dispatched to a simulated `rails-server` Cloudflare Worker VM.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum GuestOp {
    /// Handle an HTTP request through `rails_server::room::handle_worker_http`.
    Http {
        method: String,
        path: String,
        query: Option<String>,
        /// Deterministic seed for `random_u64()` calls inside this Worker invocation.
        rng_seed: u64,
    },
    /// Handle an incoming WebSocket message in a room Durable Object.
    WsMessage {
        room: String,
        ws_id: u64,
        text: String,
        rng_seed: u64,
    },
    /// Handle a WebSocket close notification in a room Durable Object.
    WsClose {
        room: String,
        ws_id: u64,
        rng_seed: u64,
    },
}

/// Final result of a completed [`GuestOp`].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum GuestResult {
    Http {
        status: u16,
        body: String,
        websocket: bool,
        accepted_ws_id: Option<u64>,
    },
    WsHandled {
        ok: bool,
        error: Option<String>,
    },
    Error(String),
}

/// External Cloudflare Durable Object hostcall issued by a `rails-server` guest.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum HostReq {
    /// Acquire the single-threaded Durable Object input gate for `room`.
    BeginGate { room: String },
    /// Release the Durable Object input gate for `room`.
    EndGate { room: String },
    /// Read `room_doc` JSON from the room's Durable Object SQLite storage.
    StorageGet { room: String },
    /// Write `room_doc` JSON to the room's Durable Object SQLite storage.
    StoragePut { room: String, json: String },
    /// Accept a new hibernatable WebSocket with initial attachment JSON.
    AcceptWs {
        room: String,
        attachment_json: String,
    },
    /// List all currently open WebSockets and their attachments for `room`.
    ListSockets { room: String },
    /// Update a WebSocket's serialized attachment JSON.
    SetAttachment {
        room: String,
        ws_id: u64,
        attachment_json: String,
    },
    /// Send a text frame over a WebSocket in `room`.
    SendWs {
        room: String,
        ws_id: u64,
        text: String,
    },
}

/// Response delivered back to the suspended `rails-server` guest.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum HostResp {
    GateAcquired,
    GateBusy,
    OkUnit,
    JsonOpt(Option<String>),
    WsId(u64),
    Sockets(Vec<(u64, String)>),
    DoErr(String),
}
