//! Shared wire protocol between the `omniscience` host VM and the
//! `wasm32-unknown-unknown` `git-server` guest.
//!
//! Because every async I/O call suspends at the Wasm boundary by returning a
//! serialized [`PollOutcome::Pending`], all guest execution state (including
//! in-flight `async fn` futures) lives inside Wasm linear memory. Cloning a
//! Worker VM snapshot is therefore pure data.

use serde::{Deserialize, Serialize};

/// An operation dispatched to a simulated Cloudflare Worker VM instance.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum GuestOp {
    /// Handle an HTTP request through `git_server::http::GitHttp`.
    Http {
        method: String,
        path: String,
        headers: Vec<(String, String)>,
        body: Vec<u8>,
        /// Deterministic push nonce (used as R2 pack/segment stem on push).
        nonce: String,
    },
    /// Run one bounded maintenance repack via `git_server::maintenance::repack_with_budget`.
    Repack {
        repo: String,
        nonce: String,
        max_packs: usize,
        max_bytes: u64,
        max_objects: u64,
        grace_ms: i64,
    },
}

/// Final result of a completed [`GuestOp`].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum GuestResult {
    Http {
        status: u16,
        headers: Vec<(String, String)>,
        body: Vec<u8>,
    },
    Repack {
        /// Serialized summary of `RepackOutcome` or error string.
        ok: bool,
        outcome: String,
    },
    Error(String),
}

/// Result of one `guest_poll` step.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum PollOutcome {
    /// Guest suspended waiting on one or more concurrent external service calls
    /// (e.g. `futures::future::try_join_all` loading multiple pack indexes).
    Pending(Vec<(u64, HostReq)>),
    /// Guest finished the operation.
    Ready(GuestResult),
}

/// Response delivered back to the guest for a specific `req_id`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HostDelivery {
    pub req_id: u64,
    pub resp: HostResp,
}

/// An external service call issued by a Wasm Worker guest.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum HostReq {
    // --- R2 Store & Uploader ---
    R2Put {
        key: String,
        data: Vec<u8>,
    },
    R2Get {
        key: String,
    },
    R2GetRange {
        key: String,
        offset: u64,
        len: u64,
    },
    R2Size {
        key: String,
    },
    R2Delete {
        key: String,
    },
    R2UploadStart {
        key: String,
    },
    R2UploadWrite {
        upload_id: u64,
        chunk: Vec<u8>,
    },
    R2UploadComplete {
        upload_id: u64,
    },
    R2UploadAbort {
        upload_id: u64,
    },

    // --- Durable Object StateStore ---
    DoLoad {
        repo: String,
    },
    DoApplyPush {
        repo: String,
        delta_json: String,
    },
    DoApplyRepack {
        repo: String,
        swap_json: String,
    },
    DoRepackLease {
        repo: String,
        holder: String,
        now_ms: i64,
        ttl_ms: i64,
    },
    DoRepackUnlease {
        repo: String,
        holder: String,
    },
}

/// Response delivered back to the suspended Wasm Worker guest.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum HostResp {
    OkUnit,
    BytesOpt(Option<Vec<u8>>),
    U64(u64),
    U64Opt(Option<u64>),
    UploadId(u64),
    Bool(bool),
    Json(String),
    StorageErr(String),
    StateConflict,
    StateBackendErr(String),
}
