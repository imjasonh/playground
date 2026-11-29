//! `git-server`-specific wire protocol layered over `omniscience`'s generic
//! opaque-bytes guest ABI (`src/abi.rs`).

use serde::{Deserialize, Serialize};

/// An operation dispatched to a simulated `git-server` Cloudflare Worker VM.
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
        ok: bool,
        outcome: String,
    },
    Error(String),
}

/// External Cloudflare service call (R2 or Durable Object) issued by a
/// `git-server` Worker guest.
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

/// Response delivered back to the suspended `git-server` Worker guest.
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
