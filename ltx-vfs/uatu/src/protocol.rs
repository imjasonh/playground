//! Wire protocol shared between `ltx-vfs`'s `uatu` harness and its
//! `wasm32-unknown-unknown` guest (`sqlite3.c` + `ltx-vfs`).

use serde::Deserialize;
use serde::Serialize;

/// One row mutation inside a group-committed OLTP batch.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum RowOp {
    Upsert { id: i64, amount: i64, note: String },
    Delete { id: i64 },
}

/// Operation dispatched to a simulated `ltx-vfs` Wasm guest isolate.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum GuestOp {
    /// Ensure base `orders` schema exists and execute a group-committed OLTP batch.
    GroupWrite { branch: String, ops: Vec<RowOp> },
    /// Optionally cycle `PRAGMA ltx_branch` across branches, optionally corrupt a Tier 2
    /// slab frame, and read + integrity-check `branch`.
    ReadVerify {
        branch: String,
        min_txid: Option<u64>,
        switch_branches: Vec<String>,
        corrupt_tier2: bool,
    },
    /// Fork a CoW or `schema_only` branch from `parent`.
    CreateBranch {
        name: String,
        parent: String,
        schema_only: bool,
        ttl_ms: Option<i64>,
    },
    /// Apply a Category A (`ADD COLUMN`) or Category B (`DROP COLUMN` + `CHECK`) DDL
    /// migration on a feature branch in preparation for an online Deploy Request.
    PrepareBranchDdl {
        branch: String,
        category_b_shadow: bool,
    },
    /// Execute a 4-phase online Deploy Request from `source` onto `target`.
    DeployBranch { source: String, target: String },
    /// Atomically revert `target` back to its `pre_deploy_manifest`.
    RevertDeploy { target: String },
    /// Run non-destructive leveled compaction on `branch` and optional mark-and-sweep GC.
    CompactAndGc { branch: String, run_gc: bool },
}

/// Result returned by a completed [`GuestOp`].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum GuestResult {
    WriteCommitted {
        branch: String,
        tip_txid: u64,
        coalesced_pages: u64,
        fenced_demotions: u64,
        active_borrows: usize,
    },
    ReadSnapshot {
        branch: String,
        tip_txid: u64,
        rows: Vec<(i64, i64)>,
        has_note_col: bool,
        has_tag_col: bool,
        integrity_ok: bool,
        fk_ok: bool,
        xfetch_hits: u64,
        active_borrows: usize,
    },
    BranchCreated {
        name: String,
        fork_txid: u64,
        schema_only: bool,
    },
    BranchDdlPrepared {
        branch: String,
        category_b_shadow: bool,
        tip_txid: u64,
    },
    Deployed {
        source: String,
        target: String,
        shadow_tables_copied: usize,
        backfill_batches: usize,
        tip_txid: u64,
    },
    Reverted {
        target: String,
        tip_txid: u64,
    },
    MaintenanceDone {
        compacted: bool,
        expired_branches: Vec<String>,
        deleted_segments: usize,
    },
    Rejected {
        reason: String,
        fenced: bool,
        checksum_failures: u64,
        active_borrows: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PutCondWire {
    Unconditional,
    IfNoneMatchStar,
    IfMatch(String),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObjMetaWire {
    pub key: String,
    pub etag: String,
    pub size: u64,
    pub last_modified_ms: i64,
}

/// Host call suspended across the Wasm guest boundary.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum HostReq {
    RegisterIsolate,
    R2GetWithMeta {
        key: String,
    },
    R2GetRange {
        key: String,
        offset: u64,
        len: u64,
    },
    R2Head {
        key: String,
    },
    R2PutConditional {
        key: String,
        data: Vec<u8>,
        condition: PutCondWire,
        now_ms: i64,
    },
    R2Delete {
        key: String,
    },
    R2ListPrefix {
        prefix: String,
    },
}

/// Response delivered back to a suspended Wasm guest.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum HostResp {
    IsolateId(u64),
    ObjOpt(Option<(Vec<u8>, ObjMetaWire)>),
    BytesOpt(Option<Vec<u8>>),
    MetaOpt(Option<ObjMetaWire>),
    CasCommitted(ObjMetaWire),
    CasConflict(Option<String>),
    List(Vec<ObjMetaWire>),
    OkUnit,
    StorageErr(String),
}
