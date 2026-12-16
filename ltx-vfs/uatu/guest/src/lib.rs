//! Deterministic `wasm32-unknown-unknown` Uatu poll guest embedding upstream
//! C `sqlite3.c` and `ltx-vfs`, with the zero-copy `xFetch` cache sizes that
//! the host sets for each isolate.

#[path = "../../../../uatu/src/abi.rs"]
mod abi;
#[path = "../../src/protocol.rs"]
mod protocol;

use abi::RawDelivery;
use abi::RawPollOutcome;
use ltx_vfs::engine::BranchMode;
use ltx_vfs::engine::EngineError;
use ltx_vfs::engine::LtxDatabase;
use ltx_vfs::engine::SqlValue;
use ltx_vfs::sequencer::NodeConfig;
use ltx_vfs::sequencer::SequencerError;
use ltx_vfs::store::AsyncObjectStore;
use ltx_vfs::store::BoxFuture;
use ltx_vfs::store::CasWriteOutcome;
use ltx_vfs::store::ObjectMeta;
use ltx_vfs::store::PutCondition;
use ltx_vfs::store::StoreError;
use ltx_vfs::store::StoredObjectOpt;
use protocol::GuestOp;
use protocol::GuestResult;
use protocol::HostReq;
use protocol::HostResp;
use protocol::ObjMetaWire;
use protocol::PutCondWire;
use protocol::RowOp;
use std::cell::Cell;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::future::Future;
use std::pin::Pin;
use std::task::Context;
use std::task::Poll;
use std::task::RawWaker;
use std::task::RawWakerVTable;
use std::task::Waker;

#[link(wasm_import_module = "env")]
extern "C" {
    fn host_now_ms() -> f64;
}

fn current_now_ms() -> i64 {
    // SAFETY: Deterministic virtual clock supplied by `uatu`'s Wasmtime host.
    (unsafe { host_now_ms() }) as i64
}

// ---------------------------------------------------------------------------
// Cooperative Poll-ABI I/O Bridge
// ---------------------------------------------------------------------------

#[derive(Default)]
struct IoBridge {
    next_req_id: u64,
    outbound: Vec<(u64, HostReq)>,
    ready: BTreeMap<u64, HostResp>,
}

type BoxedTask = Pin<Box<dyn Future<Output = GuestResult>>>;

struct IsolateState {
    db: LtxDatabase,
}

thread_local! {
    static IO_BRIDGE: RefCell<IoBridge> = RefCell::new(IoBridge::default());
    static ACTIVE_TASK: RefCell<Option<BoxedTask>> = const { RefCell::new(None) };
    static ISOLATE: RefCell<Option<IsolateState>> = const { RefCell::new(None) };
    static RETRIES: Cell<u32> = const { Cell::new(0) };
    static MAX_READ_BYTES: Cell<u64> = const { Cell::new(0) };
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
        IO_BRIDGE.with(|b| match b.borrow_mut().ready.remove(&id) {
            Some(resp) => Poll::Ready(resp),
            None => Poll::Pending,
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

/// Sends a request, and sends it again after a storage error as many times
/// as the isolate's `retries` allows.
async fn retried_call(req: HostReq) -> HostResp {
    let mut retries = RETRIES.with(Cell::get);
    loop {
        let resp = host_call(req.clone()).await;
        if retries == 0 || !matches!(resp, HostResp::StorageErr(_)) {
            return resp;
        }
        retries -= 1;
    }
}

/// Reads `len` bytes of `key` at `offset`, in ranges of at most the
/// isolate's `max_read_bytes`.
async fn read_range(key: String, offset: u64, len: u64) -> HostResp {
    let max = MAX_READ_BYTES.with(Cell::get);
    if max == 0 || len <= max {
        return retried_call(HostReq::R2GetRange { key, offset, len }).await;
    }
    let end = offset.saturating_add(len);
    let mut out = Vec::new();
    let mut at = offset;
    while at < end {
        let n = max.min(end - at);
        match retried_call(HostReq::R2GetRange {
            key: key.clone(),
            offset: at,
            len: n,
        })
        .await
        {
            HostResp::BytesOpt(Some(b)) => {
                let short = (b.len() as u64) < n;
                out.extend_from_slice(&b);
                if short {
                    break;
                }
                at += n;
            }
            other => return other,
        }
    }
    HostResp::BytesOpt(Some(out))
}

/// Reads all of `key`. A segment bigger than the isolate's `max_read_bytes`
/// is read in ranges after a HEAD.
async fn read_object(key: String) -> HostResp {
    let max = MAX_READ_BYTES.with(Cell::get);
    if max > 0 && key.ends_with(".ltx") {
        match retried_call(HostReq::R2Head { key: key.clone() }).await {
            HostResp::MetaOpt(Some(m)) if m.size > max => {
                return match read_range(key, 0, m.size).await {
                    HostResp::BytesOpt(Some(b)) => HostResp::ObjOpt(Some((b, m))),
                    HostResp::BytesOpt(None) => HostResp::ObjOpt(None),
                    other => other,
                };
            }
            HostResp::StorageErr(e) => return HostResp::StorageErr(e),
            _ => {}
        }
    }
    retried_call(HostReq::R2GetWithMeta { key }).await
}

fn noop_waker() -> Waker {
    fn clone(_: *const ()) -> RawWaker {
        RawWaker::new(std::ptr::null(), &VTABLE)
    }
    fn noop(_: *const ()) {}
    static VTABLE: RawWakerVTable = RawWakerVTable::new(clone, noop, noop, noop);
    // SAFETY: Stateless no-op waker over null pointer.
    unsafe { Waker::from_raw(RawWaker::new(std::ptr::null(), &VTABLE)) }
}

// ---------------------------------------------------------------------------
// AsyncObjectStore backed by Uatu host calls
// ---------------------------------------------------------------------------

struct GuestR2Store;

fn wire_to_meta(m: ObjMetaWire) -> ObjectMeta {
    ObjectMeta {
        key: m.key,
        etag: m.etag,
        size: m.size,
        last_modified_ms: m.last_modified_ms,
    }
}

impl AsyncObjectStore for GuestR2Store {
    fn get_with_meta<'a>(
        &'a self,
        key: &'a str,
    ) -> BoxFuture<'a, Result<StoredObjectOpt, StoreError>> {
        let k = key.to_string();
        Box::pin(async move {
            match read_object(k).await {
                HostResp::ObjOpt(opt) => Ok(opt.map(|(b, m)| (b, wire_to_meta(m)))),
                HostResp::StorageErr(e) => Err(StoreError::Transient(e)),
                other => Err(StoreError::Permanent(format!(
                    "unexpected R2GetWithMeta response: {other:?}"
                ))),
            }
        })
    }

    fn get_range<'a>(
        &'a self,
        key: &'a str,
        offset: u64,
        len: u64,
    ) -> BoxFuture<'a, Result<Option<Vec<u8>>, StoreError>> {
        let k = key.to_string();
        Box::pin(async move {
            match read_range(k, offset, len).await {
                HostResp::BytesOpt(opt) => Ok(opt),
                HostResp::StorageErr(e) => Err(StoreError::Transient(e)),
                other => Err(StoreError::Permanent(format!(
                    "unexpected R2GetRange response: {other:?}"
                ))),
            }
        })
    }

    fn head<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<Option<ObjectMeta>, StoreError>> {
        let k = key.to_string();
        Box::pin(async move {
            match retried_call(HostReq::R2Head { key: k }).await {
                HostResp::MetaOpt(opt) => Ok(opt.map(wire_to_meta)),
                HostResp::StorageErr(e) => Err(StoreError::Transient(e)),
                other => Err(StoreError::Permanent(format!(
                    "unexpected R2Head response: {other:?}"
                ))),
            }
        })
    }

    fn put_conditional<'a>(
        &'a self,
        key: &'a str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> BoxFuture<'a, Result<CasWriteOutcome, StoreError>> {
        let k = key.to_string();
        let cond_wire = match condition {
            PutCondition::Unconditional => PutCondWire::Unconditional,
            PutCondition::IfNoneMatchStar => PutCondWire::IfNoneMatchStar,
            PutCondition::IfMatch(etag) => PutCondWire::IfMatch(etag),
        };
        // A write to a new key is safe to send again: a retry of an
        // `If-None-Match: *` segment write that already landed gets a 412,
        // and the sequencer picks another key. A retry of any other
        // conditional write would report a conflict that its first try
        // caused.
        let retry = match &cond_wire {
            PutCondWire::Unconditional => true,
            PutCondWire::IfNoneMatchStar => k.ends_with(".ltx"),
            PutCondWire::IfMatch(_) => false,
        };
        Box::pin(async move {
            let req = HostReq::R2PutConditional {
                key: k,
                data,
                condition: cond_wire,
                now_ms,
            };
            let resp = if retry {
                retried_call(req).await
            } else {
                host_call(req).await
            };
            match resp {
                HostResp::CasCommitted(m) => Ok(CasWriteOutcome::Committed(wire_to_meta(m))),
                HostResp::CasConflict(cur) => {
                    Ok(CasWriteOutcome::PreconditionFailed { current_etag: cur })
                }
                HostResp::StorageErr(e) => Err(StoreError::Transient(e)),
                other => Err(StoreError::Permanent(format!(
                    "unexpected R2PutConditional response: {other:?}"
                ))),
            }
        })
    }

    fn delete<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<(), StoreError>> {
        let k = key.to_string();
        Box::pin(async move {
            match host_call(HostReq::R2Delete { key: k }).await {
                HostResp::OkUnit => Ok(()),
                HostResp::StorageErr(e) => Err(StoreError::Transient(e)),
                other => Err(StoreError::Permanent(format!(
                    "unexpected R2Delete response: {other:?}"
                ))),
            }
        })
    }

    fn list_prefix<'a>(
        &'a self,
        prefix: &'a str,
    ) -> BoxFuture<'a, Result<Vec<ObjectMeta>, StoreError>> {
        let p = prefix.to_string();
        Box::pin(async move {
            match retried_call(HostReq::R2ListPrefix { prefix: p }).await {
                HostResp::List(items) => Ok(items.into_iter().map(wire_to_meta).collect()),
                HostResp::StorageErr(e) => Err(StoreError::Transient(e)),
                other => Err(StoreError::Permanent(format!(
                    "unexpected R2ListPrefix response: {other:?}"
                ))),
            }
        })
    }
}

async fn take_or_init_db() -> LtxDatabase {
    let existing = ISOLATE.with(|cell| cell.borrow_mut().take().map(|s| s.db));
    if let Some(db) = existing {
        return db;
    }
    let iso = match host_call(HostReq::RegisterIsolate).await {
        HostResp::Isolate(iso) => iso,
        other => panic!("unexpected RegisterIsolate response: {other:?}"),
    };
    RETRIES.with(|r| r.set(iso.retries));
    MAX_READ_BYTES.with(|m| m.set(iso.max_read_bytes));
    let cfg = NodeConfig {
        node_id: iso.node_id,
        db_id: "dst".to_string(),
        tier1_frames: iso.tier1_frames,
        tier2_bytes: iso.tier2_bytes,
        prefetch_max_bytes: iso.prefetch_max_bytes,
        lease_ttl_ms: iso.lease_ttl_ms,
        l0_compact_threshold: 3,
        gc_grace_ms: 60_000,
        ..NodeConfig::default()
    };
    LtxDatabase::new_sans_io(format!("dst-{}.db", iso.id), cfg, current_now_ms())
}

fn return_db(db: LtxDatabase) {
    ISOLATE.with(|cell| {
        *cell.borrow_mut() = Some(IsolateState { db });
    });
}

fn rejected(db: &LtxDatabase, err: EngineError) -> GuestResult {
    let fenced = matches!(
        err,
        EngineError::Sequencer(
            SequencerError::Fenced { .. }
                | SequencerError::CasConflict(_)
                | SequencerError::LeaseHeldByOther { .. }
        )
    );
    let m = db.metrics();
    GuestResult::Rejected {
        reason: err.to_string(),
        fenced,
        checksum_failures: m.ltx_checksum_failures_total,
        active_borrows: db.active_xfetch_borrows(),
        leftovers_removed: 0,
    }
}

async fn inspect_orders_columns(
    db: &mut LtxDatabase,
    store: &GuestR2Store,
    branch: &str,
    now_ms: i64,
) -> Result<(bool, bool, bool), EngineError> {
    let info = db
        .execute_async(
            store,
            Some(branch),
            None,
            "PRAGMA table_info(orders);",
            now_ms,
        )
        .await?;
    if info.rows.is_empty() {
        return Ok((false, false, false));
    }
    let mut has_note = false;
    let mut has_tag = false;
    for row in &info.rows {
        if let Some(SqlValue::Text(col_name)) = row.get(1) {
            if col_name.eq_ignore_ascii_case("note") {
                has_note = true;
            }
            if col_name.eq_ignore_ascii_case("tag") {
                has_tag = true;
            }
        }
    }
    Ok((true, has_note, has_tag))
}

async fn run_op(op: GuestOp) -> GuestResult {
    let mut db = take_or_init_db().await;
    let store = GuestR2Store;
    let now_ms = current_now_ms();

    let res = match op {
        GuestOp::GroupWrite { branch, ops } => {
            let step = async {
                let (exists, mut has_note, _) =
                    inspect_orders_columns(&mut db, &store, &branch, now_ms).await?;
                if !exists {
                    db.execute_async(
                        &store,
                        Some(&branch),
                        None,
                        "CREATE TABLE IF NOT EXISTS orders (id INTEGER PRIMARY KEY, amount INTEGER NOT NULL, note TEXT); \
                         CREATE INDEX IF NOT EXISTS idx_orders_amount ON orders(amount);",
                        now_ms,
                    )
                    .await?;
                    has_note = true;
                }
                let stmts: Vec<String> = ops
                    .iter()
                    .map(|rop| match rop {
                        RowOp::Upsert { id, amount, note } => {
                            let clean = note.replace('\'', "");
                            if has_note {
                                format!(
                                    "INSERT OR REPLACE INTO orders(id, amount, note) VALUES ({id}, {amount}, '{clean}')"
                                )
                            } else {
                                format!(
                                    "INSERT OR REPLACE INTO orders(id, amount) VALUES ({id}, {amount})"
                                )
                            }
                        }
                        RowOp::Delete { id } => format!("DELETE FROM orders WHERE id = {id}"),
                    })
                    .collect();
                let gc = db
                    .execute_group_commit_async(&store, &branch, &stmts, 16 * 1024, now_ms)
                    .await?;
                Ok::<GuestResult, EngineError>(GuestResult::WriteCommitted {
                    branch,
                    tip_txid: gc.tip_txid,
                    coalesced_pages: gc.dirty_pages_coalesced,
                    fenced_demotions: db.metrics().leader_fenced_demotions_total,
                    active_borrows: db.active_xfetch_borrows(),
                })
            };
            match step.await {
                Ok(ok) => ok,
                Err(e) => rejected(&db, e),
            }
        }
        GuestOp::ReadVerify {
            branch,
            min_txid,
            switch_branches,
            corrupt_tier2,
        } => {
            if corrupt_tier2 {
                let _ = db.corrupt_tier2_tail_for_test();
            }
            let step = async {
                for sw in &switch_branches {
                    let _ = db
                        .execute_async(
                            &store,
                            Some(sw),
                            None,
                            "SELECT COUNT(*) FROM sqlite_schema;",
                            now_ms,
                        )
                        .await;
                }
                let (exists, has_note_col, has_tag_col) =
                    inspect_orders_columns(&mut db, &store, &branch, now_ms).await?;
                let ic = db
                    .execute_async(
                        &store,
                        Some(&branch),
                        min_txid,
                        "PRAGMA integrity_check;",
                        now_ms,
                    )
                    .await?;
                let integrity_ok = ic.rows.first().and_then(|r| r.first())
                    == Some(&SqlValue::Text("ok".to_string()));
                let fk = db
                    .execute_async(
                        &store,
                        Some(&branch),
                        None,
                        "PRAGMA foreign_key_check;",
                        now_ms,
                    )
                    .await?;
                let fk_ok = fk.rows.is_empty();

                let mut rows = Vec::new();
                let tip_txid;
                if exists {
                    let qr = db
                        .execute_async(
                            &store,
                            Some(&branch),
                            min_txid,
                            "SELECT id, amount FROM orders ORDER BY id ASC;",
                            now_ms,
                        )
                        .await?;
                    tip_txid = qr.tip_txid;
                    for r in qr.rows {
                        if let (Some(SqlValue::Integer(id)), Some(SqlValue::Integer(amt))) =
                            (r.first(), r.get(1))
                        {
                            rows.push((*id, *amt));
                        }
                    }
                } else {
                    tip_txid = ic.tip_txid;
                }

                // Touch `head` check on current ref once so `HostReq::R2Head` stays exercised in coverage.
                let _ = store.head(&format!("dst/refs/{branch}.json")).await;

                Ok::<GuestResult, EngineError>(GuestResult::ReadSnapshot {
                    branch,
                    tip_txid,
                    rows,
                    has_note_col,
                    has_tag_col,
                    integrity_ok,
                    fk_ok,
                    xfetch_hits: db.metrics().vfs_xfetch_hits,
                    active_borrows: db.active_xfetch_borrows(),
                })
            };
            match step.await {
                Ok(ok) => ok,
                Err(e) => rejected(&db, e),
            }
        }
        GuestOp::Request { branch, sql } => {
            let step = async {
                // A first request on an isolate has no connection to read yet.
                db.execute_async(&store, Some(&branch), None, "SELECT 1;", now_ms)
                    .await?;
                let before = db.session_state()?;
                let outcome = db
                    .execute_standalone_async(&store, Some(&branch), None, &sql, now_ms)
                    .await;
                let (error, changes) = match &outcome {
                    Ok(qr) => (None, qr.changes),
                    Err(e) => (Some(e.to_string()), 0),
                };
                let session = db.session_state()?;
                // This read runs on the connection the request left, so rows from a
                // transaction that it left open would show up here.
                let read = db
                    .execute_async(
                        &store,
                        Some(&branch),
                        None,
                        "SELECT id, amount FROM orders ORDER BY id ASC;",
                        now_ms,
                    )
                    .await;
                let (tip_txid, rows) = match read {
                    Ok(qr) => {
                        let rows = qr
                            .rows
                            .iter()
                            .filter_map(|r| match (r.first(), r.get(1)) {
                                (Some(SqlValue::Integer(id)), Some(SqlValue::Integer(amt))) => {
                                    Some((*id, *amt))
                                }
                                _ => None,
                            })
                            .collect();
                        (qr.tip_txid, Some(rows))
                    }
                    Err(_) => (0, None),
                };
                Ok::<GuestResult, EngineError>(GuestResult::RequestDone {
                    branch,
                    error,
                    changes,
                    before,
                    session,
                    tip_txid,
                    rows,
                    active_borrows: db.active_xfetch_borrows(),
                })
            };
            match step.await {
                Ok(ok) => ok,
                Err(e) => rejected(&db, e),
            }
        }
        GuestOp::KeyedRequest { key, id } => {
            let sql = format!(
                "INSERT INTO orders (id, amount) VALUES ({id}, 0) \
                 ON CONFLICT (id) DO UPDATE SET amount = amount + 1;"
            );
            let outcome = db
                .execute_standalone_keyed_async(
                    &store,
                    Some("main"),
                    None,
                    &sql,
                    Some(&key),
                    now_ms,
                )
                .await;
            let (txid, error) = match outcome {
                Ok(qr) => (Some(qr.tip_txid), None),
                Err(e) => (None, Some(e.to_string())),
            };
            GuestResult::KeyedRequestDone {
                key,
                txid,
                error,
                active_borrows: db.active_xfetch_borrows(),
            }
        }
        GuestOp::CreateBranch {
            name,
            parent,
            schema_only,
            ttl_ms,
        } => {
            let mode = if schema_only {
                BranchMode::SchemaOnly
            } else {
                BranchMode::Cow
            };
            match db
                .create_branch_async(&store, &name, &parent, mode, ttl_ms, now_ms)
                .await
            {
                Ok(bref) => GuestResult::BranchCreated {
                    name,
                    fork_txid: bref.fork_txid,
                    schema_only,
                },
                Err(e) => rejected(&db, e),
            }
        }
        GuestOp::PrepareBranchDdl {
            branch,
            category_b_shadow,
            unique,
        } => {
            let step = async {
                let (exists, _, has_tag) =
                    inspect_orders_columns(&mut db, &store, &branch, now_ms).await?;
                if !exists {
                    return Err(EngineError::InvalidArgument(format!(
                        "orders table missing on branch '{branch}'"
                    )));
                }
                let ddl = if unique {
                    // A `UNIQUE` column that rows copied from `main` can't fill: the shadow
                    // table gives each of them the default.
                    "BEGIN IMMEDIATE; \
                     CREATE TABLE orders_v2 (id INTEGER PRIMARY KEY, amount INTEGER NOT NULL, grp INTEGER NOT NULL DEFAULT 0, UNIQUE (grp)); \
                     INSERT INTO orders_v2(id, amount, grp) SELECT id, amount, id FROM orders; \
                     DROP TABLE orders; \
                     ALTER TABLE orders_v2 RENAME TO orders; \
                     CREATE INDEX idx_orders_amount ON orders(amount); \
                     COMMIT;"
                } else if category_b_shadow {
                    // Category B rewrite: drop `note` column and enforce `CHECK (amount >= 0)`!
                    "BEGIN IMMEDIATE; \
                     CREATE TABLE orders_v2 (id INTEGER PRIMARY KEY, amount INTEGER NOT NULL CHECK (amount >= 0)); \
                     INSERT INTO orders_v2(id, amount) SELECT id, amount FROM orders WHERE amount >= 0; \
                     DROP TABLE orders; \
                     ALTER TABLE orders_v2 RENAME TO orders; \
                     CREATE INDEX idx_orders_amount ON orders(amount); \
                     COMMIT;"
                } else if !has_tag {
                    // Category A direct non-blocking DDL: add column with constant default!
                    "ALTER TABLE orders ADD COLUMN tag TEXT NOT NULL DEFAULT 'v2';"
                } else {
                    "CREATE INDEX IF NOT EXISTS idx_orders_tag ON orders(tag);"
                };
                let qr = db
                    .execute_async(&store, Some(&branch), None, ddl, now_ms)
                    .await?;
                // Exercise `deploy_diff_async` pre-check on the prepared branch.
                let _ = db
                    .deploy_diff_async(&store, &branch, "main", now_ms)
                    .await?;
                Ok::<GuestResult, EngineError>(GuestResult::BranchDdlPrepared {
                    branch,
                    category_b_shadow,
                    tip_txid: qr.tip_txid,
                })
            };
            match step.await {
                Ok(ok) => ok,
                Err(e) => rejected(&db, e),
            }
        }
        GuestOp::DeployBranch {
            source,
            target,
            chunk_rows,
        } => {
            match db
                .deploy_branch_async(&store, &source, &target, chunk_rows, now_ms)
                .await
            {
                Ok(out) => GuestResult::Deployed {
                    source,
                    target,
                    shadow_tables_copied: out.shadow_tables_copied,
                    backfill_batches: out.backfill_batches,
                    tip_txid: out.new_tip_txid,
                },
                Err(e) => {
                    // The deploy cleans up after itself unless it lost the lease or the store
                    // failed, so the caller removes what is left.
                    let removed = db
                        .remove_deploy_leftovers_async(&store, &target, now_ms)
                        .await
                        .map_or(0, |names| names.len());
                    match rejected(&db, e) {
                        GuestResult::Rejected {
                            reason,
                            fenced,
                            checksum_failures,
                            active_borrows,
                            ..
                        } => GuestResult::Rejected {
                            reason,
                            fenced,
                            checksum_failures,
                            active_borrows,
                            leftovers_removed: removed,
                        },
                        other => other,
                    }
                }
            }
        }
        GuestOp::RevertDeploy { target } => {
            match db.revert_deploy_async(&store, &target, now_ms).await {
                Ok(tip_txid) => GuestResult::Reverted { target, tip_txid },
                Err(e) => rejected(&db, e),
            }
        }
        GuestOp::CompactAndGc { branch, run_gc } => {
            let step = async {
                let compacted = db
                    .compact_branch_async(&store, &branch, false, now_ms)
                    .await?;
                let (expired_branches, deleted_segments) = if run_gc {
                    let rep = db.gc_sweep_async(&store, now_ms).await?;
                    (rep.expired_branches, rep.deleted_segments.len())
                } else {
                    (Vec::new(), 0)
                };
                Ok::<GuestResult, EngineError>(GuestResult::MaintenanceDone {
                    compacted,
                    expired_branches,
                    deleted_segments,
                })
            };
            match step.await {
                Ok(ok) => ok,
                Err(e) => rejected(&db, e),
            }
        }
    };

    return_db(db);
    res
}

// ---------------------------------------------------------------------------
// Exported Uatu Poll-Guest Wasm ABI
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
    // SAFETY: Pointer/length previously allocated via `guest_alloc`.
    unsafe {
        let _ = Vec::from_raw_parts(ptr as *mut u8, 0, len as usize);
    }
}

#[no_mangle]
pub extern "C" fn guest_start(op_ptr: u32, op_len: u32) {
    // SAFETY: Host writes `op_len` valid bytes at `op_ptr`.
    let bytes = unsafe { std::slice::from_raw_parts(op_ptr as *const u8, op_len as usize) };
    let op: GuestOp = serde_json::from_slice(bytes).expect("valid GuestOp JSON");
    IO_BRIDGE.with(|b| *b.borrow_mut() = IoBridge::default());
    ACTIVE_TASK.with(|t| *t.borrow_mut() = Some(Box::pin(run_op(op))));
}

#[no_mangle]
pub extern "C" fn guest_deliver(resp_ptr: u32, resp_len: u32) {
    // SAFETY: Host writes `resp_len` valid bytes at `resp_ptr`.
    let bytes = unsafe { std::slice::from_raw_parts(resp_ptr as *const u8, resp_len as usize) };
    let delivery: RawDelivery = serde_json::from_slice(bytes).expect("valid RawDelivery JSON");
    let resp: HostResp = serde_json::from_slice(&delivery.resp).expect("valid HostResp JSON");
    IO_BRIDGE.with(|b| {
        b.borrow_mut().ready.insert(delivery.req_id, resp);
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
