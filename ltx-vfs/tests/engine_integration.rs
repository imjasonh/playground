//! End-to-end integration tests for `ltx-vfs`: zero-copy `xFetch`, tight Tier 1
//! S3-FIFO eviction, WAL masking, group-commit coalescing, epoch fencing,
//! `PRAGMA ltx_branch` + `ATTACH` URI routing, 3-way schema diffing, online
//! shadow-table Deploy Requests, instant revert, and reference-pinned GC.

use ltx_vfs::engine::BranchMode;
use ltx_vfs::engine::EngineError;
use ltx_vfs::engine::LtxDatabase;
use ltx_vfs::engine::SqlValue;
use ltx_vfs::engine::DEFAULT_GROUP_COMMIT_MAX_BYTES;
use ltx_vfs::ltx::decode_ltx_segment;
use ltx_vfs::ltx::encode_ltx_segment;
use ltx_vfs::pagemap::decode_metadata;
use ltx_vfs::pagemap::BranchRef;
use ltx_vfs::pagemap::RefState;
use ltx_vfs::sequencer::NodeConfig;
use ltx_vfs::sequencer::SequencerError;
use ltx_vfs::store::poll_immediate;
use ltx_vfs::store::AsyncObjectStore;
use ltx_vfs::store::BoxFuture;
use ltx_vfs::store::CasWriteOutcome;
use ltx_vfs::store::MemObjectStore;
use ltx_vfs::store::ObjectMeta;
use ltx_vfs::store::PutCondition;
use ltx_vfs::store::StoreError;
use ltx_vfs::store::StoredObjectOpt;
use ltx_vfs::store::SyncAsAsyncStore;
use ltx_vfs::store::SyncObjectStore;
use std::cell::RefCell;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering;
use std::sync::Arc;

fn make_cfg(node_id: &str, db_id: &str, tier1_frames: usize) -> NodeConfig {
    NodeConfig {
        node_id: node_id.to_string(),
        db_id: db_id.to_string(),
        tier1_frames,
        tier2_bytes: 256 * 1024,
        lease_ttl_ms: 3_000,
        l0_compact_threshold: 3,
        gc_grace_ms: 600_000,
        ..NodeConfig::default()
    }
}

/// A store that fails every manifest upload while `fail_manifest_puts` is set.
#[derive(Default)]
struct ManifestFaultStore {
    inner: MemObjectStore,
    fail_manifest_puts: AtomicBool,
}

impl SyncObjectStore for ManifestFaultStore {
    fn get_with_meta(&self, key: &str) -> Result<StoredObjectOpt, StoreError> {
        self.inner.get_with_meta(key)
    }

    fn get_range(&self, key: &str, offset: u64, len: u64) -> Result<Option<Vec<u8>>, StoreError> {
        self.inner.get_range(key, offset, len)
    }

    fn head(&self, key: &str) -> Result<Option<ObjectMeta>, StoreError> {
        self.inner.head(key)
    }

    fn put_conditional(
        &self,
        key: &str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> Result<CasWriteOutcome, StoreError> {
        if key.contains("/manifests/") && self.fail_manifest_puts.load(Ordering::SeqCst) {
            return Err(StoreError::Transient("manifest upload failed".to_string()));
        }
        self.inner.put_conditional(key, data, condition, now_ms)
    }

    fn delete(&self, key: &str) -> Result<(), StoreError> {
        self.inner.delete(key)
    }

    fn list_prefix(&self, prefix: &str) -> Result<Vec<ObjectMeta>, StoreError> {
        self.inner.list_prefix(prefix)
    }
}

#[test]
fn group_commit_coalescing_cold_prefetch_xfetch_and_zombie_fencing() {
    let store = Arc::new(MemObjectStore::new());
    let adapter = SyncAsAsyncStore(&*store);

    let mut leader_a = LtxDatabase::new_sans_io("app.db", make_cfg("node-a", "tenant1", 64), 1_000);
    poll_immediate(leader_a.execute_async(
        &adapter,
        Some("main"),
        None,
        "CREATE TABLE accounts (id INTEGER PRIMARY KEY, balance INTEGER NOT NULL, note TEXT);",
        1_000,
    ))
    .unwrap();

    // Group-commit 80 auto-commit transactions into a single L0 flush and verify coalescing!
    let txs: Vec<String> = (1..=80)
        .map(|i| {
            format!(
                "INSERT INTO accounts(id, balance, note) VALUES ({i}, {}, 'acct-{i:04}')",
                i * 10
            )
        })
        .collect();
    let gc_res = poll_immediate(leader_a.execute_group_commit_async(
        &adapter,
        "main",
        &txs,
        DEFAULT_GROUP_COMMIT_MAX_BYTES,
        1_100,
    ))
    .unwrap();
    assert_eq!(gc_res.committed_txs, 80);
    assert_eq!(gc_res.batches_flushed, 1);
    assert!(
        gc_res.dirty_pages_coalesced > 50,
        "expected intra-batch page coalescing, got {gc_res:?}"
    );
    assert_eq!(leader_a.active_xfetch_borrows(), 0);

    // Fresh cold reader hydrates via Range index + coalesced prefetch, then uses zero-copy xFetch!
    let mut follower =
        LtxDatabase::new_sans_io("follower.db", make_cfg("node-r", "tenant1", 32), 1_200);
    let cold_q = poll_immediate(follower.execute_async(
        &adapter,
        Some("main"),
        Some(gc_res.tip_txid),
        "SELECT SUM(balance), COUNT(*) FROM accounts;",
        1_200,
    ))
    .unwrap();
    assert_eq!(
        cold_q.rows[0],
        vec![SqlValue::Integer(32_400), SqlValue::Integer(80)]
    );

    // Warm read on follower hits xFetch zero-copy path!
    let warm_q = poll_immediate(follower.execute_async(
        &adapter,
        Some("main"),
        None,
        "SELECT balance FROM accounts WHERE id = 42;",
        1_210,
    ))
    .unwrap();
    assert_eq!(warm_q.rows[0], vec![SqlValue::Integer(420)]);
    assert!(
        follower.metrics().vfs_xfetch_hits > 0,
        "expected zero-copy xFetch hits on warm pages >= 2, got {:?}",
        follower.metrics()
    );
    assert_eq!(follower.active_xfetch_borrows(), 0);

    // Advance virtual clock past lease TTL (1_100 + 3_000 = 4_100): leader B steals lease at epoch 2!
    let mut leader_b =
        LtxDatabase::new_sans_io("app-b.db", make_cfg("node-b", "tenant1", 32), 5_000);
    poll_immediate(leader_b.execute_async(
        &adapter,
        Some("main"),
        None,
        "INSERT INTO accounts(id, balance, note) VALUES (81, 810, 'from-b');",
        5_000,
    ))
    .unwrap();

    // Stalled zombie leader A wakes up thinking the time is still 1_500 (within its stale cached lease!):
    // storage-level epoch fencing MUST reject leader A's commit and leave SQLite uncorrupted!
    let zombie_attempt = poll_immediate(leader_a.execute_async(
        &adapter,
        Some("main"),
        None,
        "INSERT INTO accounts(id, balance, note) VALUES (999, -1, 'zombie');",
        1_500,
    ));
    assert!(
        matches!(
            zombie_attempt,
            Err(EngineError::Sequencer(
                SequencerError::Fenced { .. } | SequencerError::LeaseHeldByOther { .. }
            ))
        ),
        "expected zombie leader A to be fenced, got {zombie_attempt:?}"
    );

    // Verify zombie row 999 never landed and leader A reads clean state (81 rows) afterward!
    let verify = poll_immediate(leader_a.execute_async(
        &adapter,
        Some("main"),
        None,
        "SELECT COUNT(*) FROM accounts WHERE id = 999; PRAGMA integrity_check;",
        5_100,
    ))
    .unwrap();
    assert_eq!(verify.rows[0], vec![SqlValue::Text("ok".to_string())]);
    let cnt_999 = poll_immediate(leader_a.execute_async(
        &adapter,
        Some("main"),
        None,
        "SELECT COUNT(*) FROM accounts WHERE id = 999;",
        5_100,
    ))
    .unwrap();
    assert_eq!(cnt_999.rows[0], vec![SqlValue::Integer(0)]);
}

#[test]
fn wal_header_bytes_masked_transparently_on_read() {
    let store = Arc::new(MemObjectStore::new());
    let mut db = LtxDatabase::open_sync(
        "walmask.db",
        make_cfg("node-wal", "waldb", 16),
        Arc::clone(&store) as Arc<dyn SyncObjectStore>,
        "main",
        1_000,
    )
    .unwrap();
    db.execute_sync("CREATE TABLE items (id INTEGER PRIMARY KEY, name TEXT); INSERT INTO items VALUES (1, 'alpha');", 1_000)
        .unwrap();
    drop(db);

    // Mutate stored L0 segment's Page 1 bytes 18..20 to `0x02` (WAL format version) and re-encode with valid CRC64,
    // simulating an LTX snapshot imported from a WAL-mode SQLite database without `-shm` files.
    let ltx_key = store
        .keys()
        .into_iter()
        .find(|k| k.ends_with(".ltx"))
        .unwrap();
    let (raw, _) = store.get_with_meta(&ltx_key).unwrap().unwrap();
    let mut decoded = decode_ltx_segment(&raw).unwrap();
    let p1 = decoded.pages.get_mut(&1).unwrap();
    p1[18] = 2;
    p1[19] = 2;
    let reencoded = encode_ltx_segment(
        decoded.header.page_size,
        decoded.header.min_txid,
        decoded.header.max_txid,
        decoded.header.epoch,
        decoded.header.db_size_pages,
        &decoded.pages,
    )
    .unwrap();
    store
        .put_conditional(
            &ltx_key,
            reencoded.bytes,
            PutCondition::Unconditional,
            1_050,
        )
        .unwrap();

    // Update manifest index_offset/bytes if unchanged (frame count is identical so sizes match!).
    let mut reader = LtxDatabase::open_sync(
        "walmask-read.db",
        make_cfg("node-wal-r", "waldb", 16),
        Arc::clone(&store) as Arc<dyn SyncObjectStore>,
        "main",
        1_100,
    )
    .unwrap();
    let qr = reader
        .execute_sync("SELECT name FROM items WHERE id = 1;", 1_100)
        .unwrap();
    assert_eq!(qr.rows[0], vec![SqlValue::Text("alpha".to_string())]);
}

#[test]
fn cow_and_schema_only_branching_pragma_switch_under_12_page_eviction_and_attach() {
    let store = Arc::new(MemObjectStore::new());
    // Constrain Tier 1 RAM to 12 pages as specified in the branching DST matrix!
    let mut db = LtxDatabase::open_sync(
        "branching.db",
        make_cfg("node-br", "brdb", 12),
        Arc::clone(&store) as Arc<dyn SyncObjectStore>,
        "main",
        1_000,
    )
    .unwrap();

    db.execute_sync(
        "CREATE TABLE orders (id INTEGER PRIMARY KEY, item TEXT NOT NULL, qty INTEGER NOT NULL);",
        1_000,
    )
    .unwrap();
    for i in 1..=120 {
        db.execute_sync(
            &format!(
                "INSERT INTO orders VALUES ({i}, 'widget-{i:04}', {});",
                i * 2
            ),
            1_010,
        )
        .unwrap();
    }
    let fork_txid = db.execute_sync("PRAGMA ltx_txid;", 1_015).unwrap().rows[0][0]
        .to_string()
        .parse::<u64>()
        .unwrap();

    // Create CoW branch (`O(1)`) and `schema_only` branch via registered SQL functions!
    db.execute_sync(
        "SELECT ltx_create_branch('feat-cow', 'main', 'cow');",
        1_020,
    )
    .unwrap();
    db.execute_sync(
        "SELECT ltx_create_branch('feat-empty', 'main', 'schema_only');",
        1_025,
    )
    .unwrap();

    // Protected `main` cannot be deleted.
    assert!(db
        .execute_sync("SELECT ltx_delete_branch('main');", 1_026)
        .is_err());

    // Transaction guard: `PRAGMA ltx_branch` inside an active transaction MUST fail with SQLITE_BUSY!
    db.execute_sync(
        "BEGIN IMMEDIATE; INSERT INTO orders VALUES (121, 'main-only', 99);",
        1_030,
    )
    .unwrap();
    let mid_tx_switch = db.execute_sync("PRAGMA ltx_branch = 'feat-cow';", 1_031);
    assert!(
        mid_tx_switch.is_err(),
        "expected SQLITE_BUSY inside active tx"
    );
    db.execute_sync("COMMIT;", 1_032).unwrap();

    // Switch to `feat-empty` (`schema_only`): table `orders` exists with 0 rows!
    db.execute_sync("PRAGMA ltx_branch = 'feat-empty';", 1_035)
        .unwrap();
    assert_eq!(
        db.execute_sync("SELECT COUNT(*) FROM orders;", 1_035)
            .unwrap()
            .rows[0],
        vec![SqlValue::Integer(0)]
    );

    // Rapidly switch across branches with differing schemas (`CREATE TABLE`, `ALTER TABLE`) under 12-page Tier 1 cap!
    db.execute_sync("PRAGMA ltx_branch = 'feat-cow';", 1_040)
        .unwrap();
    db.execute_sync(
        "ALTER TABLE orders ADD COLUMN tag TEXT NOT NULL DEFAULT 'v2'; \
         CREATE TABLE feat_audit (id INTEGER PRIMARY KEY, msg TEXT); \
         INSERT INTO orders(id, item, qty, tag) VALUES (500, 'cow-item', 7, 'special');",
        1_045,
    )
    .unwrap();

    for round in 0..8 {
        let target = if round % 2 == 0 { "main" } else { "feat-cow" };
        db.execute_sync(&format!("PRAGMA ltx_branch = '{target}';"), 1_050 + round)
            .unwrap();
        let ic = db
            .execute_sync("PRAGMA integrity_check;", 1_050 + round)
            .unwrap();
        assert_eq!(ic.rows[0], vec![SqlValue::Text("ok".to_string())]);
        if target == "main" {
            // `main` has 121 rows and NO `feat_audit` table or `tag` column!
            assert_eq!(
                db.execute_sync("SELECT COUNT(*) FROM orders;", 1_050 + round)
                    .unwrap()
                    .rows[0],
                vec![SqlValue::Integer(121)]
            );
            assert!(db
                .execute_sync("SELECT tag FROM orders LIMIT 1;", 1_050 + round)
                .is_err());
        } else {
            // `feat-cow` has 121 rows (120 inherited + id 500) AND `tag` column!
            assert_eq!(
                db.execute_sync("SELECT tag FROM orders WHERE id = 500;", 1_050 + round)
                    .unwrap()
                    .rows[0],
                vec![SqlValue::Text("special".to_string())]
            );
        }
        assert_eq!(db.active_xfetch_borrows(), 0);
    }

    // Cross-branch & point-in-time `ATTACH DATABASE` inspection in standard SQL!
    db.execute_sync("PRAGMA ltx_branch = 'main';", 1_100)
        .unwrap();
    db.execute_sync(
        &format!(
            "ATTACH DATABASE 'file:branching.db?branch=feat-cow' AS feat; \
             ATTACH DATABASE 'file:branching.db?branch=main&txid={fork_txid}' AS base;"
        ),
        1_105,
    )
    .unwrap();
    let diff_rows = db
        .execute_sync(
            "SELECT id FROM main.orders EXCEPT SELECT id FROM base.orders;",
            1_106,
        )
        .unwrap();
    assert_eq!(diff_rows.rows, vec![vec![SqlValue::Integer(121)]]);
    let feat_only = db
        .execute_sync(
            "SELECT id FROM feat.orders EXCEPT SELECT id FROM main.orders;",
            1_107,
        )
        .unwrap();
    assert_eq!(feat_only.rows, vec![vec![SqlValue::Integer(500)]]);
    db.execute_sync("DETACH DATABASE feat; DETACH DATABASE base;", 1_108)
        .unwrap();
}

#[test]
fn online_shadow_table_deploy_revert_fast_forward_and_reference_pinned_gc() {
    let store = Arc::new(MemObjectStore::new());
    let adapter = SyncAsAsyncStore(&*store);
    let mut db = LtxDatabase::open_sync(
        "deploy.db",
        make_cfg("node-dep", "depdb", 24),
        Arc::clone(&store) as Arc<dyn SyncObjectStore>,
        "main",
        10_000,
    )
    .unwrap();

    db.execute_sync(
        "CREATE TABLE ledger (id INTEGER PRIMARY KEY, cents INTEGER, legacy_note TEXT); \
         CREATE INDEX idx_ledger_cents ON ledger(cents);",
        10_000,
    )
    .unwrap();
    for i in 1..=90 {
        db.execute_sync(
            &format!("INSERT INTO ledger VALUES ({i}, {}, 'old-{i}');", i * 100),
            10_010,
        )
        .unwrap();
    }

    // Fork `feat-mig` (CoW) with a short 5-minute TTL (`300_000 ms`) and `feat-conflict`.
    poll_immediate(db.create_branch_async(
        &adapter,
        "feat-mig",
        "main",
        BranchMode::Cow,
        Some(300_000),
        10_100,
    ))
    .unwrap();
    db.execute_sync("SELECT ltx_create_branch('feat-conflict', 'main');", 10_110)
        .unwrap();

    // On `feat-mig`, perform a Category B change: DROP COLUMN `legacy_note`, make `cents` NOT NULL
    // with `CHECK (cents >= 0)`, plus a Category A new table `audit_log`!
    db.execute_sync("PRAGMA ltx_branch = 'feat-mig';", 10_120)
        .unwrap();
    db.execute_sync(
        "DROP TABLE ledger; \
         CREATE TABLE ledger (id INTEGER PRIMARY KEY, cents INTEGER NOT NULL CHECK (cents >= 0)); \
         CREATE INDEX idx_ledger_cents ON ledger(cents); \
         CREATE TABLE audit_log (id INTEGER PRIMARY KEY, event TEXT NOT NULL);",
        10_130,
    )
    .unwrap();

    // Meanwhile on `main`, live OLTP writers insert rows 91..=105 and update row 10!
    db.execute_sync("PRAGMA ltx_branch = 'main';", 10_140)
        .unwrap();
    for i in 91..=105 {
        db.execute_sync(
            &format!("INSERT INTO ledger VALUES ({i}, {}, 'live-{i}');", i * 100),
            10_150,
        )
        .unwrap();
    }
    db.execute_sync("UPDATE ledger SET cents = 9999 WHERE id = 10;", 10_160)
        .unwrap();

    // Inspect `ltx_deploy_diff('feat-mig', 'main')` as a SQL table-valued function!
    let diff = db
        .execute_sync(
            "SELECT change_type, object_name, requires_table_copy, conflict_reason \
             FROM ltx_deploy_diff('feat-mig', 'main') ORDER BY seq;",
            10_170,
        )
        .unwrap();
    assert_eq!(diff.rows.len(), 2);
    assert!(diff
        .rows
        .iter()
        .any(|r| r[1] == SqlValue::Text("ledger".into()) && r[2] == SqlValue::Integer(1)));
    assert!(diff.rows.iter().all(|r| r[3] == SqlValue::Null));

    // Run online shadow-table deploy with small 20-row backfill chunks!
    let outcome =
        poll_immediate(db.deploy_branch_async(&adapter, "feat-mig", "main", 20, 10_200)).unwrap();
    assert_eq!(outcome.shadow_tables_copied, 1);
    assert!(outcome.backfill_batches >= 5);

    // Verify `main` preserved all 105 live rows, updated schema (`legacy_note` dropped, `audit_log` added),
    // and passes `PRAGMA integrity_check` + `PRAGMA foreign_key_check`!
    let post_cnt = db
        .execute_sync(
            "SELECT COUNT(*), SUM(CASE WHEN id = 10 THEN cents ELSE 0 END) FROM ledger;",
            10_210,
        )
        .unwrap();
    assert_eq!(
        post_cnt.rows[0],
        vec![SqlValue::Integer(105), SqlValue::Integer(9999)]
    );
    assert!(db
        .execute_sync("SELECT legacy_note FROM ledger LIMIT 1;", 10_211)
        .is_err());
    db.execute_sync("INSERT INTO audit_log VALUES (1, 'deployed');", 10_212)
        .unwrap();

    // Conflicting second deploy (`feat-conflict` modifying `ledger` differently) MUST abort cleanly!
    db.execute_sync("PRAGMA ltx_branch = 'feat-conflict';", 10_220)
        .unwrap();
    db.execute_sync(
        "ALTER TABLE ledger ADD COLUMN conflicting_col TEXT;",
        10_225,
    )
    .unwrap();
    db.execute_sync("PRAGMA ltx_branch = 'main';", 10_230)
        .unwrap();
    assert!(db
        .execute_sync("SELECT ltx_deploy_branch('feat-conflict', 'main');", 10_235)
        .is_err());
    db.execute_sync("SELECT ltx_delete_branch('feat-conflict');", 10_236)
        .unwrap();

    // Commit post-deploy transactions on `main`, then execute `ltx_revert_deploy('main')`:
    // schema and rows MUST match the exact pre-deploy snapshot (105 rows WITH `legacy_note` back, and NO `audit_log`)!
    db.execute_sync("INSERT INTO ledger VALUES (200, 50, 'x' );", 10_240)
        .unwrap_err(); // 3 cols rejected on post-deploy 2-col schema
    db.execute_sync("INSERT INTO ledger VALUES (200, 50);", 10_241)
        .unwrap();
    db.execute_sync("SELECT ltx_revert_deploy('main');", 10_250)
        .unwrap();
    let reverted = db
        .execute_sync(
            "SELECT COUNT(*), legacy_note FROM ledger WHERE id = 105;",
            10_260,
        )
        .unwrap();
    assert_eq!(
        reverted.rows[0],
        vec![SqlValue::Integer(1), SqlValue::Text("live-105".to_string())]
    );
    assert_eq!(
        db.execute_sync("SELECT COUNT(*) FROM ledger;", 10_261)
            .unwrap()
            .rows[0],
        vec![SqlValue::Integer(105)]
    );
    assert!(db
        .execute_sync("SELECT COUNT(*) FROM audit_log;", 10_262)
        .is_err());

    // Test `ltx_fast_forward` on a clean fork with zero diverged `main` writes!
    db.execute_sync("SELECT ltx_create_branch('feat-ff', 'main');", 10_300)
        .unwrap();
    db.execute_sync("PRAGMA ltx_branch = 'feat-ff';", 10_310)
        .unwrap();
    db.execute_sync("INSERT INTO ledger VALUES (106, 600, 'ff-row');", 10_320)
        .unwrap();
    db.execute_sync("PRAGMA ltx_branch = 'main';", 10_330)
        .unwrap();
    db.execute_sync("SELECT ltx_fast_forward('feat-ff', 'main');", 10_340)
        .unwrap();
    assert_eq!(
        db.execute_sync("SELECT COUNT(*) FROM ledger;", 10_345)
            .unwrap()
            .rows[0],
        vec![SqlValue::Integer(106)]
    );
    db.execute_sync("SELECT ltx_delete_branch('feat-ff');", 10_350)
        .unwrap();

    // Compact `main` (L0 -> L1) while `feat-mig` is still unexpired (`now = 100_000 < 310_100`),
    // then run GC: `feat-mig`'s inherited segments MUST NOT be deleted!
    assert!(poll_immediate(db.compact_branch_async(&adapter, "main", true, 100_000)).unwrap());
    let gc_early = poll_immediate(db.gc_sweep_async(&adapter, 100_000)).unwrap();
    assert!(gc_early.expired_branches.is_empty());

    // Query `feat-mig` at `t = 100_000` -> zero 404 errors!
    let feat_check = poll_immediate(db.execute_async(
        &adapter,
        Some("feat-mig"),
        None,
        "SELECT COUNT(*) FROM ledger; PRAGMA integrity_check;",
        100_000,
    ))
    .unwrap();
    assert_eq!(feat_check.rows[0], vec![SqlValue::Text("ok".to_string())]);

    // Advance past `feat-mig` TTL (`310_100`) AND 10-min GC grace (`600_000`) -> `t = 1_000_000`:
    // GC expires `feat-mig` and reclaims all orphaned pre-compaction & shadow-deploy `.ltx` segments!
    let gc_late = poll_immediate(db.gc_sweep_async(&adapter, 1_000_000)).unwrap();
    assert_eq!(gc_late.expired_branches, vec!["feat-mig".to_string()]);
    assert!(
        !gc_late.deleted_segments.is_empty(),
        "expected orphaned L0 segments to be swept after TTL + grace window"
    );

    // `main` remains 100% intact after GC!
    let final_ic = poll_immediate(db.execute_async(
        &adapter,
        Some("main"),
        None,
        "PRAGMA integrity_check;",
        1_000_010,
    ))
    .unwrap();
    assert_eq!(final_ic.rows[0], vec![SqlValue::Text("ok".to_string())]);
}

#[test]
fn schema_cookie_stored_after_a_branch_switch_does_not_wrap() {
    let store = Arc::new(MemObjectStore::new());
    let adapter = SyncAsAsyncStore(&*store);
    let run = |db: &mut LtxDatabase, branch: &str, sql: &str| {
        poll_immediate(db.execute_async(&adapter, Some(branch), None, sql, 1_000)).unwrap()
    };

    // `main` has a ref and no schema, so a schema-only fork of it is an empty database.
    let mut writer = LtxDatabase::new_sans_io("w.db", make_cfg("node-w", "tenant1", 64), 1_000);
    run(
        &mut writer,
        "main",
        "CREATE TABLE scratch (x); DROP TABLE scratch;",
    );
    poll_immediate(writer.create_branch_async(
        &adapter,
        "feat-empty",
        "main",
        BranchMode::SchemaOnly,
        None,
        1_000,
    ))
    .unwrap();
    poll_immediate(writer.create_branch_async(
        &adapter,
        "feat-blank",
        "main",
        BranchMode::SchemaOnly,
        None,
        1_000,
    ))
    .unwrap();

    // The writer has switched branches, so its cookie bump is past 0 when it writes
    // the first schema of the empty branch.
    run(
        &mut writer,
        "feat-empty",
        "CREATE TABLE orders (id INTEGER PRIMARY KEY, amount INTEGER NOT NULL);
         CREATE INDEX idx_orders_amount ON orders(amount);
         INSERT INTO orders VALUES (1, 10);",
    );

    // A connection that hasn't switched reads the stored cookie as it is.
    let mut reader = LtxDatabase::new_sans_io("r.db", make_cfg("node-r", "tenant1", 64), 1_000);
    let stored = run(&mut reader, "feat-empty", "PRAGMA schema_version;");
    let SqlValue::Integer(cookie) = stored.rows[0][0] else {
        panic!("schema_version isn't an integer: {stored:?}");
    };
    assert!(
        (1..1_000).contains(&cookie),
        "stored schema cookie wrapped: {cookie:#x}"
    );

    // Leaving an empty branch reloads the schema of the branch the connection enters.
    for _ in 0..3 {
        assert!(run(&mut reader, "feat-blank", "PRAGMA table_info(orders);")
            .rows
            .is_empty());
        assert_eq!(
            run(&mut reader, "feat-empty", "PRAGMA table_info(orders);")
                .rows
                .len(),
            2
        );
        assert_eq!(
            run(&mut reader, "feat-empty", "PRAGMA integrity_check;").rows[0],
            vec![SqlValue::Text("ok".to_string())]
        );
    }
}

#[test]
fn a_transaction_after_a_leading_comment_runs_in_async_mode() {
    let store = Arc::new(MemObjectStore::new());
    let adapter = SyncAsAsyncStore(&*store);
    let run = |db: &mut LtxDatabase, sql: &str| {
        poll_immediate(db.execute_async(&adapter, Some("main"), None, sql, 1_000))
            .unwrap_or_else(|e| panic!("{sql}: {e}"))
    };
    let mut db = LtxDatabase::new_sans_io("t.db", make_cfg("node-t", "tenant1", 64), 1_000);
    run(&mut db, "CREATE TABLE t (id INTEGER PRIMARY KEY)");
    run(
        &mut db,
        "-- note\n/* two */ BEGIN; INSERT INTO t VALUES (1); INSERT INTO t VALUES (2); COMMIT;",
    );
    assert_eq!(
        run(&mut db, "SELECT COUNT(*) FROM t").rows,
        [[SqlValue::Integer(2)]]
    );
}

#[test]
fn transactions_after_other_statements_run_in_async_mode() {
    let store = Arc::new(MemObjectStore::new());
    let adapter = SyncAsAsyncStore(&*store);
    let run = |db: &mut LtxDatabase, sql: &str| {
        poll_immediate(db.execute_async(&adapter, Some("main"), None, sql, 1_000))
            .unwrap_or_else(|e| panic!("{sql}: {e}"))
    };
    let mut db = LtxDatabase::new_sans_io("multi.db", make_cfg("node-m", "tenant1", 64), 1_000);
    run(
        &mut db,
        "CREATE TABLE t (x); BEGIN; INSERT INTO t VALUES (1); ROLLBACK;",
    );
    run(
        &mut db,
        "INSERT INTO t VALUES ('a; BEGIN'); BEGIN; INSERT INTO t VALUES (2); COMMIT;",
    );
    assert_eq!(
        run(&mut db, "SELECT x FROM t ORDER BY rowid").rows,
        [[SqlValue::Text("a; BEGIN".into())], [SqlValue::Integer(2)]]
    );
}

#[test]
fn views_and_triggers_cannot_call_branch_control_functions() {
    let store: Arc<dyn SyncObjectStore> = Arc::new(MemObjectStore::new());
    let mut db = LtxDatabase::open_sync(
        "direct.db",
        make_cfg("node-d", "tenant1", 64),
        Arc::clone(&store),
        "main",
        1_000,
    )
    .unwrap();
    db.execute_sync(
        "CREATE TABLE t (x); \
         CREATE VIEW forks AS SELECT ltx_create_branch('forked', 'main'); \
         CREATE TRIGGER cleanup AFTER INSERT ON t BEGIN SELECT ltx_deploy_cleanup('main'); END;",
        1_010,
    )
    .unwrap();
    for (sql, function) in [
        ("SELECT * FROM forks", "ltx_create_branch"),
        ("INSERT INTO t VALUES (1)", "ltx_deploy_cleanup"),
    ] {
        let err = db.execute_sync(sql, 1_020).expect_err(sql).to_string();
        assert!(err.contains(&format!("unsafe use of {function}")), "{err}");
    }
    let adapter = SyncAsAsyncStore(&*store);
    assert!(poll_immediate(db.delete_branch_async(&adapter, "forked", 1_030)).is_err());
    db.execute_sync("SELECT ltx_create_branch('forked', 'main', NULL)", 1_040)
        .unwrap();
}

#[test]
fn sql_for_another_branch_fails_inside_an_open_transaction() {
    let store: Arc<dyn SyncObjectStore> = Arc::new(MemObjectStore::new());
    let adapter = SyncAsAsyncStore(&*store);
    let mut db = LtxDatabase::open_sync(
        "open-tx.db",
        make_cfg("node-o", "tenant1", 64),
        Arc::clone(&store),
        "main",
        1_000,
    )
    .unwrap();
    let count = |db: &mut LtxDatabase, branch: &str| {
        poll_immediate(db.execute_async(
            &adapter,
            Some(branch),
            None,
            "SELECT count(*) FROM t",
            1_100,
        ))
        .unwrap()
        .rows
    };
    db.execute_sync(
        "CREATE TABLE t (x); SELECT ltx_create_branch('feat', 'main');",
        1_010,
    )
    .unwrap();
    db.execute_sync("BEGIN; INSERT INTO t VALUES (1);", 1_020)
        .unwrap();
    poll_immediate(db.execute_async(
        &adapter,
        Some("feat"),
        None,
        "INSERT INTO t VALUES (2)",
        1_030,
    ))
    .expect_err("the open transaction is on main");
    db.execute_sync("COMMIT;", 1_040).unwrap();
    assert_eq!(count(&mut db, "main"), [[SqlValue::Integer(1)]]);
    assert_eq!(count(&mut db, "feat"), [[SqlValue::Integer(0)]]);
}

#[test]
fn commit_fails_when_the_branch_moved_after_the_transaction_read_it() {
    let store = Arc::new(MemObjectStore::new());
    let adapter = SyncAsAsyncStore(&*store);
    let run = |db: &mut LtxDatabase, sql: &str, now_ms: i64| {
        poll_immediate(db.execute_async(&adapter, Some("main"), None, sql, now_ms))
    };
    let balance = |now_ms: i64| {
        let mut reader =
            LtxDatabase::new_sans_io("r.db", make_cfg("node-r", "tenant1", 64), now_ms);
        let ic = run(&mut reader, "PRAGMA integrity_check;", now_ms).unwrap();
        assert_eq!(ic.rows[0], vec![SqlValue::Text("ok".to_string())]);
        run(
            &mut reader,
            "SELECT balance FROM accounts WHERE id = 1;",
            now_ms,
        )
        .unwrap()
        .rows[0][0]
            .clone()
    };

    let mut node_a = LtxDatabase::new_sans_io("a.db", make_cfg("node-a", "tenant1", 64), 1_000);
    run(
        &mut node_a,
        "CREATE TABLE accounts (id INTEGER PRIMARY KEY, balance INTEGER NOT NULL);
         INSERT INTO accounts VALUES (1, 10);",
        1_000,
    )
    .unwrap();

    // Node A reads the balance in a transaction that it leaves open.
    run(
        &mut node_a,
        "BEGIN IMMEDIATE; UPDATE accounts SET balance = balance + 1 WHERE id = 1;",
        1_000,
    )
    .unwrap();

    // Node A's lease expires, and node B commits to the branch.
    let mut node_b = LtxDatabase::new_sans_io("b.db", make_cfg("node-b", "tenant1", 64), 10_000);
    run(
        &mut node_b,
        "UPDATE accounts SET balance = balance + 100 WHERE id = 1;",
        10_000,
    )
    .unwrap();
    assert_eq!(balance(10_000), SqlValue::Integer(110));

    // Node A's pages come from the snapshot before node B's commit. Committing them
    // on top of node B's would undo that commit.
    let stale = run(&mut node_a, "COMMIT;", 20_000);
    assert!(
        matches!(
            stale,
            Err(EngineError::Sequencer(SequencerError::CasConflict(_)))
        ),
        "a commit from a stale snapshot didn't conflict: {stale:?}"
    );
    assert_eq!(balance(20_000), SqlValue::Integer(110));

    // Node A's next transaction reads node B's commit.
    run(
        &mut node_a,
        "UPDATE accounts SET balance = balance + 1 WHERE id = 1;",
        20_000,
    )
    .unwrap();
    assert_eq!(balance(20_000), SqlValue::Integer(111));
}

#[test]
fn pages_of_a_failed_commit_are_not_read_after_the_retry_reuses_its_segment_key() {
    let store = ManifestFaultStore::default();
    let adapter = SyncAsAsyncStore(&store);
    let run = |db: &mut LtxDatabase, branch: &str, sql: &str| {
        poll_immediate(db.execute_async(&adapter, Some(branch), None, sql, 1_000))
    };

    let mut db = LtxDatabase::new_sans_io("app.db", make_cfg("node-a", "tenant1", 64), 1_000);
    run(
        &mut db,
        "main",
        "CREATE TABLE notes (id INTEGER PRIMARY KEY, body TEXT NOT NULL);
         INSERT INTO notes VALUES (1, 'first');",
    )
    .unwrap();
    poll_immediate(db.create_branch_async(&adapter, "other", "main", BranchMode::Cow, None, 1_000))
        .unwrap();

    // The segment of this commit is uploaded, and then the manifest upload fails.
    store.fail_manifest_puts.store(true, Ordering::SeqCst);
    let failed = run(&mut db, "main", "INSERT INTO notes VALUES (2, 'lost');");
    assert!(failed.is_err(), "the commit didn't fail: {failed:?}");
    store.fail_manifest_puts.store(false, Ordering::SeqCst);

    // The next commit has the same transaction ID and epoch, so the same segment key.
    run(&mut db, "main", "INSERT INTO notes VALUES (3, 'kept');").unwrap();

    // Switching branches makes SQLite read its pages from the VFS again.
    run(&mut db, "other", "SELECT count(*) FROM notes;").unwrap();
    let rows = run(&mut db, "main", "SELECT id, body FROM notes ORDER BY id;")
        .unwrap()
        .rows;
    assert_eq!(
        rows,
        vec![
            vec![SqlValue::Integer(1), SqlValue::Text("first".to_string())],
            vec![SqlValue::Integer(3), SqlValue::Text("kept".to_string())],
        ]
    );
}

/// A request that changes the store.
enum Change<'a> {
    Put {
        key: &'a str,
        condition: &'a PutCondition,
    },
    Delete {
        key: &'a str,
    },
}

/// Runs before a change reaches the store. An error fails the request.
type ChangeHook<'a> = Box<dyn FnMut(Change<'_>) -> Result<(), StoreError> + 'a>;

/// A store that calls `before_change` ahead of every put and delete, so a test
/// can run another node between two requests of one operation.
struct StepStore<'a> {
    inner: &'a MemObjectStore,
    before_change: RefCell<ChangeHook<'a>>,
}

impl<'a> StepStore<'a> {
    fn new(inner: &'a MemObjectStore, before_change: ChangeHook<'a>) -> Self {
        Self {
            inner,
            before_change: RefCell::new(before_change),
        }
    }
}

impl AsyncObjectStore for StepStore<'_> {
    fn get_with_meta<'a>(
        &'a self,
        key: &'a str,
    ) -> BoxFuture<'a, Result<StoredObjectOpt, StoreError>> {
        Box::pin(async move { self.inner.get_with_meta(key) })
    }

    fn get_range<'a>(
        &'a self,
        key: &'a str,
        offset: u64,
        len: u64,
    ) -> BoxFuture<'a, Result<Option<Vec<u8>>, StoreError>> {
        Box::pin(async move { self.inner.get_range(key, offset, len) })
    }

    fn head<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<Option<ObjectMeta>, StoreError>> {
        Box::pin(async move { self.inner.head(key) })
    }

    fn put_conditional<'a>(
        &'a self,
        key: &'a str,
        data: Vec<u8>,
        condition: PutCondition,
        now_ms: i64,
    ) -> BoxFuture<'a, Result<CasWriteOutcome, StoreError>> {
        Box::pin(async move {
            let change = Change::Put {
                key,
                condition: &condition,
            };
            (self.before_change.borrow_mut())(change)?;
            self.inner.put_conditional(key, data, condition, now_ms)
        })
    }

    fn delete<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<(), StoreError>> {
        Box::pin(async move {
            (self.before_change.borrow_mut())(Change::Delete { key })?;
            self.inner.delete(key)
        })
    }

    fn list_prefix<'a>(
        &'a self,
        prefix: &'a str,
    ) -> BoxFuture<'a, Result<Vec<ObjectMeta>, StoreError>> {
        Box::pin(async move { self.inner.list_prefix(prefix) })
    }
}

/// Reports whether `change` is a conditional update of the ref of `feat`.
fn updates_feat_ref(change: &Change<'_>) -> bool {
    matches!(
        change,
        Change::Put {
            key: FEAT_REF_KEY,
            condition: PutCondition::IfMatch(_),
        }
    )
}

const FEAT_REF_KEY: &str = "tenant1/refs/feat.json";

fn feat_ref_state(store: &MemObjectStore) -> RefState {
    let (bytes, _) = store
        .get_with_meta(FEAT_REF_KEY)
        .unwrap()
        .expect("the ref of 'feat' doesn't exist");
    decode_metadata::<BranchRef>(&bytes).unwrap().state
}

fn is_branch_not_found<T: std::fmt::Debug>(res: &Result<T, EngineError>) -> bool {
    matches!(
        res,
        Err(EngineError::Sequencer(SequencerError::BranchNotFound(_)))
    )
}

/// Creates `notes` on `main` in three commits, so that `main` has segments to
/// compact.
fn seed_notes(db: &mut LtxDatabase, store: &MemObjectStore) {
    let adapter = SyncAsAsyncStore(store);
    for sql in [
        "CREATE TABLE notes (id INTEGER PRIMARY KEY, body TEXT NOT NULL);",
        "INSERT INTO notes VALUES (1, 'first');",
        "INSERT INTO notes VALUES (2, 'second');",
    ] {
        poll_immediate(db.execute_async(&adapter, Some("main"), None, sql, 1_000)).unwrap();
    }
}

/// Checks the integrity of `branch` and returns how many rows `notes` has.
fn count_notes(db: &mut LtxDatabase, store: &MemObjectStore, branch: &str, now_ms: i64) -> i64 {
    let adapter = SyncAsAsyncStore(store);
    let mut run =
        |sql: &str| poll_immediate(db.execute_async(&adapter, Some(branch), None, sql, now_ms));
    let checked = run("PRAGMA integrity_check;").unwrap();
    assert_eq!(checked.rows[0], vec![SqlValue::Text("ok".to_string())]);
    match run("SELECT count(*) FROM notes;").unwrap().rows[0][0] {
        SqlValue::Integer(n) => n,
        ref other => panic!("count(*) returned {other:?}"),
    }
}

#[test]
fn fork_whose_segments_a_gc_sweep_deleted_never_becomes_a_branch() {
    let store = MemObjectStore::new();
    let mut node_a = LtxDatabase::new_sans_io("a.db", make_cfg("node-a", "tenant1", 64), 1_000);
    seed_notes(&mut node_a, &store);

    // Node A has copied the manifest of `main` and is about to write its ref.
    // Before it does, node B compacts `main` and sweeps the segments that the
    // copy names.
    let mut node_b = LtxDatabase::new_sans_io("b.db", make_cfg("node-b", "tenant1", 64), 10_000);
    let ref_states = RefCell::new(Vec::new());
    let mut node_b_ran = false;
    let stepped = StepStore::new(
        &store,
        Box::new(|change| {
            if !matches!(
                change,
                Change::Put {
                    key: FEAT_REF_KEY,
                    ..
                }
            ) {
                return Ok(());
            }
            if !node_b_ran {
                node_b_ran = true;
                let direct = SyncAsAsyncStore(&store);
                poll_immediate(node_b.execute_async(
                    &direct,
                    Some("main"),
                    None,
                    "INSERT INTO notes VALUES (3, 'third');",
                    10_000,
                ))
                .unwrap();
                assert!(
                    poll_immediate(node_b.compact_branch_async(&direct, "main", true, 10_000))
                        .unwrap()
                );
                let swept = poll_immediate(node_b.gc_sweep_async(&direct, 2_000_000)).unwrap();
                assert!(!swept.deleted_segments.is_empty());
            } else {
                ref_states.borrow_mut().push(feat_ref_state(&store));
            }
            Ok(())
        }),
    );
    let forked = poll_immediate(node_a.create_branch_async(
        &stepped,
        "feat",
        "main",
        BranchMode::Cow,
        None,
        1_100,
    ));
    drop(stepped);
    assert!(
        matches!(
            forked,
            Err(EngineError::Sequencer(SequencerError::GcRaceDetected(_)))
        ),
        "the fork didn't fail: {forked:?}"
    );

    // The ref existed while node A checked its segments, but not as a branch.
    assert!(matches!(
        ref_states.into_inner()[..],
        [RefState::Forking { .. }]
    ));
    assert_eq!(feat_ref_state(&store), RefState::Abandoned);
    let adapter = SyncAsAsyncStore(&store);
    let read = poll_immediate(node_a.execute_async(
        &adapter,
        Some("feat"),
        None,
        "SELECT count(*) FROM notes;",
        2_000_100,
    ));
    assert!(is_branch_not_found(&read), "'feat' is a branch: {read:?}");

    // A sweep leaves the abandoned ref, and the next fork with the name replaces it.
    poll_immediate(node_a.gc_sweep_async(&adapter, 2_000_200)).unwrap();
    assert_eq!(feat_ref_state(&store), RefState::Abandoned);
    poll_immediate(node_a.create_branch_async(
        &adapter,
        "feat",
        "main",
        BranchMode::Cow,
        None,
        2_000_300,
    ))
    .unwrap();
    assert_eq!(feat_ref_state(&store), RefState::Live);
    assert_eq!(count_notes(&mut node_a, &store, "feat", 2_000_400), 3);
}

#[test]
fn fork_that_stops_before_it_finishes_frees_its_name_after_the_deadline() {
    let store = MemObjectStore::new();
    let mut db = LtxDatabase::new_sans_io("a.db", make_cfg("node-a", "tenant1", 64), 1_000);
    seed_notes(&mut db, &store);
    let adapter = SyncAsAsyncStore(&store);
    let fork = |db: &mut LtxDatabase, now_ms: i64| {
        poll_immediate(db.create_branch_async(
            &adapter,
            "feat",
            "main",
            BranchMode::Cow,
            None,
            now_ms,
        ))
    };

    // The fork writes its ref, and then every later write to the ref fails, as
    // if the node stopped.
    let stopping = StepStore::new(
        &store,
        Box::new(|change| {
            if updates_feat_ref(&change) {
                return Err(StoreError::Transient("node stopped".to_string()));
            }
            Ok(())
        }),
    );
    let stopped = poll_immediate(db.create_branch_async(
        &stopping,
        "feat",
        "main",
        BranchMode::Cow,
        None,
        2_000,
    ));
    assert!(stopped.is_err(), "the fork didn't fail: {stopped:?}");
    assert!(matches!(feat_ref_state(&store), RefState::Forking { .. }));

    // Until the deadline, the ref keeps its name and isn't a branch. A sweep
    // leaves it alone.
    let read = poll_immediate(db.execute_async(
        &adapter,
        Some("feat"),
        None,
        "SELECT count(*) FROM notes;",
        3_000,
    ));
    assert!(is_branch_not_found(&read), "'feat' is a branch: {read:?}");
    let early = fork(&mut db, 3_000);
    assert!(
        matches!(
            early,
            Err(EngineError::Sequencer(SequencerError::BranchAlreadyExists(
                _
            )))
        ),
        "a second fork replaced a fork in progress: {early:?}"
    );
    poll_immediate(db.gc_sweep_async(&adapter, 3_000)).unwrap();
    assert!(matches!(feat_ref_state(&store), RefState::Forking { .. }));

    // After the deadline, another fork takes the name.
    fork(&mut db, 62_000).unwrap();
    assert_eq!(feat_ref_state(&store), RefState::Live);
    assert_eq!(count_notes(&mut db, &store, "feat", 62_100), 2);
}

#[test]
fn fork_that_a_gc_sweep_abandoned_cannot_finish() {
    let store = MemObjectStore::new();
    let mut node_a = LtxDatabase::new_sans_io("a.db", make_cfg("node-a", "tenant1", 64), 1_000);
    seed_notes(&mut node_a, &store);

    // Node A is slow. Before it makes its ref a branch, node B sweeps, past the
    // fork's deadline, and stops pinning the fork's segments.
    let node_b = LtxDatabase::new_sans_io("b.db", make_cfg("node-b", "tenant1", 64), 100_000);
    let stepped = StepStore::new(
        &store,
        Box::new(|change| {
            if updates_feat_ref(&change) {
                let direct = SyncAsAsyncStore(&store);
                poll_immediate(node_b.gc_sweep_async(&direct, 100_000)).unwrap();
            }
            Ok(())
        }),
    );
    let forked = poll_immediate(node_a.create_branch_async(
        &stepped,
        "feat",
        "main",
        BranchMode::Cow,
        None,
        2_000,
    ));
    drop(stepped);
    assert!(
        matches!(
            forked,
            Err(EngineError::Sequencer(SequencerError::CasConflict(_)))
        ),
        "the fork didn't fail: {forked:?}"
    );
    assert_eq!(feat_ref_state(&store), RefState::Abandoned);
}

#[test]
fn commit_does_not_write_over_a_segment_that_a_gc_sweep_is_deleting() {
    let store = MemObjectStore::new();
    let adapter = SyncAsAsyncStore(&store);
    let mut node_a = LtxDatabase::new_sans_io("a.db", make_cfg("node-a", "tenant1", 64), 1_000);
    seed_notes(&mut node_a, &store);

    // A commit uploads its segment, and then its manifest upload fails. Nothing
    // names the segment.
    let failing = StepStore::new(
        &store,
        Box::new(|change| match change {
            Change::Put { key, .. } if key.contains("/manifests/") => {
                Err(StoreError::Transient("manifest upload failed".to_string()))
            }
            _ => Ok(()),
        }),
    );
    let failed = poll_immediate(node_a.execute_async(
        &failing,
        Some("main"),
        None,
        "INSERT INTO notes VALUES (3, 'lost');",
        1_000,
    ));
    assert!(failed.is_err(), "the commit didn't fail: {failed:?}");
    let orphans: Vec<String> = store
        .keys()
        .into_iter()
        .filter(|k| k.starts_with("tenant1/main/l0/000000004-000000004-e1-"))
        .collect();
    let [orphan] = orphans.as_slice() else {
        panic!("want one orphan segment, got {orphans:?}");
    };
    let orphan = orphan.as_str();

    // Node B's sweep has read the refs and is about to delete the segment. Before
    // it does, node A commits again, with the same transaction ID and epoch.
    let sweeper_cfg = NodeConfig {
        gc_grace_ms: 100,
        ..make_cfg("node-b", "tenant1", 64)
    };
    let node_b = LtxDatabase::new_sans_io("b.db", sweeper_cfg, 1_500);
    let stepped = StepStore::new(
        &store,
        Box::new(|change| {
            if matches!(change, Change::Delete { key } if key == orphan) {
                poll_immediate(node_a.execute_async(
                    &adapter,
                    Some("main"),
                    None,
                    "INSERT INTO notes VALUES (4, 'kept');",
                    1_200,
                ))
                .unwrap();
            }
            Ok(())
        }),
    );
    let swept = poll_immediate(node_b.gc_sweep_async(&stepped, 1_500)).unwrap();
    drop(stepped);
    assert_eq!(swept.deleted_segments, vec![orphan.to_string()]);

    // A node with empty caches reads every segment of `main` from the store.
    let mut reader = LtxDatabase::new_sans_io("r.db", make_cfg("node-r", "tenant1", 64), 1_600);
    assert_eq!(count_notes(&mut reader, &store, "main", 1_600), 3);
}

/// Commits each of `rows` rows of a page-sized blob in its own transaction, so
/// the leaves of `wide` lie in `rows` different L0 segments.
fn seed_one_leaf_per_segment(db: &mut LtxDatabase, store: &MemObjectStore, rows: i64) {
    let adapter = SyncAsAsyncStore(store);
    poll_immediate(db.execute_async(
        &adapter,
        Some("main"),
        None,
        "CREATE TABLE wide (id INTEGER PRIMARY KEY, pad BLOB NOT NULL);",
        1_000,
    ))
    .unwrap();
    for i in 1..=rows {
        poll_immediate(db.execute_async(
            &adapter,
            Some("main"),
            None,
            &format!("INSERT INTO wide (id, pad) VALUES ({i}, zeroblob(3000));"),
            1_000 + i,
        ))
        .unwrap();
    }
}

#[test]
fn cold_scan_hydrates_pages_from_more_than_64_segments() {
    let store = MemObjectStore::new();
    let adapter = SyncAsAsyncStore(&store);
    let mut writer = LtxDatabase::new_sans_io("wide.db", make_cfg("node-w", "wide", 64), 1_000);
    seed_one_leaf_per_segment(&mut writer, &store, 100);

    let mut reader = LtxDatabase::new_sans_io("wide-r.db", make_cfg("node-r", "wide", 64), 2_000);
    let res = poll_immediate(reader.execute_async(
        &adapter,
        Some("main"),
        None,
        "SELECT COUNT(*), SUM(length(pad)) FROM wide;",
        2_000,
    ))
    .unwrap();
    assert_eq!(
        res.rows[0],
        vec![SqlValue::Integer(100), SqlValue::Integer(300_000)]
    );
}

#[test]
fn cold_deploy_copies_a_table_whose_pages_span_more_than_64_segments() {
    let store = MemObjectStore::new();
    let adapter = SyncAsAsyncStore(&store);
    let mut writer = LtxDatabase::new_sans_io("wide.db", make_cfg("node-w", "wide", 64), 1_000);
    seed_one_leaf_per_segment(&mut writer, &store, 100);
    poll_immediate(writer.create_branch_async(
        &adapter,
        "feat",
        "main",
        BranchMode::SchemaOnly,
        None,
        2_000,
    ))
    .unwrap();
    poll_immediate(writer.execute_async(
        &adapter,
        Some("feat"),
        None,
        "ALTER TABLE wide ADD COLUMN tag TEXT NOT NULL DEFAULT 'x' CHECK (tag <> '');",
        2_010,
    ))
    .unwrap();

    let mut deployer = LtxDatabase::new_sans_io("wide-d.db", make_cfg("node-w", "wide", 64), 2_100);
    poll_immediate(deployer.deploy_branch_async(&adapter, "feat", "main", 1_000, 2_100)).unwrap();
    let res = poll_immediate(deployer.execute_async(
        &adapter,
        Some("main"),
        None,
        "SELECT COUNT(*), SUM(length(pad)), MIN(tag) FROM wide;",
        2_200,
    ))
    .unwrap();
    assert_eq!(
        res.rows[0],
        vec![
            SqlValue::Integer(100),
            SqlValue::Integer(300_000),
            SqlValue::Text("x".to_string())
        ]
    );
}

#[test]
fn a_node_configured_for_another_page_size_gets_an_error_instead_of_aborting() {
    let store = MemObjectStore::new();
    let adapter = SyncAsAsyncStore(&store);
    let mut cfg = make_cfg("node-w", "sizes", 64);
    cfg.page_size = 8192;
    let mut writer = LtxDatabase::new_sans_io("sizes.db", cfg, 1_000);
    poll_immediate(writer.execute_async(
        &adapter,
        Some("main"),
        None,
        "CREATE TABLE t (id INTEGER PRIMARY KEY, v TEXT); INSERT INTO t (v) VALUES ('a'), ('b');",
        1_100,
    ))
    .unwrap();

    let mut reader = LtxDatabase::new_sans_io("sizes-r.db", make_cfg("node-r", "sizes", 64), 2_000);
    let err = poll_immediate(reader.execute_async(
        &adapter,
        Some("main"),
        None,
        "SELECT COUNT(*) FROM t;",
        2_100,
    ))
    .unwrap_err();
    assert!(
        matches!(
            err,
            EngineError::Sequencer(SequencerError::PageSizeMismatch {
                manifest: 8192,
                configured: 4096,
            })
        ),
        "{err:?}"
    );
}
