//! Idempotency keys: a request that writes records its key and result in the
//! same commit, and a retry with the key returns that result without running
//! the request again.

use ltx_vfs::engine::BranchMode;
use ltx_vfs::engine::EngineError;
use ltx_vfs::engine::LtxDatabase;
use ltx_vfs::engine::QueryResult;
use ltx_vfs::engine::SqlValue;
use ltx_vfs::engine::IDEMPOTENCY_KEY_TTL_MS;
use ltx_vfs::sequencer::NodeConfig;
use ltx_vfs::sequencer::SequencerError;
use ltx_vfs::store::poll_immediate;
use ltx_vfs::store::CasWriteOutcome;
use ltx_vfs::store::MemObjectStore;
use ltx_vfs::store::ObjectMeta;
use ltx_vfs::store::PutCondition;
use ltx_vfs::store::StoreError;
use ltx_vfs::store::StoredObjectOpt;
use ltx_vfs::store::SyncAsAsyncStore;
use ltx_vfs::store::SyncObjectStore;
use std::sync::Arc;
use std::sync::Mutex;

fn cfg(node_id: &str) -> NodeConfig {
    NodeConfig {
        node_id: node_id.to_string(),
        db_id: "idem".to_string(),
        tier1_frames: 64,
        tier2_bytes: 256 * 1024,
        lease_ttl_ms: 3_000,
        ..NodeConfig::default()
    }
}

fn run<S: SyncObjectStore>(
    db: &mut LtxDatabase,
    store: &S,
    branch: &str,
    sql: &str,
    key: Option<&str>,
    now_ms: i64,
) -> Result<QueryResult, EngineError> {
    let adapter = SyncAsAsyncStore(store);
    poll_immediate(db.execute_standalone_keyed_async(
        &adapter,
        Some(branch),
        None,
        sql,
        key,
        now_ms,
    ))
}

fn count<S: SyncObjectStore>(db: &mut LtxDatabase, store: &S, branch: &str, now_ms: i64) -> i64 {
    let checked = run(db, store, branch, "PRAGMA integrity_check;", None, now_ms).unwrap();
    assert_eq!(checked.rows[0], vec![SqlValue::Text("ok".to_string())]);
    match run(db, store, branch, "SELECT count(*) FROM t;", None, now_ms)
        .unwrap()
        .rows[0][0]
    {
        SqlValue::Integer(n) => n,
        ref other => panic!("count(*) returned {other:?}"),
    }
}

fn seeded(store: &MemObjectStore, node_id: &str) -> LtxDatabase {
    let mut db = LtxDatabase::new_sans_io(format!("{node_id}.db"), cfg(node_id), 1_000);
    run(
        &mut db,
        store,
        "main",
        "CREATE TABLE t (id INTEGER PRIMARY KEY, v TEXT NOT NULL);",
        None,
        1_000,
    )
    .unwrap();
    db
}

#[test]
fn retried_write_applies_once_and_returns_the_recorded_result() {
    let store = MemObjectStore::new();
    let mut db = seeded(&store, "a");
    let sql = "INSERT INTO t (v) VALUES ('x') RETURNING id, v;";

    let first = run(&mut db, &store, "main", sql, Some("k-1"), 1_100).unwrap();
    assert_eq!(first.changes, 1);
    assert_eq!(
        first.rows,
        vec![vec![SqlValue::Integer(1), SqlValue::Text("x".to_string())]]
    );

    // The response was lost, so the client sends the request again.
    let retried = run(&mut db, &store, "main", sql, Some("k-1"), 1_200).unwrap();
    assert_eq!(retried, first);
    assert_eq!(count(&mut db, &store, "main", 1_300), 1);

    // A fresh node, such as one that took over after a restart, sees the record too.
    let mut fresh = LtxDatabase::new_sans_io("b.db", cfg("b"), 1_400);
    let from_fresh = run(&mut fresh, &store, "main", sql, Some("k-1"), 1_400).unwrap();
    assert_eq!(from_fresh, first);
    assert_eq!(count(&mut fresh, &store, "main", 1_500), 1);

    // Another key is another request.
    let second = run(&mut db, &store, "main", sql, Some("k-2"), 1_600).unwrap();
    assert!(second.tip_txid > first.tip_txid);
    assert_eq!(count(&mut db, &store, "main", 1_700), 2);
}

#[test]
fn recorded_txid_is_the_commit_of_a_request_with_several_transactions() {
    let store = MemObjectStore::new();
    let mut db = seeded(&store, "a");
    let sql = "BEGIN; INSERT INTO t (v) VALUES ('a'); COMMIT; \
               BEGIN; INSERT INTO t (v) VALUES ('b'); COMMIT;";
    let before = run(&mut db, &store, "main", "SELECT 1;", None, 1_050)
        .unwrap()
        .tip_txid;

    let first = run(&mut db, &store, "main", sql, Some("multi"), 1_100).unwrap();
    // Two transactions and the record commit together.
    assert_eq!(first.tip_txid, before + 3);
    let retried = run(&mut db, &store, "main", sql, Some("multi"), 1_200).unwrap();
    assert_eq!(retried.tip_txid, first.tip_txid);
    assert_eq!(count(&mut db, &store, "main", 1_300), 2);
}

#[test]
fn sync_backed_writes_are_idempotent_too() {
    let store = Arc::new(MemObjectStore::new());
    let mut db = LtxDatabase::open_sync(
        "sync.db",
        cfg("server"),
        Arc::clone(&store) as Arc<dyn SyncObjectStore>,
        "main",
        1_000,
    )
    .unwrap();
    db.execute_sync(
        "CREATE TABLE t (id INTEGER PRIMARY KEY, v TEXT NOT NULL);",
        1_000,
    )
    .unwrap();
    let sql = "INSERT INTO t (v) VALUES ('x'); INSERT INTO t (v) VALUES ('y');";

    let first = run(&mut db, &*store, "main", sql, Some("sync-1"), 1_100).unwrap();
    let retried = run(&mut db, &*store, "main", sql, Some("sync-1"), 1_200).unwrap();
    assert_eq!(retried, first);
    assert_eq!(count(&mut db, &*store, "main", 1_300), 2);

    // A request that fails after one statement committed leaves nothing behind,
    // including in the connection's cache.
    let failed = run(
        &mut db,
        &*store,
        "main",
        "INSERT INTO t (v) VALUES ('z'); INSERT INTO t (v) VALUES (NULL);",
        Some("sync-2"),
        1_400,
    );
    assert!(failed.is_err(), "{failed:?}");
    assert_eq!(count(&mut db, &*store, "main", 1_500), 2);
}

#[test]
fn expired_key_runs_the_request_again() {
    let store = MemObjectStore::new();
    let mut db = seeded(&store, "a");
    let sql = "INSERT INTO t (v) VALUES ('x');";
    let first = run(&mut db, &store, "main", sql, Some("old"), 1_100).unwrap();

    let just_before = 1_100 + IDEMPOTENCY_KEY_TTL_MS - 1;
    let replayed = run(&mut db, &store, "main", sql, Some("old"), just_before).unwrap();
    assert_eq!(replayed.tip_txid, first.tip_txid);
    assert_eq!(count(&mut db, &store, "main", just_before), 1);

    let expired = 1_100 + IDEMPOTENCY_KEY_TTL_MS;
    let again = run(&mut db, &store, "main", sql, Some("old"), expired).unwrap();
    assert!(again.tip_txid > first.tip_txid);
    assert_eq!(count(&mut db, &store, "main", expired), 2);

    // Later writes prune expired records.
    let later = expired + IDEMPOTENCY_KEY_TTL_MS + 1;
    run(&mut db, &store, "main", sql, Some("new"), later).unwrap();
    let keys = run(
        &mut db,
        &store,
        "main",
        "SELECT key FROM _ltx_idempotency ORDER BY key;",
        None,
        later,
    )
    .unwrap();
    assert_eq!(keys.rows, vec![vec![SqlValue::Text("new".to_string())]]);
}

#[test]
fn requests_that_write_nothing_or_fail_record_nothing() {
    let store = MemObjectStore::new();
    let mut db = LtxDatabase::new_sans_io("a.db", cfg("a"), 1_000);
    run(&mut db, &store, "main", "SELECT 1;", Some("read"), 1_000).unwrap();
    let tables = "SELECT name FROM sqlite_schema WHERE name LIKE '\\_ltx\\_%' ESCAPE '\\';";
    assert!(run(&mut db, &store, "main", tables, None, 1_000)
        .unwrap()
        .rows
        .is_empty());

    run(
        &mut db,
        &store,
        "main",
        "CREATE TABLE t (id INTEGER PRIMARY KEY, v TEXT NOT NULL);",
        None,
        1_000,
    )
    .unwrap();
    let bad = "INSERT INTO t (v) VALUES ('ok'); INSERT INTO t (v) VALUES (NULL);";
    assert!(run(&mut db, &store, "main", bad, Some("bad"), 1_100).is_err());
    assert_eq!(count(&mut db, &store, "main", 1_200), 0);

    // The key wasn't recorded, so the fixed request runs.
    let fixed = "INSERT INTO t (v) VALUES ('ok');";
    run(&mut db, &store, "main", fixed, Some("bad"), 1_300).unwrap();
    assert_eq!(count(&mut db, &store, "main", 1_400), 1);

    let open = run(
        &mut db,
        &store,
        "main",
        "BEGIN; INSERT INTO t (v) VALUES ('open');",
        Some("open"),
        1_500,
    );
    assert!(
        matches!(open, Err(EngineError::InvalidArgument(_))),
        "{open:?}"
    );
    assert_eq!(count(&mut db, &store, "main", 1_600), 1);

    let invalid = run(&mut db, &store, "main", fixed, Some("no spaces"), 1_700);
    assert!(
        matches!(invalid, Err(EngineError::InvalidArgument(_))),
        "{invalid:?}"
    );
}

/// A store that runs a hook before the first manifest upload.
struct HookStore<'a> {
    inner: &'a MemObjectStore,
    before_manifest: Mutex<Option<Box<dyn FnOnce() + Send + 'a>>>,
}

impl SyncObjectStore for HookStore<'_> {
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
        if key.contains("/manifests/") {
            let hook = self.before_manifest.lock().unwrap().take();
            if let Some(hook) = hook {
                hook();
            }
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
fn concurrent_duplicates_apply_once() {
    let store = MemObjectStore::new();
    let mut original = seeded(&store, "leader");
    let sql = "INSERT INTO t (v) VALUES ('once');";

    // Two connections of the leader run the same request. The duplicate looks the key up
    // before the original commits, and tries to commit after it.
    let mut duplicate = LtxDatabase::new_sans_io("dup.db", cfg("leader"), 1_100);
    let original_result = Mutex::new(None);
    let hooked = HookStore {
        inner: &store,
        before_manifest: Mutex::new(Some(Box::new(|| {
            let r = run(&mut original, &store, "main", sql, Some("race"), 1_100).unwrap();
            *original_result.lock().unwrap() = Some(r);
        }))),
    };
    let raced = run(&mut duplicate, &hooked, "main", sql, Some("race"), 1_100);
    assert!(
        matches!(
            raced,
            Err(EngineError::Sequencer(SequencerError::CasConflict(_)))
        ),
        "the duplicate's commit didn't conflict: {raced:?}"
    );
    drop(hooked);
    let original_result = original_result.into_inner().unwrap().expect("hook ran");

    // The duplicate's retry returns the original's result.
    let retried = run(&mut duplicate, &store, "main", sql, Some("race"), 1_200).unwrap();
    assert_eq!(retried, original_result);
    assert_eq!(count(&mut duplicate, &store, "main", 1_300), 1);
}

#[test]
fn keys_belong_to_one_branch_and_stay_out_of_branches_and_deploys() {
    let store = MemObjectStore::new();
    let adapter = SyncAsAsyncStore(&store);
    let mut db = seeded(&store, "a");
    let sql = "INSERT INTO t (v) VALUES ('x');";
    let on_main = run(&mut db, &store, "main", sql, Some("k"), 1_100).unwrap();

    // A copy-on-write branch shares main's pages, records included, but a key on
    // the branch is the branch's own request.
    poll_immediate(db.create_branch_async(&adapter, "cow", "main", BranchMode::Cow, None, 1_200))
        .unwrap();
    let on_cow = run(&mut db, &store, "cow", sql, Some("k"), 1_300).unwrap();
    assert_eq!(on_cow.active_branch, "cow");
    assert_eq!(count(&mut db, &store, "cow", 1_400), 2);
    let replayed = run(&mut db, &store, "main", sql, Some("k"), 1_500).unwrap();
    assert_eq!(replayed, on_main);
    assert_eq!(count(&mut db, &store, "main", 1_500), 1);

    // A schema-only branch doesn't get the reserved table.
    poll_immediate(db.create_branch_async(
        &adapter,
        "schema",
        "main",
        BranchMode::SchemaOnly,
        None,
        1_600,
    ))
    .unwrap();
    let reserved = "SELECT name FROM sqlite_schema WHERE name LIKE '\\_ltx\\_%' ESCAPE '\\';";
    assert!(run(&mut db, &store, "schema", reserved, None, 1_700)
        .unwrap()
        .rows
        .is_empty());

    // Deploy a branch that has its own records onto main.
    poll_immediate(db.create_branch_async(&adapter, "feat", "main", BranchMode::Cow, None, 1_800))
        .unwrap();
    run(
        &mut db,
        &store,
        "feat",
        "ALTER TABLE t ADD COLUMN note TEXT;",
        Some("feat-ddl"),
        1_900,
    )
    .unwrap();
    let diff = poll_immediate(db.deploy_diff_async(&adapter, "feat", "main", 2_000)).unwrap();
    let names: Vec<_> = diff.iter().map(|row| row.object_name.as_str()).collect();
    assert_eq!(names, ["t"]);
    poll_immediate(db.deploy_branch_async(&adapter, "feat", "main", 100, 2_100)).unwrap();
    assert_eq!(count(&mut db, &store, "main", 2_200), 1);
    let after_deploy = run(&mut db, &store, "main", sql, Some("k"), 2_300).unwrap();
    assert_eq!(after_deploy.tip_txid, on_main.tip_txid);
    assert_eq!(count(&mut db, &store, "main", 2_400), 1);
    let main_keys = run(
        &mut db,
        &store,
        "main",
        "SELECT branch, key FROM _ltx_idempotency WHERE branch = 'main';",
        None,
        2_500,
    )
    .unwrap();
    assert_eq!(
        main_keys.rows,
        vec![vec![
            SqlValue::Text("main".to_string()),
            SqlValue::Text("k".to_string())
        ]]
    );
}

#[test]
fn keyed_request_cannot_change_branches() {
    let store = MemObjectStore::new();
    let adapter = SyncAsAsyncStore(&store);
    let mut db = seeded(&store, "a");
    poll_immediate(db.create_branch_async(&adapter, "dev", "main", BranchMode::Cow, None, 1_100))
        .unwrap();
    let switched = run(
        &mut db,
        &store,
        "main",
        "PRAGMA ltx_branch = 'dev'; INSERT INTO t (v) VALUES ('x');",
        Some("switch"),
        1_200,
    );
    assert!(
        matches!(switched, Err(EngineError::InvalidArgument(_))),
        "{switched:?}"
    );
    assert_eq!(count(&mut db, &store, "dev", 1_300), 0);
    assert_eq!(count(&mut db, &store, "main", 1_300), 0);
}
