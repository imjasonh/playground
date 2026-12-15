//! Regression tests for deploy bugs that `tests/ddl_differential.rs` found.

use ltx_vfs::engine::BranchMode;
use ltx_vfs::engine::EngineError;
use ltx_vfs::engine::LtxDatabase;
use ltx_vfs::engine::QueryResult;
use ltx_vfs::engine::SqlValue;
use ltx_vfs::sequencer::NodeConfig;
use ltx_vfs::store::poll_immediate;
use ltx_vfs::store::CasWriteOutcome;
use ltx_vfs::store::MemObjectStore;
use ltx_vfs::store::ObjectMeta;
use ltx_vfs::store::PutCondition;
use ltx_vfs::store::StoreError;
use ltx_vfs::store::StoredObjectOpt;
use ltx_vfs::store::SyncAsAsyncStore;
use ltx_vfs::store::SyncObjectStore;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering;
use std::sync::Arc;

/// Fails every write after the `commits_left`th commit to `main`, until `heal`. This is what a
/// deploy sees when a writer on another node fences it out after its setup commit.
struct CutoffStore {
    inner: Arc<MemObjectStore>,
    commits_left: AtomicUsize,
    cut: AtomicBool,
}

impl CutoffStore {
    fn heal(&self) {
        self.commits_left.store(usize::MAX, Ordering::SeqCst);
        self.cut.store(false, Ordering::SeqCst);
    }
}

impl SyncObjectStore for CutoffStore {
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
        if self.cut.load(Ordering::SeqCst) {
            return Err(StoreError::Transient("cut off".to_string()));
        }
        let out = self.inner.put_conditional(key, data, condition, now_ms);
        if key.ends_with("refs/main.json")
            && out.is_ok()
            && self.commits_left.fetch_sub(1, Ordering::SeqCst) == 1
        {
            self.cut.store(true, Ordering::SeqCst);
        }
        out
    }

    fn delete(&self, key: &str) -> Result<(), StoreError> {
        self.inner.delete(key)
    }

    fn list_prefix(&self, prefix: &str) -> Result<Vec<ObjectMeta>, StoreError> {
        self.inner.list_prefix(prefix)
    }
}

struct Engine {
    store: Arc<dyn SyncObjectStore>,
    db: LtxDatabase,
    now: i64,
}

impl Engine {
    fn new() -> Self {
        Self::over(Arc::new(MemObjectStore::new()))
    }

    fn over(store: Arc<dyn SyncObjectStore>) -> Self {
        let cfg = NodeConfig {
            node_id: "node-reg".to_string(),
            db_id: "reg".to_string(),
            tier1_frames: 64,
            tier2_bytes: 256 * 1024,
            lease_ttl_ms: 3_000,
            gc_grace_ms: 600_000,
            ..NodeConfig::default()
        };
        let db = LtxDatabase::open_sync("reg.db", cfg, Arc::clone(&store), "main", 10_000)
            .expect("open main");
        Self {
            store,
            db,
            now: 10_000,
        }
    }

    fn tick(&mut self) -> i64 {
        self.now += 10;
        self.now
    }

    fn exec(&mut self, branch: &str, sql: &str) -> Result<QueryResult, EngineError> {
        let now = self.tick();
        let adapter = SyncAsAsyncStore(&*self.store);
        poll_immediate(
            self.db
                .execute_async(&adapter, Some(branch), None, sql, now),
        )
    }

    fn ok(&mut self, branch: &str, sql: &str) -> Vec<Vec<SqlValue>> {
        self.exec(branch, sql)
            .unwrap_or_else(|e| panic!("{sql}: {e}"))
            .rows
    }

    fn fork(&mut self, name: &str, mode: BranchMode) {
        let now = self.tick();
        let adapter = SyncAsAsyncStore(&*self.store);
        poll_immediate(
            self.db
                .create_branch_async(&adapter, name, "main", mode, None, now),
        )
        .expect("fork");
    }

    fn deploy(&mut self, source: &str) -> Result<(), EngineError> {
        let now = self.tick();
        let adapter = SyncAsAsyncStore(&*self.store);
        poll_immediate(
            self.db
                .deploy_branch_async(&adapter, source, "main", 2, now),
        )
        .map(|_| ())
    }

    fn remove_leftovers(&mut self, branch: &str) -> Result<Vec<String>, EngineError> {
        let now = self.tick();
        let adapter = SyncAsAsyncStore(&*self.store);
        poll_immediate(self.db.remove_deploy_leftovers_async(&adapter, branch, now))
    }

    fn names(&mut self, branch: &str) -> Vec<String> {
        self.ok(
            branch,
            "SELECT name FROM sqlite_schema WHERE name NOT LIKE 'sqlite%' ORDER BY name",
        )
        .into_iter()
        .map(|r| match &r[0] {
            SqlValue::Text(s) => s.clone(),
            other => panic!("expected text, got {other:?}"),
        })
        .collect()
    }
}

#[test]
fn shadow_copy_of_a_table_that_views_and_triggers_name() {
    let mut eng = Engine::new();
    eng.ok(
        "main",
        "CREATE TABLE p (id INTEGER PRIMARY KEY, name TEXT); \
         CREATE TABLE c (id INTEGER PRIMARY KEY, p_id INTEGER, legacy TEXT); \
         CREATE VIEW c_names AS SELECT c.id, p.name FROM c JOIN p ON p.id = c.p_id; \
         CREATE TRIGGER p_cleanup AFTER DELETE ON p BEGIN DELETE FROM c WHERE p_id = OLD.id; END; \
         INSERT INTO p VALUES (1, 'one'); INSERT INTO c VALUES (1, 1, 'x'), (2, 1, 'y');",
    );
    eng.fork("feat", BranchMode::Cow);
    eng.ok(
        "feat",
        "PRAGMA legacy_alter_table = ON; \
         CREATE TABLE c_new (id INTEGER PRIMARY KEY, p_id INTEGER); \
         INSERT INTO c_new SELECT id, p_id FROM c; DROP TABLE c; \
         ALTER TABLE c_new RENAME TO c; PRAGMA legacy_alter_table = OFF;",
    );
    eng.deploy("feat").expect("deploy");
    assert_eq!(
        eng.ok("main", "SELECT id, name FROM c_names ORDER BY id"),
        [
            [SqlValue::Integer(1), SqlValue::Text("one".into())],
            [SqlValue::Integer(2), SqlValue::Text("one".into())],
        ]
    );
    eng.ok("main", "DELETE FROM p WHERE id = 1");
    assert_eq!(
        eng.ok("main", "SELECT COUNT(*) FROM c"),
        [[SqlValue::Integer(0)]]
    );
}

#[test]
fn failed_deploy_drops_its_shadow_table_and_triggers() {
    let mut eng = Engine::new();
    eng.ok(
        "main",
        "CREATE TABLE p (id INTEGER PRIMARY KEY); \
         CREATE TABLE c (id INTEGER PRIMARY KEY, p_id INTEGER); \
         INSERT INTO p VALUES (1); INSERT INTO c VALUES (1, 1), (2, 1), (3, 99);",
    );
    eng.fork("feat", BranchMode::SchemaOnly);
    eng.ok(
        "feat",
        "DROP TABLE c; CREATE TABLE c (id INTEGER PRIMARY KEY, p_id INTEGER REFERENCES p(id));",
    );
    let before = eng.names("main");
    assert!(eng.deploy("feat").is_err());
    assert_eq!(eng.names("main"), before);
    assert_eq!(
        eng.ok("main", "SELECT COUNT(*) FROM c"),
        [[SqlValue::Integer(3)]]
    );
}

#[test]
fn shadow_copy_refuses_rows_that_break_a_new_unique_constraint() {
    let mut eng = Engine::new();
    eng.ok(
        "main",
        "CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER, b TEXT); \
         INSERT INTO t VALUES (1, 1, 'x'), (2, 1, 'x'), (3, 2, 'y');",
    );
    eng.fork("feat", BranchMode::SchemaOnly);
    eng.ok(
        "feat",
        "DROP TABLE t; CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER, b TEXT, UNIQUE (a, b));",
    );
    let before = eng.names("main");
    assert!(eng.deploy("feat").is_err());
    assert_eq!(eng.names("main"), before);
    assert_eq!(
        eng.ok("main", "SELECT id FROM t ORDER BY id"),
        [
            [SqlValue::Integer(1)],
            [SqlValue::Integer(2)],
            [SqlValue::Integer(3)]
        ]
    );
}

#[test]
fn foreign_key_violations_from_before_the_deploy_do_not_block_it() {
    let mut eng = Engine::new();
    eng.ok(
        "main",
        "CREATE TABLE p (id INTEGER PRIMARY KEY); \
         CREATE TABLE c (id INTEGER PRIMARY KEY, p_id INTEGER REFERENCES p(id)); \
         INSERT INTO p VALUES (1); \
         PRAGMA foreign_keys = OFF; \
         INSERT INTO c VALUES (1, 1), (2, 99); \
         PRAGMA foreign_keys = ON;",
    );
    eng.fork("feat", BranchMode::SchemaOnly);
    eng.ok(
        "feat",
        "DROP TABLE c; \
         CREATE TABLE c (id INTEGER PRIMARY KEY, p_id INTEGER REFERENCES p(id), \
           CHECK (id > 0)); \
         CREATE TABLE notes (id INTEGER PRIMARY KEY);",
    );
    eng.deploy("feat").expect("deploy");
    assert_eq!(
        eng.ok("main", "SELECT id, p_id FROM c ORDER BY id"),
        [
            [SqlValue::Integer(1), SqlValue::Integer(1)],
            [SqlValue::Integer(2), SqlValue::Integer(99)]
        ]
    );
    assert!(eng.names("main").contains(&"notes".to_string()));
}

#[test]
fn names_that_look_like_internal_ones_are_deployed() {
    let mut eng = Engine::new();
    eng.ok(
        "main",
        "CREATE TABLE altx_seen (id INTEGER PRIMARY KEY); CREATE TABLE t (id INTEGER PRIMARY KEY);",
    );
    eng.fork("feat", BranchMode::SchemaOnly);
    assert_eq!(eng.names("feat"), ["altx_seen", "t"]);
    eng.ok(
        "feat",
        "CREATE TABLE xltx_notes (id INTEGER PRIMARY KEY, body TEXT);",
    );
    eng.deploy("feat").expect("deploy");
    assert_eq!(eng.names("main"), ["altx_seen", "t", "xltx_notes"]);
}

#[test]
fn shadow_copy_of_a_quoted_non_ascii_column() {
    let mut eng = Engine::new();
    eng.ok(
        "main",
        "CREATE TABLE t (id INTEGER PRIMARY KEY, \"café\" TEXT); INSERT INTO t VALUES (1, 'x');",
    );
    eng.fork("feat", BranchMode::SchemaOnly);
    eng.ok(
        "feat",
        "DROP TABLE t; CREATE TABLE t (id INTEGER PRIMARY KEY, \"café\" TEXT CHECK (\"café\" <> ''));",
    );
    eng.deploy("feat").expect("deploy");
    assert_eq!(
        eng.ok("main", "SELECT id, \"café\" FROM t"),
        [[SqlValue::Integer(1), SqlValue::Text("x".into())]]
    );
}

#[test]
fn added_columns_that_alter_table_rejects_are_shadow_copied() {
    let mut eng = Engine::new();
    eng.ok(
        "main",
        "CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER); INSERT INTO t VALUES (1, 3);",
    );
    eng.fork("feat", BranchMode::SchemaOnly);
    eng.ok(
        "feat",
        "DROP TABLE t; CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER, \
           created TEXT DEFAULT CURRENT_TIMESTAMP, \
           doubled INTEGER DEFAULT (2 * 2), \
           tripled INTEGER GENERATED ALWAYS AS (a * 3) STORED);",
    );
    eng.deploy("feat").expect("deploy");
    assert_eq!(
        eng.ok(
            "main",
            "SELECT id, a, created IS NOT NULL, doubled, tripled FROM t"
        ),
        [[
            SqlValue::Integer(1),
            SqlValue::Integer(3),
            SqlValue::Integer(1),
            SqlValue::Integer(4),
            SqlValue::Integer(9)
        ]]
    );
}

#[test]
fn shadow_copy_of_a_table_with_generated_columns() {
    let mut eng = Engine::new();
    eng.ok(
        "main",
        "CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER, \
           b INTEGER GENERATED ALWAYS AS (a * 2) VIRTUAL); \
         INSERT INTO t (id, a) VALUES (1, 3);",
    );
    eng.fork("feat", BranchMode::SchemaOnly);
    eng.ok(
        "feat",
        "DROP TABLE t; CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER CHECK (a > 0), \
           b INTEGER GENERATED ALWAYS AS (a * 2) VIRTUAL, \
           c INTEGER NOT NULL GENERATED ALWAYS AS (a + 1) STORED);",
    );
    eng.deploy("feat").expect("deploy");
    eng.ok("main", "INSERT INTO t (id, a) VALUES (2, 5)");
    assert_eq!(
        eng.ok("main", "SELECT id, a, b, c FROM t ORDER BY id"),
        [
            [1, 3, 6, 4].map(SqlValue::Integer),
            [2, 5, 10, 6].map(SqlValue::Integer)
        ]
    );
}

#[test]
fn partial_unique_index_checks_only_the_rows_it_covers() {
    let mut eng = Engine::new();
    eng.ok(
        "main",
        "CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER, live INTEGER); \
         INSERT INTO t VALUES (1, 5, 0), (2, 5, 0), (3, 5, 1), (4, 6, 1);",
    );
    eng.fork("feat", BranchMode::SchemaOnly);
    eng.ok("feat", "CREATE UNIQUE INDEX t_a ON t (a) WHERE live = 1;");
    eng.deploy("feat").expect("deploy");
    assert!(eng.names("main").contains(&"t_a".to_string()));

    eng.ok("main", "INSERT INTO t VALUES (5, 6, 0)");
    eng.fork("feat2", BranchMode::SchemaOnly);
    eng.ok("feat2", "CREATE UNIQUE INDEX t_a_all ON t (a) WHERE a > 5;");
    let err = eng.deploy("feat2").expect_err("rows 4 and 5 share a = 6");
    assert!(err.to_string().contains("duplicates"), "{err}");
}

#[test]
fn renaming_a_column_that_a_table_check_names_keeps_its_values() {
    let mut eng = Engine::new();
    eng.ok(
        "main",
        "CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER CHECK (a < 100), CHECK (a > 0)); \
         INSERT INTO t VALUES (1, 5);",
    );
    eng.fork("feat", BranchMode::SchemaOnly);
    eng.ok("feat", "ALTER TABLE t RENAME COLUMN a TO b;");
    eng.deploy("feat").expect("deploy");
    assert_eq!(
        eng.ok("main", "SELECT id, b FROM t"),
        [[SqlValue::Integer(1), SqlValue::Integer(5)]]
    );
}

#[test]
fn renaming_a_column_and_changing_its_check_deploys_the_new_check() {
    let mut eng = Engine::new();
    eng.ok(
        "main",
        "CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER CHECK (id > 0)); \
         INSERT INTO t VALUES (1, 5);",
    );
    eng.fork("feat", BranchMode::SchemaOnly);
    eng.ok(
        "feat",
        "DROP TABLE t; CREATE TABLE t (id INTEGER PRIMARY KEY, b INTEGER CHECK (id < 100));",
    );
    eng.deploy("feat").expect("deploy");
    let err = eng
        .exec("main", "INSERT INTO t VALUES (200, 1)")
        .expect_err("the new CHECK rejects id 200");
    assert!(err.to_string().contains("CHECK constraint"), "{err}");
}

fn cut_off_deploy_fixture() -> (Engine, Arc<CutoffStore>) {
    let cutoff = Arc::new(CutoffStore {
        inner: Arc::new(MemObjectStore::new()),
        commits_left: AtomicUsize::new(usize::MAX),
        cut: AtomicBool::new(false),
    });
    let mut eng = Engine::over(Arc::clone(&cutoff) as Arc<dyn SyncObjectStore>);
    eng.ok(
        "main",
        "CREATE TABLE orders (id INTEGER PRIMARY KEY, amount INTEGER NOT NULL); \
         INSERT INTO orders VALUES (1, 10), (2, 10);",
    );
    eng.fork("feat", BranchMode::SchemaOnly);
    eng.ok(
        "feat",
        "DROP TABLE orders; \
         CREATE TABLE orders (id INTEGER PRIMARY KEY, amount INTEGER NOT NULL CHECK (amount > 0) UNIQUE);",
    );
    (eng, cutoff)
}

/// Runs a deploy that fails on `UNIQUE` and then loses every write after its setup commit, so
/// its own cleanup can't commit.
fn deploy_that_cannot_clean_up() -> Engine {
    let (mut eng, cutoff) = cut_off_deploy_fixture();
    cutoff.commits_left.store(1, Ordering::SeqCst);
    let err = eng
        .deploy("feat")
        .expect_err("the duplicate amounts break UNIQUE");
    assert!(
        err.to_string().contains("UNIQUE"),
        "unexpected error: {err}"
    );
    assert!(cutoff.cut.load(Ordering::SeqCst), "the cutoff never fired");
    cutoff.heal();
    eng
}

fn leftovers() -> Vec<String> {
    [
        "_ltx_shadow_orders",
        "_ltx_trg_del_orders",
        "_ltx_trg_ins_orders",
        "_ltx_trg_upd_orders",
    ]
    .map(String::from)
    .to_vec()
}

#[test]
fn leftover_shadow_objects_fail_writes_that_the_new_schema_rejects() {
    let mut eng = deploy_that_cannot_clean_up();
    let names = eng.names("main");
    assert!(names.starts_with(&leftovers()), "no leftovers: {names:?}");

    // The old schema accepts these rows. The shadow table's CHECK rejects them through the
    // sync triggers.
    for sql in [
        "INSERT INTO orders VALUES (3, -5)",
        "UPDATE orders SET amount = -1 WHERE id = 1",
    ] {
        let err = eng.exec("main", sql).expect_err(sql);
        assert!(err.to_string().contains("CHECK constraint"), "{sql}: {err}");
    }
    // Writes the new schema accepts, and deletes, still go through.
    eng.ok("main", "INSERT INTO orders VALUES (4, 7)");
    eng.ok("main", "DELETE FROM orders WHERE id = 2");
}

#[test]
fn removing_deploy_leftovers_restores_writes_and_keeps_rows() {
    let mut eng = deploy_that_cannot_clean_up();
    let mut removed = eng.remove_leftovers("main").expect("cleanup");
    removed.sort();
    assert_eq!(removed, leftovers());
    assert_eq!(eng.names("main"), ["orders"]);
    assert_eq!(
        eng.ok("main", "SELECT id, amount FROM orders ORDER BY id"),
        [
            [SqlValue::Integer(1), SqlValue::Integer(10)],
            [SqlValue::Integer(2), SqlValue::Integer(10)],
        ]
    );
    eng.ok("main", "INSERT INTO orders VALUES (3, -5)");
    eng.ok("main", "UPDATE orders SET amount = -1 WHERE id = 1");

    // A second call finds nothing and commits nothing.
    let tip = eng.exec("main", "SELECT 1").expect("tip").tip_txid;
    assert_eq!(
        eng.remove_leftovers("main").expect("again"),
        Vec::<String>::new()
    );
    assert_eq!(eng.exec("main", "SELECT 1").expect("tip").tip_txid, tip);
}

#[test]
fn removing_deploy_leftovers_through_sql_and_on_a_clean_branch() {
    let mut eng = deploy_that_cannot_clean_up();
    assert_eq!(
        eng.ok("main", "SELECT ltx_deploy_cleanup('main')"),
        [[SqlValue::Integer(4)]]
    );
    assert_eq!(eng.names("main"), ["orders"]);
    assert_eq!(
        eng.ok("main", "SELECT ltx_deploy_cleanup('main')"),
        [[SqlValue::Integer(0)]]
    );
    // The user's own objects stay, including ones that look like the internal ones.
    eng.ok(
        "main",
        "CREATE TABLE ltx_shadow_orders (id INTEGER PRIMARY KEY); \
         CREATE TRIGGER trg_orders AFTER INSERT ON orders BEGIN SELECT 1; END;",
    );
    assert_eq!(
        eng.remove_leftovers("main").expect("cleanup"),
        Vec::<String>::new()
    );
    assert_eq!(
        eng.names("main"),
        ["ltx_shadow_orders", "orders", "trg_orders"]
    );
}

/// Commits a trigger on `t` through another connection to `main` just before
/// the `race_at`th write of `main`'s ref.
struct RaceStore {
    inner: Arc<MemObjectStore>,
    ref_puts: AtomicUsize,
    race_at: usize,
}

impl SyncObjectStore for RaceStore {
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
        if key.ends_with("refs/main.json")
            && self.ref_puts.fetch_add(1, Ordering::SeqCst) + 1 == self.race_at
        {
            Engine::over(self.inner.clone()).ok(
                "main",
                "CREATE TRIGGER audit AFTER INSERT ON t BEGIN SELECT 1; END;",
            );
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

/// Deploys a shadow copy of `t` over a [`RaceStore`], and returns the store
/// and the result.
fn deploy_racing_a_trigger(race_at: usize) -> (Arc<RaceStore>, Engine, Result<(), EngineError>) {
    let store = Arc::new(RaceStore {
        inner: Arc::new(MemObjectStore::new()),
        ref_puts: AtomicUsize::new(0),
        race_at,
    });
    let mut eng = Engine::over(store.clone());
    eng.ok(
        "main",
        "CREATE TABLE t (id INTEGER PRIMARY KEY, v INTEGER); INSERT INTO t VALUES (1, 1), (2, 2);",
    );
    eng.fork("feat", BranchMode::SchemaOnly);
    eng.ok(
        "feat",
        "DROP TABLE t; CREATE TABLE t (id INTEGER PRIMARY KEY, v INTEGER CHECK (v > 0));",
    );
    store.ref_puts.store(0, Ordering::SeqCst);
    let deployed = eng.deploy("feat");
    (store, eng, deployed)
}

#[test]
fn schema_change_that_races_the_cutover_commit_fails_the_deploy() {
    let (store, _, deployed) = deploy_racing_a_trigger(usize::MAX);
    deployed.expect("deploy without a race");
    let cutover = store.ref_puts.load(Ordering::SeqCst);

    let (_, mut eng, deployed) = deploy_racing_a_trigger(cutover);
    let err = deployed.expect_err("the cutover would drop the new trigger");
    assert!(
        matches!(err, EngineError::SchemaConflict(_)),
        "unexpected error: {err}"
    );
    assert_eq!(eng.names("main"), ["audit", "t"]);
}
