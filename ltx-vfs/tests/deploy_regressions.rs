//! Regression tests for deploy bugs that `tests/ddl_differential.rs` found.

use ltx_vfs::engine::BranchMode;
use ltx_vfs::engine::EngineError;
use ltx_vfs::engine::LtxDatabase;
use ltx_vfs::engine::QueryResult;
use ltx_vfs::engine::SqlValue;
use ltx_vfs::sequencer::NodeConfig;
use ltx_vfs::store::poll_immediate;
use ltx_vfs::store::MemObjectStore;
use ltx_vfs::store::SyncAsAsyncStore;
use ltx_vfs::store::SyncObjectStore;
use std::sync::Arc;

struct Engine {
    store: Arc<MemObjectStore>,
    db: LtxDatabase,
    now: i64,
}

impl Engine {
    fn new() -> Self {
        let store = Arc::new(MemObjectStore::new());
        let cfg = NodeConfig {
            node_id: "node-reg".to_string(),
            db_id: "reg".to_string(),
            tier1_frames: 64,
            tier2_bytes: 256 * 1024,
            lease_ttl_ms: 3_000,
            gc_grace_ms: 600_000,
            ..NodeConfig::default()
        };
        let db = LtxDatabase::open_sync(
            "reg.db",
            cfg,
            Arc::clone(&store) as Arc<dyn SyncObjectStore>,
            "main",
            10_000,
        )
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
