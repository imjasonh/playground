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
