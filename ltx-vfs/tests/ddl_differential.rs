//! Differential tests for `ltx_deploy_diff` and `ltx_deploy_branch`.
//!
//! Each case builds a base schema with rows on `main`, forks `feat`, runs a
//! source migration on `feat` and a target change plus live rows on `main`,
//! and deploys `feat` onto `main`. Plain SQLite is the reference: the source
//! migration replayed on a plain copy of `main`, with the objects that `main`
//! added since the fork kept, gives the schema and rows that the deploy must
//! produce. A live-row conflict that the deploy reports must be one that the
//! replay also hits, and a deploy that fails must leave `main` untouched.

use ltx_vfs::engine::BranchMode;
use ltx_vfs::engine::EngineError;
use ltx_vfs::engine::LtxDatabase;
use ltx_vfs::engine::QueryResult;
use ltx_vfs::engine::SqlValue;
use ltx_vfs::schema_diff::DeployDiffRow;
use ltx_vfs::sequencer::NodeConfig;
use ltx_vfs::store::poll_immediate;
use ltx_vfs::store::MemObjectStore;
use ltx_vfs::store::SyncAsAsyncStore;
use ltx_vfs::store::SyncObjectStore;
use rusqlite::types::Value;
use rusqlite::Connection;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::sync::Arc;

const PARENT: &str = "CREATE TABLE parent (id INTEGER PRIMARY KEY, name TEXT NOT NULL, \
     code VARCHAR(20) UNIQUE, score REAL DEFAULT 0)";
const PARENT_BODY: &str =
    "id INTEGER PRIMARY KEY, name TEXT NOT NULL, code VARCHAR(20) UNIQUE, score REAL DEFAULT 0";
const PARENT_COLS: &[&str] = &["id", "name", "code", "score"];
const CHILD: &str = "CREATE TABLE child (id INTEGER PRIMARY KEY, \
     parent_id INTEGER REFERENCES parent(id), \
     qty INTEGER NOT NULL DEFAULT 1 CHECK (qty >= 0), note TEXT, data BLOB)";
const CHILD_BODY: &str = "id INTEGER PRIMARY KEY, parent_id INTEGER REFERENCES parent(id), \
     qty INTEGER NOT NULL DEFAULT 1 CHECK (qty >= 0), note TEXT, data BLOB";
const CHILD_COLS: &[&str] = &["id", "parent_id", "qty", "note", "data"];
const CHILD_PARENT_IDX: &str = "CREATE INDEX child_parent ON child(parent_id)";
const CHILD_BIG_IDX: &str = "CREATE INDEX child_big ON child(qty) WHERE qty > 10";
const PARENT_LOWER_IDX: &str = "CREATE INDEX parent_lower ON parent(lower(name))";
const CHILD_VIEW: &str = "CREATE VIEW child_names AS SELECT c.id, p.name, c.qty \
     FROM child AS c JOIN parent AS p ON p.id = c.parent_id";
const CHILD_TRIGGER: &str = "CREATE TRIGGER child_qty AFTER UPDATE OF qty ON child BEGIN \
     UPDATE parent SET score = score + 1 WHERE id = NEW.parent_id; END";
const PARENT_TRIGGER: &str = "CREATE TRIGGER parent_cleanup AFTER DELETE ON parent BEGIN \
     DELETE FROM child WHERE parent_id = OLD.id; END";

/// Optional objects in the base schema, on top of `parent`, `child`, and
/// `child_parent`.
#[derive(Clone, Copy, Debug)]
struct Base {
    view: bool,
    triggers: bool,
    partial_index: bool,
    expression_index: bool,
}

const BASES: [Base; 4] = [
    Base {
        view: false,
        triggers: false,
        partial_index: false,
        expression_index: false,
    },
    Base {
        view: true,
        triggers: true,
        partial_index: true,
        expression_index: true,
    },
    Base {
        view: true,
        triggers: true,
        partial_index: false,
        expression_index: false,
    },
    Base {
        view: false,
        triggers: false,
        partial_index: true,
        expression_index: true,
    },
];

impl Base {
    fn ddl(self) -> String {
        let mut stmts = vec![PARENT, CHILD, CHILD_PARENT_IDX];
        if self.partial_index {
            stmts.push(CHILD_BIG_IDX);
        }
        if self.expression_index {
            stmts.push(PARENT_LOWER_IDX);
        }
        if self.view {
            stmts.push(CHILD_VIEW);
        }
        if self.triggers {
            stmts.push(CHILD_TRIGGER);
            stmts.push(PARENT_TRIGGER);
        }
        script(&stmts)
    }

    /// Indexes and triggers that `DROP TABLE table` removes and a rebuild
    /// must create again.
    fn attached_to(self, table: &str) -> Vec<&'static str> {
        let mut out = Vec::new();
        match table {
            "child" => {
                out.push(CHILD_PARENT_IDX);
                if self.partial_index {
                    out.push(CHILD_BIG_IDX);
                }
                if self.triggers {
                    out.push(CHILD_TRIGGER);
                }
            }
            "parent" => {
                if self.expression_index {
                    out.push(PARENT_LOWER_IDX);
                }
                if self.triggers {
                    out.push(PARENT_TRIGGER);
                }
            }
            other => panic!("no base table {other}"),
        }
        out
    }
}

fn script(stmts: &[&str]) -> String {
    stmts.iter().map(|s| format!("{s};\n")).collect()
}

/// The 12-step SQLite table change: create the new table, copy the columns
/// it shares with the old one, drop the old one, and rename the new one.
/// Legacy rename keeps views and triggers that name the table untouched, and
/// foreign keys stay off so dropping a parent table deletes no child rows.
fn rebuild(base: Base, table: &str, body: &str, copy: &[&str]) -> String {
    let cols = copy.join(", ");
    let mut out = format!(
        "PRAGMA foreign_keys = OFF;\n\
         PRAGMA legacy_alter_table = ON;\n\
         CREATE TABLE {table}_new ({body});\n\
         INSERT INTO {table}_new ({cols}) SELECT {cols} FROM {table};\n\
         DROP TABLE {table};\n\
         ALTER TABLE {table}_new RENAME TO {table};\n"
    );
    out.push_str(&script(&base.attached_to(table)));
    out.push_str("PRAGMA legacy_alter_table = OFF;\nPRAGMA foreign_keys = ON;\n");
    out
}

/// A schema change: the SQL that makes it, and the objects whose
/// definition it creates, changes, or drops.
struct Change {
    sql: String,
    touches: Vec<&'static str>,
}

fn change(sql: impl Into<String>, touches: &[&'static str]) -> Change {
    Change {
        sql: sql.into(),
        touches: touches.to_vec(),
    }
}

struct SourceChange {
    name: &'static str,
    /// Copies rows that a rebuild can't fill, so the branch must start empty.
    needs_empty_branch: bool,
    make: fn(Base) -> Change,
}

fn source_changes() -> Vec<SourceChange> {
    fn s(name: &'static str, make: fn(Base) -> Change) -> SourceChange {
        SourceChange {
            name,
            needs_empty_branch: false,
            make,
        }
    }
    vec![
        s("none", |_| change("", &[])),
        s("add_nullable_column", |_| {
            change("ALTER TABLE child ADD COLUMN tag TEXT;", &["child"])
        }),
        s("add_defaulted_not_null_column", |_| {
            change(
                "ALTER TABLE child ADD COLUMN status TEXT NOT NULL DEFAULT 'new';",
                &["child"],
            )
        }),
        s("rename_column", |_| {
            change("ALTER TABLE child RENAME COLUMN note TO memo;", &["child"])
        }),
        s("drop_column", |_| {
            change("ALTER TABLE child DROP COLUMN data;", &["child"])
        }),
        s("rebuild_drop_column", |b| {
            let body = CHILD_BODY.replace(", data BLOB", "");
            change(rebuild(b, "child", &body, &CHILD_COLS[..4]), &["child"])
        }),
        s("table_check", |b| {
            let body = format!("{CHILD_BODY}, CHECK (qty < 1000)");
            change(rebuild(b, "child", &body, CHILD_COLS), &["child"])
        }),
        s("column_not_null", |b| {
            let body = CHILD_BODY.replace("note TEXT", "note TEXT NOT NULL");
            change(rebuild(b, "child", &body, CHILD_COLS), &["child"])
        }),
        SourceChange {
            name: "required_column_without_default",
            needs_empty_branch: true,
            make: |b| {
                let body = format!("{CHILD_BODY}, must TEXT NOT NULL");
                change(rebuild(b, "child", &body, CHILD_COLS), &["child"])
            },
        },
        s("retype_column", |b| {
            let body = CHILD_BODY.replace("note TEXT", "note VARCHAR(40)");
            change(rebuild(b, "child", &body, CHILD_COLS), &["child"])
        }),
        s("add_foreign_key_column", |_| {
            change(
                "ALTER TABLE child ADD COLUMN owner_id INTEGER REFERENCES parent(id);",
                &["child"],
            )
        }),
        s("unique_index", |_| {
            change(
                "CREATE UNIQUE INDEX child_note_unique ON child(note);",
                &["child_note_unique"],
            )
        }),
        s("partial_unique_index", |_| {
            change(
                "CREATE UNIQUE INDEX child_big_note ON child(note) WHERE qty > 10;",
                &["child_big_note"],
            )
        }),
        s("expression_index", |_| {
            change(
                "CREATE INDEX child_lower_note ON child(lower(note));",
                &["child_lower_note"],
            )
        }),
        s("new_view", |_| {
            change(
                "CREATE VIEW big_children AS SELECT id, qty FROM child WHERE qty > 10;",
                &["big_children"],
            )
        }),
        s("new_trigger", |_| {
            change(
                "CREATE TRIGGER child_default_note AFTER INSERT ON child WHEN NEW.note IS NULL \
                 BEGIN UPDATE child SET note = 'none' WHERE id = NEW.id; END;",
                &["child_default_note"],
            )
        }),
        s("drop_index", |_| {
            change("DROP INDEX IF EXISTS child_parent;", &["child_parent"])
        }),
        s("drop_dependents", |b| {
            if b.view || b.triggers {
                change(
                    "DROP VIEW child_names; DROP TRIGGER child_qty;",
                    &["child_names", "child_qty"],
                )
            } else if b.partial_index {
                change("DROP INDEX child_big;", &["child_big"])
            } else {
                change("DROP INDEX IF EXISTS child_parent;", &["child_parent"])
            }
        }),
        s("new_child_table", |_| {
            change(
                "CREATE TABLE tags (id INTEGER PRIMARY KEY, \
                 child_id INTEGER NOT NULL REFERENCES child(id) ON DELETE CASCADE, \
                 label TEXT NOT NULL DEFAULT '', UNIQUE (child_id, label)); \
                 CREATE INDEX tags_label ON tags(label);",
                &["tags", "tags_label"],
            )
        }),
        s("parent_unique_column", |b| {
            let body = format!("{PARENT_BODY}, email TEXT UNIQUE");
            change(rebuild(b, "parent", &body, PARENT_COLS), &["parent"])
        }),
        s("parent_column_not_null", |b| {
            let body = PARENT_BODY.replace("score REAL DEFAULT 0", "score REAL NOT NULL DEFAULT 0");
            change(rebuild(b, "parent", &body, PARENT_COLS), &["parent"])
        }),
        s("drop_child", |b| {
            let mut sql = String::new();
            let mut touches = vec!["child", "child_parent"];
            if b.view {
                sql.push_str("DROP VIEW child_names;\n");
                touches.push("child_names");
            }
            if b.triggers {
                sql.push_str("DROP TRIGGER parent_cleanup;\n");
                touches.extend(["parent_cleanup", "child_qty"]);
            }
            if b.partial_index {
                touches.push("child_big");
            }
            sql.push_str("DROP TABLE child;\n");
            Change { sql, touches }
        }),
        s("unique_table_constraint", |b| {
            let body = format!("{CHILD_BODY}, UNIQUE (parent_id, note)");
            change(rebuild(b, "child", &body, CHILD_COLS), &["child"])
        }),
        s("combined", |_| {
            change(
                "ALTER TABLE child ADD COLUMN tag TEXT; \
                 CREATE UNIQUE INDEX child_note_unique ON child(note); \
                 CREATE VIEW big_children AS SELECT id, qty FROM child WHERE qty > 10;",
                &["child", "child_note_unique", "big_children"],
            )
        }),
        s("lookalike_internal_name", |_| {
            change(
                "CREATE TABLE altx_notes (id INTEGER PRIMARY KEY, body TEXT);",
                &["altx_notes"],
            )
        }),
        s("without_rowid_table", |_| {
            change(
                "CREATE TABLE kv (k TEXT PRIMARY KEY, v BLOB) WITHOUT ROWID;",
                &["kv"],
            )
        }),
        s("collation_and_expression_default", |b| {
            let body = CHILD_BODY.replace(
                "note TEXT",
                "note TEXT COLLATE NOCASE DEFAULT (lower('NONE'))",
            );
            change(rebuild(b, "child", &body, CHILD_COLS), &["child"])
        }),
        s("generated_column", |_| {
            change(
                "ALTER TABLE child ADD COLUMN qty2 INTEGER GENERATED ALWAYS AS (qty * 2) VIRTUAL;",
                &["child"],
            )
        }),
    ]
}

struct TargetChange {
    name: &'static str,
    /// Runs the source change on the target too.
    same_as_source: bool,
    make: fn(Base) -> Change,
}

fn target_changes() -> Vec<TargetChange> {
    fn t(name: &'static str, make: fn(Base) -> Change) -> TargetChange {
        TargetChange {
            name,
            same_as_source: false,
            make,
        }
    }
    vec![
        t("none", |_| change("", &[])),
        t("index_on_parent", |_| {
            change(
                "CREATE INDEX parent_score ON parent(score);",
                &["parent_score"],
            )
        }),
        t("column_on_parent", |_| {
            change("ALTER TABLE parent ADD COLUMN region TEXT;", &["parent"])
        }),
        t("view_on_parent", |_| {
            change(
                "CREATE VIEW parent_names AS SELECT id, name FROM parent;",
                &["parent_names"],
            )
        }),
        TargetChange {
            name: "same_as_source",
            same_as_source: true,
            make: |_| change("", &[]),
        },
        t("column_on_child", |_| {
            change("ALTER TABLE child ADD COLUMN other TEXT;", &["child"])
        }),
        t("drop_child_index", |_| {
            change("DROP INDEX child_parent;", &["child_parent"])
        }),
        t("trigger_on_child", |_| {
            change(
                "CREATE TRIGGER child_touch AFTER INSERT ON child BEGIN \
                 UPDATE parent SET score = score WHERE id = NEW.parent_id; END;",
                &["child_touch"],
            )
        }),
    ]
}

const BASE_ROWS: &str = "\
    INSERT INTO parent VALUES (1, 'Alpha', 'A1', 1.5), (2, 'beta', 'B2', 2.0), (3, 'Gamma', NULL, 0);\n\
    INSERT INTO child VALUES (1, 1, 5, 'first', x'01'), (2, 1, 20, 'second', NULL), \
        (3, 2, 1, 'third', x'0203'), (4, 3, 12, 'fourth', NULL);\n";

/// Rows that `main` writes after the fork.
#[derive(Clone, Copy, Debug)]
enum Live {
    /// Rows that satisfy every source change.
    Clean,
    /// Rows that break the new UNIQUE, NOT NULL, and CHECK rules.
    Violating,
    /// A child row whose parent doesn't exist.
    Orphan,
}

impl Live {
    fn sql(self) -> &'static str {
        match self {
            Live::Clean => {
                "INSERT INTO parent (id, name, code, score) VALUES (4, 'Delta', 'D4', 2.5);\n\
                 INSERT INTO child (id, parent_id, qty, note, data) VALUES (5, 4, 3, 'fifth', NULL), (6, 2, 15, 'sixth', x'ff');\n\
                 UPDATE child SET qty = 7 WHERE id = 1;\n\
                 DELETE FROM child WHERE id = 3;\n"
            }
            Live::Violating => {
                "INSERT INTO parent (id, name, code, score) VALUES (5, 'Eps', NULL, NULL);\n\
                 INSERT INTO child (id, parent_id, qty, note, data) VALUES (7, 1, 5000, 'first', NULL), (8, 2, 30, 'second', NULL), \
                     (9, 1, 2, NULL, NULL);\n"
            }
            Live::Orphan => {
                "PRAGMA foreign_keys = OFF;\n\
                 INSERT INTO child (id, parent_id, qty, note, data) VALUES (10, 999, 4, 'orphan', NULL);\n\
                 PRAGMA foreign_keys = ON;\n"
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
struct SchemaRow {
    ty: String,
    name: String,
    tbl: String,
    sql: String,
}

/// A database's schema and every row of every table.
#[derive(Clone, Debug, PartialEq)]
struct Dump {
    schema: Vec<SchemaRow>,
    rows: BTreeMap<String, (Vec<String>, Vec<Vec<Value>>)>,
}

impl Dump {
    fn has(&self, ty: &str, name: &str) -> bool {
        self.find(ty, name).is_some()
    }

    fn find(&self, ty: &str, name: &str) -> Option<&SchemaRow> {
        self.schema
            .iter()
            .find(|o| o.ty == ty && o.name.eq_ignore_ascii_case(name))
    }

    fn find_any(&self, name: &str) -> Option<&SchemaRow> {
        self.schema
            .iter()
            .find(|o| o.name.eq_ignore_ascii_case(name))
    }
}

fn to_value(v: &SqlValue) -> Value {
    match v {
        SqlValue::Null => Value::Null,
        SqlValue::Integer(i) => Value::Integer(*i),
        SqlValue::Real(r) => Value::Real(*r),
        SqlValue::Text(s) => Value::Text(s.clone()),
        SqlValue::Blob(b) => Value::Blob(b.clone()),
    }
}

fn text(v: &SqlValue) -> String {
    match v {
        SqlValue::Text(s) => s.clone(),
        other => panic!("expected text, got {other:?}"),
    }
}

fn quote(name: &str) -> String {
    format!("\"{}\"", name.replace('"', "\"\""))
}

const SCHEMA_SQL: &str = "SELECT type, name, tbl_name, sql FROM sqlite_schema \
     WHERE sql IS NOT NULL AND name NOT LIKE 'sqlite\\_%' ESCAPE '\\' ORDER BY rowid";

fn columns_sql(table: &str) -> String {
    format!(
        "SELECT name FROM pragma_table_xinfo({}) WHERE hidden = 0 ORDER BY cid",
        sql_string(table)
    )
}

fn rows_sql(table: &str, cols: &[String]) -> String {
    let list = cols.iter().map(|c| quote(c)).collect::<Vec<_>>().join(", ");
    format!("SELECT {list} FROM {} ORDER BY 1", quote(table))
}

fn sql_string(s: &str) -> String {
    format!("'{}'", s.replace('\'', "''"))
}

/// One `MemObjectStore` and one engine with a `main` branch.
struct Engine {
    store: Arc<MemObjectStore>,
    db: LtxDatabase,
    now: i64,
}

impl Engine {
    fn new() -> Self {
        let store = Arc::new(MemObjectStore::new());
        let cfg = NodeConfig {
            node_id: "node-ddl".to_string(),
            db_id: "ddl".to_string(),
            tier1_frames: 64,
            tier2_bytes: 256 * 1024,
            lease_ttl_ms: 3_000,
            gc_grace_ms: 600_000,
            ..NodeConfig::default()
        };
        let now = 10_000;
        let db = LtxDatabase::open_sync(
            "ddl.db",
            cfg,
            Arc::clone(&store) as Arc<dyn SyncObjectStore>,
            "main",
            now,
        )
        .expect("open main");
        Self { store, db, now }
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

    fn fork(&mut self, mode: BranchMode) {
        let now = self.tick();
        let adapter = SyncAsAsyncStore(&*self.store);
        poll_immediate(
            self.db
                .create_branch_async(&adapter, "feat", "main", mode, None, now),
        )
        .expect("fork feat");
    }

    fn diff(&mut self) -> Result<Vec<DeployDiffRow>, EngineError> {
        let now = self.tick();
        let adapter = SyncAsAsyncStore(&*self.store);
        poll_immediate(self.db.deploy_diff_async(&adapter, "feat", "main", now))
    }

    fn deploy(&mut self, chunk_rows: usize) -> Result<(), EngineError> {
        let now = self.tick();
        let adapter = SyncAsAsyncStore(&*self.store);
        poll_immediate(
            self.db
                .deploy_branch_async(&adapter, "feat", "main", chunk_rows, now),
        )
        .map(|_| ())
    }

    fn dump(&mut self, branch: &str) -> Dump {
        let schema: Vec<SchemaRow> = self
            .exec(branch, SCHEMA_SQL)
            .expect("read sqlite_schema")
            .rows
            .iter()
            .map(|r| SchemaRow {
                ty: text(&r[0]),
                name: text(&r[1]),
                tbl: text(&r[2]),
                sql: text(&r[3]),
            })
            .collect();
        let mut rows = BTreeMap::new();
        for obj in schema.iter().filter(|o| o.ty == "table") {
            let cols: Vec<String> = self
                .exec(branch, &columns_sql(&obj.name))
                .expect("read columns")
                .rows
                .iter()
                .map(|r| text(&r[0]))
                .collect();
            let data = self
                .exec(branch, &rows_sql(&obj.name, &cols))
                .expect("read rows")
                .rows
                .iter()
                .map(|r| r.iter().map(to_value).collect())
                .collect();
            rows.insert(obj.name.to_ascii_lowercase(), (cols, data));
        }
        Dump { schema, rows }
    }
}

/// Loads a dump into a plain in-memory SQLite database. Rows go in before
/// indexes and triggers, so triggers don't fire on them.
fn plain_from(dump: &Dump) -> Connection {
    let conn = Connection::open_in_memory().expect("open plain SQLite");
    // The bundled SQLite turns foreign keys on by default. The deploy
    // cutover, like SQLite's documented 12-step table change, runs with
    // them off.
    conn.execute_batch("PRAGMA foreign_keys = OFF")
        .expect("plain foreign_keys");
    for obj in dump.schema.iter().filter(|o| o.ty == "table") {
        conn.execute_batch(&obj.sql)
            .unwrap_or_else(|e| panic!("plain {}: {e}", obj.sql));
    }
    for (table, (cols, data)) in &dump.rows {
        let marks = vec!["?"; cols.len()].join(", ");
        let list = cols.iter().map(|c| quote(c)).collect::<Vec<_>>().join(", ");
        let sql = format!("INSERT INTO {} ({list}) VALUES ({marks})", quote(table));
        for row in data {
            conn.execute(&sql, rusqlite::params_from_iter(row.iter()))
                .unwrap_or_else(|e| panic!("plain {sql}: {e}"));
        }
    }
    for ty in ["index", "view", "trigger"] {
        for obj in dump.schema.iter().filter(|o| o.ty == ty) {
            conn.execute_batch(&obj.sql)
                .unwrap_or_else(|e| panic!("plain {}: {e}", obj.sql));
        }
    }
    conn
}

fn plain_query(conn: &Connection, sql: &str) -> Vec<Vec<Value>> {
    let mut stmt = conn
        .prepare(sql)
        .unwrap_or_else(|e| panic!("plain {sql}: {e}"));
    let n = stmt.column_count();
    stmt.query_map([], |row| (0..n).map(|i| row.get::<_, Value>(i)).collect())
        .unwrap_or_else(|e| panic!("plain {sql}: {e}"))
        .map(|r| r.expect("plain row"))
        .collect()
}

fn plain_dump(conn: &Connection) -> Dump {
    let schema: Vec<SchemaRow> = plain_query(conn, SCHEMA_SQL)
        .into_iter()
        .map(|r| {
            let s = |v: &Value| match v {
                Value::Text(t) => t.clone(),
                other => panic!("expected text, got {other:?}"),
            };
            SchemaRow {
                ty: s(&r[0]),
                name: s(&r[1]),
                tbl: s(&r[2]),
                sql: s(&r[3]),
            }
        })
        .collect();
    let mut rows = BTreeMap::new();
    for obj in schema.iter().filter(|o| o.ty == "table") {
        let cols: Vec<String> = plain_query(conn, &columns_sql(&obj.name))
            .into_iter()
            .map(|r| match &r[0] {
                Value::Text(t) => t.clone(),
                other => panic!("expected text, got {other:?}"),
            })
            .collect();
        let data = plain_query(conn, &rows_sql(&obj.name, &cols));
        rows.insert(obj.name.to_ascii_lowercase(), (cols, data));
    }
    Dump { schema, rows }
}

/// Lowercases SQL outside string literals, drops identifier quotes, and
/// removes whitespace that doesn't separate two words.
fn norm_sql(sql: &str) -> String {
    let mut tokens: Vec<String> = Vec::new();
    let mut chars = sql.trim().trim_end_matches(';').chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\'' => {
                let mut lit = String::from('\'');
                while let Some(d) = chars.next() {
                    lit.push(d);
                    if d == '\'' {
                        if chars.peek() == Some(&'\'') {
                            lit.push(chars.next().unwrap());
                        } else {
                            break;
                        }
                    }
                }
                tokens.push(lit);
            }
            '"' | '[' | '`' => {
                let close = if c == '[' { ']' } else { c };
                let mut ident = String::new();
                for d in chars.by_ref() {
                    if d == close {
                        break;
                    }
                    ident.push(d.to_ascii_lowercase());
                }
                tokens.push(ident);
            }
            c if c.is_whitespace() => tokens.push(" ".to_string()),
            c => tokens.push(c.to_ascii_lowercase().to_string()),
        }
    }
    let joined = tokens.concat();
    let mut out = String::new();
    let mut pending_space = false;
    for c in joined.chars() {
        if c == ' ' {
            pending_space = true;
            continue;
        }
        let prev = out.chars().last();
        let word = |ch: Option<char>| ch.is_some_and(|ch| ch.is_alphanumeric() || ch == '_');
        if pending_space && word(prev) && word(Some(c)) {
            out.push(' ');
        }
        pending_space = false;
        out.push(c);
    }
    out
}

/// What plain SQLite says about each schema object: its normalized SQL and,
/// for tables and indexes, the `table_xinfo`, `index_list`, `index_xinfo`,
/// and `foreign_key_list` pragmas.
fn fingerprint(dump: &Dump) -> BTreeMap<String, String> {
    let conn = plain_from(dump);
    let mut out = BTreeMap::new();
    for obj in &dump.schema {
        let mut fp = norm_sql(&obj.sql);
        let pragma = |out: &mut String, name: &str, arg: &str, skip_first: bool| {
            let mut rows: Vec<String> = plain_query(
                &conn,
                &format!("SELECT * FROM pragma_{name}({})", sql_string(arg)),
            )
            .iter()
            .map(|r| format!("{:?}", &r[usize::from(skip_first)..]))
            .collect();
            rows.sort();
            let _ = write!(out, "\n{name}: {rows:?}");
        };
        match obj.ty.as_str() {
            "table" => {
                pragma(&mut fp, "table_xinfo", &obj.name, false);
                pragma(&mut fp, "foreign_key_list", &obj.name, false);
                pragma(&mut fp, "index_list", &obj.name, true);
                for idx in plain_query(
                    &conn,
                    &format!(
                        "SELECT name FROM pragma_index_list({})",
                        sql_string(&obj.name)
                    ),
                ) {
                    if let Value::Text(idx) = &idx[0] {
                        pragma(&mut fp, "index_xinfo", idx, false);
                    }
                }
            }
            "index" => pragma(&mut fp, "index_xinfo", &obj.name, false),
            _ => {}
        }
        out.insert(format!("{} {}", obj.ty, obj.name.to_ascii_lowercase()), fp);
    }
    out
}

fn foreign_key_violations(conn: &Connection) -> BTreeSet<String> {
    plain_query(conn, "PRAGMA foreign_key_check")
        .iter()
        .map(|r| format!("{r:?}"))
        .collect()
}

/// Replays the source change on a plain copy of `target`, then creates the
/// objects that `target` added since the fork if the replay dropped them,
/// and drops the ones `target` dropped if the replay made them again
/// unchanged. Returns the reason when plain SQLite refuses any step or the result
/// has a foreign key violation that `target` didn't.
fn plain_expected(
    base: &Dump,
    source: &Dump,
    target: &Dump,
    source_sql: &str,
    replay: bool,
) -> Result<Dump, String> {
    let conn = plain_from(target);
    let before = foreign_key_violations(&conn);
    if replay {
        conn.execute_batch(source_sql)
            .map_err(|e| format!("replaying the source change: {e}"))?;
    }
    let now = plain_dump(&conn);
    for ty in ["table", "index", "view", "trigger"] {
        for obj in target.schema.iter().filter(|o| o.ty == ty) {
            if !base.has(&obj.ty, &obj.name) && !now.has(&obj.ty, &obj.name) {
                conn.execute_batch(&obj.sql)
                    .map_err(|e| format!("keeping target's {} {}: {e}", obj.ty, obj.name))?;
            }
        }
    }
    for obj in base.schema.iter().filter(|o| o.ty != "table") {
        let unchanged_on_source =
            source.find(&obj.ty, &obj.name).map(|o| norm_sql(&o.sql)) == Some(norm_sql(&obj.sql));
        if unchanged_on_source && !target.has(&obj.ty, &obj.name) && now.has(&obj.ty, &obj.name) {
            conn.execute_batch(&format!("DROP {} \"{}\";", obj.ty.to_uppercase(), obj.name))
                .map_err(|e| format!("keeping target's drop of {}: {e}", obj.name))?;
        }
    }
    let after = foreign_key_violations(&conn);
    if let Some(v) = after.difference(&before).next() {
        return Err(format!("new foreign key violation {v}"));
    }
    Ok(plain_dump(&conn))
}

fn is_live_row_conflict(reason: &str) -> bool {
    reason.starts_with("live rows") || reason.starts_with("cannot add NOT NULL")
}

struct Case {
    source: usize,
    target: usize,
    base: Base,
    live: Live,
    mode: BranchMode,
    chunk_rows: usize,
}

/// Runs one case and returns every way the engine disagreed with plain
/// SQLite, or `None` when the case can't be set up.
fn run_case(case: &Case) -> Option<Vec<String>> {
    let sources = source_changes();
    let targets = target_changes();
    let src = &sources[case.source];
    let tgt = &targets[case.target];
    let src_change = (src.make)(case.base);
    let tgt_change = if tgt.same_as_source {
        Change {
            sql: src_change.sql.clone(),
            touches: Vec::new(),
        }
    } else {
        (tgt.make)(case.base)
    };
    let mut problems = Vec::new();

    let mut eng = Engine::new();
    eng.exec("main", &case.base.ddl()).expect("base schema");
    eng.exec("main", BASE_ROWS).expect("base rows");
    let base = eng.dump("main");
    let mode = if src.needs_empty_branch {
        BranchMode::SchemaOnly
    } else {
        case.mode
    };
    eng.fork(mode);
    if !src_change.sql.is_empty() {
        if let Err(e) = eng.exec("feat", &src_change.sql) {
            return Some(vec![format!("source change failed on feat: {e}")]);
        }
    }
    eng.exec("main", case.live.sql()).expect("live rows");
    if !tgt_change.sql.is_empty() {
        if let Err(e) = eng.exec("main", &tgt_change.sql) {
            // Live rows can make the source change itself fail on `main`.
            assert!(tgt.same_as_source, "target change failed: {e}");
            return None;
        }
    }
    let source = eng.dump("feat");
    let target = eng.dump("main");

    let diff = match eng.diff() {
        Ok(rows) => rows,
        Err(e) => return Some(vec![format!("ltx_deploy_diff failed: {e}")]),
    };
    let expected = plain_expected(
        &base,
        &source,
        &target,
        &src_change.sql,
        !tgt.same_as_source,
    );

    let src_touch: BTreeSet<&str> = src_change.touches.iter().copied().collect();
    let tgt_touch: BTreeSet<&str> = tgt_change.touches.iter().copied().collect();
    let divergent: Vec<&str> = src_touch
        .intersection(&tgt_touch)
        .copied()
        .filter(|name| {
            let s = source.find_any(name).map(|o| norm_sql(&o.sql));
            let t = target.find_any(name).map(|o| norm_sql(&o.sql));
            s != t
        })
        .collect();

    let conflicts: Vec<(&str, &str)> = diff
        .iter()
        .filter_map(|r| {
            r.conflict_reason
                .as_deref()
                .map(|why| (r.object_name.as_str(), why))
        })
        .collect();
    for (object, why) in &conflicts {
        if is_live_row_conflict(why) {
            if expected.is_ok() {
                problems.push(format!(
                    "reported conflict on {object} ({why}), but plain SQLite applies the change"
                ));
            }
        } else if why.starts_with("divergent DDL") {
            if !divergent.iter().any(|d| d.eq_ignore_ascii_case(object)) {
                problems.push(format!(
                    "reported divergent DDL on {object}, but only one side changed it"
                ));
            }
        } else if why.starts_with("target created dependent objects") {
            let dropped = src_touch
                .iter()
                .any(|t| t.eq_ignore_ascii_case(object) && !source.has("table", object));
            let added = target
                .schema
                .iter()
                .any(|o| o.tbl.eq_ignore_ascii_case(object) && !base.has(&o.ty, &o.name));
            if !(dropped && added) {
                problems.push(format!("reported {why}, but that didn't happen"));
            }
        } else {
            problems.push(format!("unexpected conflict on {object}: {why}"));
        }
    }
    if !divergent.is_empty() && conflicts.is_empty() {
        problems.push(format!(
            "both sides changed {divergent:?} differently, but no conflict was reported"
        ));
    }

    let deployed = eng.deploy(case.chunk_rows);
    let after = eng.dump("main");
    match (&deployed, conflicts.is_empty(), &expected) {
        (Ok(()), false, _) => problems.push("deploy succeeded despite a reported conflict".into()),
        (Ok(()), true, Err(why)) => problems.push(format!(
            "deploy succeeded, but plain SQLite refuses the change: {why}"
        )),
        (Ok(()), true, Ok(want)) => {
            let got_fp = fingerprint(&after);
            let want_fp = fingerprint(want);
            if got_fp != want_fp {
                problems.push(format!(
                    "schema after deploy differs from plain SQLite:\n{}",
                    fp_diff(&got_fp, &want_fp)
                ));
            }
            if after.rows != want.rows {
                problems.push(format!(
                    "rows after deploy differ from plain SQLite:\n got {:?}\nwant {:?}",
                    after.rows, want.rows
                ));
            }
            if tgt_change.sql.is_empty() {
                let src_fp = fingerprint(&source);
                if got_fp != src_fp {
                    problems.push(format!(
                        "schema after deploy differs from source:\n{}",
                        fp_diff(&got_fp, &src_fp)
                    ));
                }
            }
            match eng.exec("main", "PRAGMA integrity_check") {
                Ok(qr) if qr.rows == vec![vec![SqlValue::Text("ok".into())]] => {}
                other => problems.push(format!("integrity_check after deploy: {other:?}")),
            }
        }
        (Err(e), _, Ok(_)) if conflicts.is_empty() => problems.push(format!(
            "deploy failed, but plain SQLite applies the change: {e}"
        )),
        (Err(e), _, _) => {
            if !matches!(e, EngineError::SchemaConflict(_)) && !conflicts.is_empty() {
                problems.push(format!("deploy with a reported conflict failed with {e}"));
            }
            if after != target {
                problems.push(format!(
                    "failed deploy ({e}) changed main:\n before {:?}\n after {:?}",
                    target.schema, after.schema
                ));
            }
        }
    }
    Some(problems)
}

fn fp_diff(got: &BTreeMap<String, String>, want: &BTreeMap<String, String>) -> String {
    let mut out = String::new();
    let keys: BTreeSet<&String> = got.keys().chain(want.keys()).collect();
    for k in keys {
        if got.get(k) != want.get(k) {
            let _ = writeln!(
                out,
                "  {k}:\n    got  {:?}\n    want {:?}",
                got.get(k),
                want.get(k)
            );
        }
    }
    out
}

fn cases() -> Vec<Case> {
    let n_src = source_changes().len();
    let n_tgt = target_changes().len();
    let lives = [Live::Clean, Live::Violating, Live::Orphan];
    let mut out = Vec::new();
    for source in 0..n_src {
        for target in 0..n_tgt {
            let i = source * n_tgt + target;
            out.push(Case {
                source,
                target,
                base: BASES[(source + 3 * target) % BASES.len()],
                live: lives[(source + target) % lives.len()],
                mode: if i.is_multiple_of(2) {
                    BranchMode::Cow
                } else {
                    BranchMode::SchemaOnly
                },
                chunk_rows: 1 + i % 4,
            });
        }
        // Every source change against every kind of live row, with no
        // target change.
        for (k, live) in lives.iter().enumerate() {
            if (source + k) % lives.len() != 0 {
                out.push(Case {
                    source,
                    target: 0,
                    base: BASES[(source + k) % BASES.len()],
                    live: *live,
                    mode: BranchMode::Cow,
                    chunk_rows: 2,
                });
            }
        }
    }
    out
}

#[test]
fn deploys_match_plain_sqlite() {
    let sources = source_changes();
    let targets = target_changes();
    let all = cases();
    assert!(all.len() >= 200, "only {} cases", all.len());
    let mut failures = Vec::new();
    let mut ran = 0;
    for case in &all {
        let Some(problems) = run_case(case) else {
            continue;
        };
        ran += 1;
        for problem in problems {
            failures.push(format!(
                "source {} / target {} / {:?} / {:?} / {:?}: {problem}",
                sources[case.source].name,
                targets[case.target].name,
                case.base,
                case.live,
                case.mode,
            ));
        }
    }
    assert!(ran >= 200, "only {ran} cases ran");
    assert!(
        failures.is_empty(),
        "{} problems in {ran} cases:\n{}",
        failures.len(),
        failures.join("\n\n")
    );
}
