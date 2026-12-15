//! End-to-end tests that load the compiled `libltx_vfs` shared library into
//! stock `sqlite3` (and Python's `sqlite3`) via `.load` / `load_extension`.

#![cfg(all(feature = "cloud", not(target_arch = "wasm32")))]

use ltx_vfs::engine::LtxDatabase;
use ltx_vfs::engine::SqlValue;
use ltx_vfs::sequencer::NodeConfig;
use ltx_vfs::store::poll_immediate;
use ltx_vfs::store::FsObjectStore;
use ltx_vfs::store::SyncAsAsyncStore;
use ltx_vfs::store::SyncObjectStore;
use std::path::Path;
use std::path::PathBuf;
use std::process::Command;
use std::sync::Arc;
use std::sync::OnceLock;
use std::time::SystemTime;
use std::time::UNIX_EPOCH;

fn ext_filename() -> &'static str {
    if cfg!(target_os = "macos") {
        "libltx_vfs.dylib"
    } else if cfg!(target_os = "windows") {
        "ltx_vfs.dll"
    } else {
        "libltx_vfs.so"
    }
}

/// Builds the `cdylib` for this crate and returns its path without the file
/// extension (matching how `.load` and `load_extension` accept it).
fn extension_path() -> &'static Path {
    static EXT: OnceLock<PathBuf> = OnceLock::new();
    EXT.get_or_init(|| {
        if let Ok(path) = std::env::var("LTX_VFS_EXTENSION") {
            return PathBuf::from(path);
        }
        let mut cmd = Command::new(env!("CARGO"));
        cmd.current_dir(env!("CARGO_MANIFEST_DIR")).args([
            "build",
            "--locked",
            "--lib",
            "--message-format=json",
        ]);
        if !cfg!(debug_assertions) {
            cmd.arg("--release");
        }
        let out = cmd.output().expect("spawn cargo build --lib");
        assert!(
            out.status.success(),
            "cargo build --lib failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let dylib = String::from_utf8_lossy(&out.stdout)
            .lines()
            .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
            .filter(|v| v["reason"] == "compiler-artifact")
            .filter_map(|v| v["filenames"].as_array().cloned())
            .flatten()
            .filter_map(|f| f.as_str().map(PathBuf::from))
            .find(|p| p.file_name().is_some_and(|n| n == ext_filename()))
            .expect("cargo build --lib produced no cdylib artifact");
        assert!(dylib.exists(), "missing built extension at {dylib:?}");
        dylib.with_extension("")
    })
}

fn run_sqlite3(ext: &Path, env: &[(&str, &str)], cmds: &[&str], sql: &str) -> String {
    let mut cmd = Command::new("sqlite3");
    cmd.arg(":memory:")
        .arg("-bail")
        .arg("-cmd")
        .arg(format!(".load {}", ext.display()));
    for c in cmds {
        cmd.arg("-cmd").arg(c);
    }
    cmd.arg(sql);
    for (k, v) in env {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("spawn sqlite3");
    assert!(
        out.status.success(),
        "sqlite3 failed ({:?}):\nstdout: {}\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn has_command(name: &str) -> bool {
    Command::new(name)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

#[test]
fn stock_sqlite3_loads_extension_writes_branches_and_deploys() {
    if !has_command("sqlite3") {
        return;
    }
    let ext = extension_path();
    let dir = tempfile::tempdir().unwrap();
    let bucket = dir.path().to_str().unwrap();
    let open_uri = format!(".open 'file:app.db?vfs=ltx&bucket={bucket}'");

    // First process creates the schema and inserts a row.
    run_sqlite3(
        ext,
        &[],
        &[&open_uri],
        "CREATE TABLE notes(id INTEGER PRIMARY KEY, body TEXT);
         INSERT INTO notes(body) VALUES ('first');",
    );

    // Second process writes immediately (verifying lease release on close) and
    // reads the persisted row via `LTX_BUCKET` rather than `bucket=`.
    let out = run_sqlite3(
        ext,
        &[("LTX_BUCKET", bucket)],
        &[".open 'file:app.db?vfs=ltx'"],
        "INSERT INTO notes(body) VALUES ('second');
         SELECT id, body FROM notes ORDER BY id;",
    );
    assert_eq!(out.trim(), "1|first\n2|second");

    // Branch, run both a Category A (ADD COLUMN) and Category B (table rewrite
    // adding a CHECK constraint) migration, inspect the diff, and deploy onto main.
    let out = run_sqlite3(
        ext,
        &[],
        &[&open_uri],
        "SELECT ltx_create_branch('feat', 'main');
         PRAGMA ltx_branch = 'feat';
         CREATE TABLE notes_new(id INTEGER PRIMARY KEY, body TEXT CHECK(length(body) > 0), tag TEXT NOT NULL DEFAULT 'ok');
         INSERT INTO notes_new(id, body) SELECT id, body FROM notes;
         DROP TABLE notes;
         ALTER TABLE notes_new RENAME TO notes;
         SELECT object_name, requires_table_copy FROM ltx_deploy_diff('feat', 'main');
         SELECT ltx_deploy_branch('feat', 'main');
         PRAGMA ltx_branch = 'main';
         SELECT id, body, tag FROM notes ORDER BY id;",
    );
    let lines: Vec<&str> = out.trim().lines().collect();
    assert!(
        lines.contains(&"notes|1"),
        "expected shadow-table copy in deploy diff, got:\n{out}"
    );
    assert_eq!(
        &lines[lines.len() - 2..],
        &["1|first|ok", "2|second|ok"],
        "unexpected rows after deploy:\n{out}"
    );

    // Verify the Rust engine reads the exact same state from the bucket.
    let now_ms = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_millis() as i64;
    let store: Arc<dyn SyncObjectStore> = Arc::new(FsObjectStore::new(dir.path()).unwrap());
    let mut db = LtxDatabase::open_sync(
        "verify-ext.db",
        NodeConfig {
            node_id: "rust-reader".to_string(),
            db_id: "app".to_string(),
            ..NodeConfig::default()
        },
        Arc::clone(&store),
        "main",
        now_ms,
    )
    .unwrap();
    let res = poll_immediate(db.execute_async(
        &SyncAsAsyncStore(&*store),
        Some("main"),
        None,
        "SELECT id, body, tag FROM notes ORDER BY id",
        now_ms,
    ))
    .unwrap();
    assert_eq!(
        res.rows,
        vec![
            vec![
                SqlValue::Integer(1),
                SqlValue::Text("first".into()),
                SqlValue::Text("ok".into()),
            ],
            vec![
                SqlValue::Integer(2),
                SqlValue::Text("second".into()),
                SqlValue::Text("ok".into()),
            ],
        ]
    );
}

#[test]
fn python_sqlite3_loads_extension_permanently_across_connections() {
    if !has_command("python3") {
        return;
    }
    // Some Python builds omit enable_load_extension.
    let probe = Command::new("python3")
        .args([
            "-c",
            "import sqlite3; c = sqlite3.connect(':memory:'); c.enable_load_extension(True)",
        ])
        .output();
    if !probe.is_ok_and(|o| o.status.success()) {
        return;
    }

    let ext = extension_path();
    let dir = tempfile::tempdir().unwrap();
    let script = r#"
import os, sqlite3, sys
ext, bucket = sys.argv[1], sys.argv[2]

boot = sqlite3.connect(":memory:")
boot.enable_load_extension(True)
boot.load_extension(ext)
boot.close()

conn = sqlite3.connect(f"file:app.db?vfs=ltx&bucket={bucket}", uri=True)
conn.execute("CREATE TABLE items(name TEXT)")
conn.execute("INSERT INTO items VALUES ('alpha')")
conn.commit()
conn.execute("SELECT ltx_create_branch('dev', 'main')")
conn.execute("PRAGMA ltx_branch = 'dev'")
conn.execute("INSERT INTO items VALUES ('beta')")
conn.commit()
dev_rows = conn.execute("SELECT name FROM items ORDER BY name").fetchall()
conn.execute("PRAGMA ltx_branch = 'main'")
main_rows = conn.execute("SELECT name FROM items ORDER BY name").fetchall()
conn.close()

assert dev_rows == [("alpha",), ("beta",)], dev_rows
assert main_rows == [("alpha",)], main_rows
print("OK")
"#;
    let out = Command::new("python3")
        .args(["-c", script])
        .arg(ext)
        .arg(dir.path())
        .output()
        .expect("spawn python3");
    assert!(
        out.status.success(),
        "python3 sqlite3 test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "OK");
}
