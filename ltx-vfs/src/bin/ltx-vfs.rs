//! Command-line interface for running SQL queries, CoW branching, online schema
//! deploys, compaction, and GC sweeps against a database in object storage.

use clap::Parser;
use clap::Subcommand;
use ltx_vfs::cloud_store::open_store_from_uri;
use ltx_vfs::engine::BranchMode;
use ltx_vfs::engine::LtxDatabase;
use ltx_vfs::engine::DEFAULT_SHADOW_BACKFILL_CHUNK;
use ltx_vfs::pagemap::encode_metadata;
use ltx_vfs::pagemap::LeaseDoc;
use ltx_vfs::sequencer::read_metadata;
use ltx_vfs::sequencer::NodeConfig;
use ltx_vfs::store::poll_immediate;
use ltx_vfs::store::PutCondition;
use ltx_vfs::store::SyncAsAsyncStore;
use ltx_vfs::store::SyncObjectStore;
use serde::Serialize;
use std::error::Error;
use std::io::Write;
use std::process::ExitCode;
use std::sync::Arc;
use std::time::SystemTime;
use std::time::UNIX_EPOCH;

#[derive(Parser)]
#[command(
    name = "ltx-vfs",
    about = "Query, branch, and deploy a SQLite database in object storage"
)]
struct Cli {
    /// Bucket URI (`gs://bucket[/prefix]`, `s3://bucket[/prefix]`, or
    /// `memory://`) or a directory.
    #[arg(long, default_value = ".ltx-bucket")]
    bucket: String,

    /// Database ID in the bucket.
    #[arg(long, default_value = "app")]
    db: String,

    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Execute one or more SQL statements on a branch.
    Sql {
        #[arg(long, default_value = "main")]
        branch: String,
        sql: String,
    },
    /// Create a CoW or schema-only branch from a parent branch.
    BranchCreate {
        name: String,
        #[arg(long, default_value = "main")]
        parent: String,
        /// `cow` or `schema_only`.
        #[arg(long, default_value = "cow", value_parser = BranchMode::parse)]
        mode: BranchMode,
    },
    /// Delete an unprotected branch.
    BranchDelete { name: String },
    /// Print the 3-way schema diff between source and target branches.
    DeployDiff {
        source: String,
        #[arg(long, default_value = "main")]
        target: String,
    },
    /// Promote schema changes from source onto target without losing target rows.
    Deploy {
        source: String,
        #[arg(long, default_value = "main")]
        target: String,
    },
    /// Remove the shadow tables and sync triggers that a failed deploy left on target.
    DeployCleanup {
        #[arg(default_value = "main")]
        target: String,
    },
    /// Fast-forward target to source when target has no diverged commits.
    FastForward {
        source: String,
        #[arg(long, default_value = "main")]
        target: String,
    },
    /// Revert target to its pre-deploy manifest snapshot.
    Revert {
        #[arg(default_value = "main")]
        target: String,
    },
    /// Compact L0/L1 LTX segments on a branch.
    Compact {
        #[arg(long, default_value = "main")]
        branch: String,
    },
    /// Run reference-pinned mark-and-sweep garbage collection across branches.
    Gc {
        #[arg(long, default_value_t = 600_000)]
        grace_ms: i64,
    },
}

fn print_json(out: &mut dyn Write, value: &impl Serialize) -> Result<(), Box<dyn Error>> {
    serde_json::to_writer_pretty(&mut *out, value)?;
    writeln!(out)?;
    Ok(())
}

/// Expires the writer leases that `node_id` holds in database `db`. Each
/// command runs as a new node, so without this the next command can't write
/// until the lease's TTL passes.
fn release_leases(
    store: &dyn SyncObjectStore,
    db: &str,
    node_id: &str,
    now_ms: i64,
) -> Result<(), Box<dyn Error>> {
    let adapter = SyncAsAsyncStore(store);
    for object in store.list_prefix(&format!("{db}/leases/"))? {
        let Some((mut lease, meta)) =
            poll_immediate(read_metadata::<LeaseDoc, _>(&adapter, &object.key))?
        else {
            continue;
        };
        if lease.leader_id != node_id {
            continue;
        }
        lease.expires_at_ms = 0;
        // A failed precondition means another node took the lease, so it is
        // no longer ours to release.
        store.put_conditional(
            &object.key,
            encode_metadata(&lease),
            PutCondition::IfMatch(meta.etag),
            now_ms,
        )?;
    }
    Ok(())
}

fn run(cli: Cli, node_id: String, out: &mut dyn Write) -> Result<(), Box<dyn Error>> {
    let now_ms = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system clock is after 1970")
        .as_millis() as i64;
    let store = open_store_from_uri(&cli.bucket)?;
    let db = cli.db.clone();
    let result = run_command(cli, Arc::clone(&store), node_id.clone(), now_ms, out);
    let released = release_leases(&*store, &db, &node_id, now_ms);
    result?;
    released
}

fn run_command(
    cli: Cli,
    store: Arc<dyn SyncObjectStore>,
    node_id: String,
    now_ms: i64,
    out: &mut dyn Write,
) -> Result<(), Box<dyn Error>> {
    let mut cfg = NodeConfig {
        node_id,
        db_id: cli.db.clone(),
        ..NodeConfig::default()
    };
    if let Command::Gc { grace_ms } = &cli.command {
        cfg.gc_grace_ms = *grace_ms;
    }
    let initial_branch = match &cli.command {
        Command::Sql { branch, .. } | Command::Compact { branch } => branch.as_str(),
        _ => "main",
    };
    let mut db = LtxDatabase::open_sync(
        format!("{}.db", cli.db),
        cfg,
        Arc::clone(&store),
        initial_branch,
        now_ms,
    )?;
    let adapter = SyncAsAsyncStore(&*store);

    match cli.command {
        Command::Sql { sql, .. } => {
            let res = db.execute_sync(&sql, now_ms)?;
            if !res.columns.is_empty() {
                writeln!(out, "{}", res.columns.join("\t"))?;
                for row in &res.rows {
                    let cells: Vec<String> = row.iter().map(ToString::to_string).collect();
                    writeln!(out, "{}", cells.join("\t"))?;
                }
            }
            writeln!(
                out,
                "(branch={}, tip_txid={}, changes={})",
                res.active_branch, res.tip_txid, res.changes
            )?;
        }
        Command::BranchCreate { name, parent, mode } => {
            let bref = poll_immediate(
                db.create_branch_async(&adapter, &name, &parent, mode, None, now_ms),
            )?;
            writeln!(
                out,
                "created branch '{}' from '{}' at txid {} ({})",
                bref.branch, parent, bref.fork_txid, bref.head_manifest
            )?;
        }
        Command::BranchDelete { name } => {
            poll_immediate(db.delete_branch_async(&adapter, &name, now_ms))?;
            writeln!(out, "deleted branch '{name}'")?;
        }
        Command::DeployDiff { source, target } => {
            let rows = poll_immediate(db.deploy_diff_async(&adapter, &source, &target, now_ms))?;
            print_json(out, &rows)?;
        }
        Command::Deploy { source, target } => {
            let summary = poll_immediate(db.deploy_branch_async(
                &adapter,
                &source,
                &target,
                DEFAULT_SHADOW_BACKFILL_CHUNK,
                now_ms,
            ))?;
            print_json(out, &summary)?;
        }
        Command::DeployCleanup { target } => {
            let removed =
                poll_immediate(db.remove_deploy_leftovers_async(&adapter, &target, now_ms))?;
            print_json(out, &removed)?;
        }
        Command::FastForward { source, target } => {
            let tip = poll_immediate(db.fast_forward_async(&adapter, &source, &target, now_ms))?;
            writeln!(
                out,
                "fast-forwarded '{target}' to '{source}' (tip_txid={tip})"
            )?;
        }
        Command::Revert { target } => {
            let tip = poll_immediate(db.revert_deploy_async(&adapter, &target, now_ms))?;
            writeln!(
                out,
                "reverted '{target}' to pre-deploy snapshot (tip_txid={tip})"
            )?;
        }
        Command::Compact { branch } => {
            let compacted =
                poll_immediate(db.compact_branch_async(&adapter, &branch, true, now_ms))?;
            writeln!(out, "compacted '{branch}': {compacted}")?;
        }
        Command::Gc { .. } => {
            print_json(out, &poll_immediate(db.gc_sweep_async(&adapter, now_ms))?)?;
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    let (cli, _ping) = whbiab::parse::<Cli>(env!("CARGO_PKG_VERSION"));
    let node_id = format!("cli-{}", std::process::id());
    match run(cli, node_id, &mut std::io::stdout().lock()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run_as(node_id: &str, bucket: &str, args: &[&str]) -> Result<String, String> {
        let cli = Cli::try_parse_from(["ltx-vfs", "--bucket", bucket].iter().chain(args))
            .map_err(|e| e.to_string())?;
        let mut out = Vec::new();
        run(cli, node_id.to_string(), &mut out).map_err(|e| e.to_string())?;
        Ok(String::from_utf8(out).unwrap())
    }

    fn run_args(bucket: &str, args: &[&str]) -> Result<String, String> {
        run_as("cli-test", bucket, args)
    }

    #[test]
    fn commands_print_results() {
        let dir = tempfile::tempdir().unwrap();
        let bucket = dir.path().to_str().unwrap();
        let sql = |s: &str| run_args(bucket, &["sql", s]).unwrap();
        sql("CREATE TABLE t (x INTEGER)");
        assert_eq!(
            sql("INSERT INTO t VALUES (1), (2); SELECT x, x * 2 AS y FROM t"),
            "x\ty\n1\t2\n2\t4\n(branch=main, tip_txid=2, changes=2)\n"
        );
        let created = run_args(bucket, &["branch-create", "dev", "--mode", "schema_only"]).unwrap();
        assert!(
            created.starts_with("created branch 'dev' from 'main'"),
            "{created}"
        );
        let diff: serde_json::Value =
            serde_json::from_str(&run_args(bucket, &["deploy-diff", "dev"]).unwrap()).unwrap();
        assert!(diff.is_array());
        let err = run_args(bucket, &["branch-create", "x", "--mode", "deep"]).unwrap_err();
        assert!(err.contains("unsupported branch mode 'deep'"), "{err}");
    }

    #[test]
    fn a_command_can_write_right_after_another_process_wrote() {
        let dir = tempfile::tempdir().unwrap();
        let bucket = dir.path().to_str().unwrap();
        run_as("cli-1", bucket, &["sql", "CREATE TABLE t (x INTEGER)"]).unwrap();
        run_as("cli-2", bucket, &["sql", "INSERT INTO t VALUES (1)"]).unwrap();
        run_as("cli-3", bucket, &["--db", "other", "sql", "SELECT 1"]).unwrap();
        let out = run_as("cli-4", bucket, &["sql", "SELECT count(*) FROM t"]).unwrap();
        assert!(out.starts_with("count(*)\n1\n"), "{out}");
    }
}
