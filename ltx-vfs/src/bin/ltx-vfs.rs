//! Command-line interface for running SQL queries, CoW branching, online schema
//! deploys, compaction, and GC sweeps against a database in object storage.

use clap::Parser;
use clap::Subcommand;
use ltx_vfs::cloud_store::open_store_from_uri;
use ltx_vfs::engine::BranchMode;
use ltx_vfs::engine::LtxDatabase;
use ltx_vfs::engine::DEFAULT_SHADOW_BACKFILL_CHUNK;
use ltx_vfs::sequencer::NodeConfig;
use ltx_vfs::store::poll_immediate;
use ltx_vfs::store::SyncAsAsyncStore;
use std::process::ExitCode;
use std::sync::Arc;
use std::time::SystemTime;
use std::time::UNIX_EPOCH;

#[derive(Parser)]
#[command(
    name = "ltx-vfs",
    about = "Object-storage-backed SQLite VFS CLI with CoW branching and online schema deploys"
)]
struct Cli {
    /// Object-storage bucket URI (`gs://bucket[/prefix]`, `s3://bucket[/prefix]`,
    /// `memory://`) or local directory path.
    #[arg(long, default_value = ".ltx-bucket")]
    bucket: String,

    /// Database tenant prefix inside the bucket.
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
        #[arg(long, default_value = "cow")]
        mode: String,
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

fn wall_now_ms() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as i64)
        .unwrap_or(1_700_000_000_000)
}

fn run(cli: Cli) -> Result<(), String> {
    let now_ms = wall_now_ms();
    let store = open_store_from_uri(&cli.bucket).map_err(|e| e.to_string())?;
    let mut cfg = NodeConfig {
        node_id: format!("cli-{}", std::process::id()),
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
    )
    .map_err(|e| e.to_string())?;
    let adapter = SyncAsAsyncStore(&*store);

    match cli.command {
        Command::Sql { sql, .. } => {
            let res = db.execute_sync(&sql, now_ms).map_err(|e| e.to_string())?;
            if !res.columns.is_empty() {
                println!("{}", res.columns.join("\t"));
                for row in &res.rows {
                    let formatted: Vec<String> = row.iter().map(ToString::to_string).collect();
                    println!("{}", formatted.join("\t"));
                }
            }
            println!(
                "(branch={}, tip_txid={}, changes={})",
                res.active_branch, res.tip_txid, res.changes
            );
        }
        Command::BranchCreate { name, parent, mode } => {
            let parsed_mode = BranchMode::parse(&mode)?;
            let bref = poll_immediate(db.create_branch_async(
                &adapter,
                &name,
                &parent,
                parsed_mode,
                None,
                now_ms,
            ))
            .map_err(|e| e.to_string())?;
            println!(
                "created branch '{}' from '{}' at txid {} ({})",
                bref.branch, parent, bref.fork_txid, bref.head_manifest
            );
        }
        Command::BranchDelete { name } => {
            poll_immediate(db.delete_branch_async(&adapter, &name, now_ms))
                .map_err(|e| e.to_string())?;
            println!("deleted branch '{name}'");
        }
        Command::DeployDiff { source, target } => {
            let rows = poll_immediate(db.deploy_diff_async(&adapter, &source, &target, now_ms))
                .map_err(|e| e.to_string())?;
            println!(
                "{}",
                serde_json::to_string_pretty(&rows).map_err(|e| e.to_string())?
            );
        }
        Command::Deploy { source, target } => {
            let out = poll_immediate(db.deploy_branch_async(
                &adapter,
                &source,
                &target,
                DEFAULT_SHADOW_BACKFILL_CHUNK,
                now_ms,
            ))
            .map_err(|e| e.to_string())?;
            println!(
                "{}",
                serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
            );
        }
        Command::DeployCleanup { target } => {
            let removed =
                poll_immediate(db.remove_deploy_leftovers_async(&adapter, &target, now_ms))
                    .map_err(|e| e.to_string())?;
            println!(
                "{}",
                serde_json::to_string_pretty(&removed).map_err(|e| e.to_string())?
            );
        }
        Command::FastForward { source, target } => {
            let tip = poll_immediate(db.fast_forward_async(&adapter, &source, &target, now_ms))
                .map_err(|e| e.to_string())?;
            println!("fast-forwarded '{target}' to '{source}' (tip_txid={tip})");
        }
        Command::Revert { target } => {
            let tip = poll_immediate(db.revert_deploy_async(&adapter, &target, now_ms))
                .map_err(|e| e.to_string())?;
            println!("reverted '{target}' to pre-deploy snapshot (tip_txid={tip})");
        }
        Command::Compact { branch } => {
            let did = poll_immediate(db.compact_branch_async(&adapter, &branch, true, now_ms))
                .map_err(|e| e.to_string())?;
            println!("compacted '{branch}': {did}");
        }
        Command::Gc { .. } => {
            let report =
                poll_immediate(db.gc_sweep_async(&adapter, now_ms)).map_err(|e| e.to_string())?;
            println!(
                "{}",
                serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
            );
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    let (cli, _ping) = whbiab::parse::<Cli>(env!("CARGO_PKG_VERSION"));
    match run(cli) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::FAILURE
        }
    }
}
