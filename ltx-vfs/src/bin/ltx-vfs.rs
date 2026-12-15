//! Command-line interface for running SQL queries, CoW branching, online schema
//! deploys, compaction, GC sweeps, and deterministic I/O benchmarks against an
//! object-storage bucket directory.

use clap::Parser;
use clap::Subcommand;
use ltx_vfs::cloud_store::open_store_from_uri;
use ltx_vfs::engine::BranchMode;
use ltx_vfs::engine::LtxDatabase;
use ltx_vfs::engine::DEFAULT_GROUP_COMMIT_MAX_BYTES;
use ltx_vfs::engine::DEFAULT_SHADOW_BACKFILL_CHUNK;
use ltx_vfs::sequencer::NodeConfig;
use ltx_vfs::store::poll_immediate;
use ltx_vfs::store::MemObjectStore;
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
    /// Run deterministic I/O amplification, group-commit coalescing, and cold-lookup benchmarks.
    Bench {
        #[arg(long, default_value_t = 200)]
        txs: usize,
        #[arg(long, default_value_t = 50)]
        batch_size: usize,
    },
}

fn wall_now_ms() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as i64)
        .unwrap_or(1_700_000_000_000)
}

fn run(cli: Cli) -> Result<(), String> {
    if let Command::Bench { txs, batch_size } = cli.command {
        return run_bench(txs, batch_size);
    }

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
        Command::Bench { .. } => unreachable!(),
    }
    Ok(())
}

fn run_bench(txs: usize, batch_size: usize) -> Result<(), String> {
    let store = Arc::new(MemObjectStore::new());
    let adapter = SyncAsAsyncStore(&*store);
    let writer_cfg = NodeConfig {
        node_id: "bench-leader".to_string(),
        db_id: "bench".to_string(),
        ..NodeConfig::default()
    };
    let mut writer = LtxDatabase::new_sans_io("bench.db", writer_cfg, 1_000);
    poll_immediate(writer.execute_async(
        &adapter,
        Some("main"),
        None,
        "CREATE TABLE kv (k INTEGER PRIMARY KEY, v TEXT NOT NULL); CREATE INDEX idx_kv_v ON kv(v);",
        1_000,
    ))
    .map_err(|e| e.to_string())?;

    let (_, puts_before) = store.op_counts();
    let chunk = batch_size.max(1);
    let mut id = 1usize;
    while id <= txs {
        let end = (id + chunk - 1).min(txs);
        let stmts: Vec<String> = (id..=end)
            .map(|k| format!("INSERT INTO kv(k, v) VALUES ({k}, 'payload-{k:06}')"))
            .collect();
        poll_immediate(writer.execute_group_commit_async(
            &adapter,
            "main",
            &stmts,
            DEFAULT_GROUP_COMMIT_MAX_BYTES,
            1_100,
        ))
        .map_err(|e| e.to_string())?;
        id = end + 1;
    }
    let (_, puts_after) = store.op_counts();
    let w_metrics = writer.metrics();

    // Cold follower point lookup benchmark.
    let (gets_before, _) = store.op_counts();
    let reader_cfg = NodeConfig {
        node_id: "bench-cold-reader".to_string(),
        db_id: "bench".to_string(),
        ..NodeConfig::default()
    };
    let mut cold_reader = LtxDatabase::new_sans_io("bench-reader.db", reader_cfg, 1_200);
    let target_key = (txs / 2).max(1);
    let qr = poll_immediate(cold_reader.execute_async(
        &adapter,
        Some("main"),
        None,
        &format!("SELECT v FROM kv WHERE k = {target_key};"),
        1_200,
    ))
    .map_err(|e| e.to_string())?;
    assert_eq!(qr.rows.len(), 1);
    let (gets_after_cold, _) = store.op_counts();

    // Warm Tier 1 zero-copy read pass.
    for k in 1..=txs.min(50) {
        poll_immediate(cold_reader.execute_async(
            &adapter,
            Some("main"),
            None,
            &format!("SELECT v FROM kv WHERE k = {k};"),
            1_200,
        ))
        .map_err(|e| e.to_string())?;
    }
    let r_metrics = cold_reader.metrics();

    println!(
        "group_commit: txs={txs} batch_size={chunk} object_puts={} coalesce_savings={:.1}%",
        puts_after - puts_before,
        w_metrics.batch_coalesce_savings_ratio() * 100.0
    );
    println!(
        "cold_point_lookup: object_gets={} origin_range_reads={} warm_xfetch_zero_copy={:.1}%",
        gets_after_cold - gets_before,
        r_metrics.vfs_reads_t3_origin,
        r_metrics.xfetch_zero_copy_ratio() * 100.0
    );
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
