//! `ltx-vfs` deterministic Wasm VM test harness powered by `uatu`.

pub mod protocol;
pub mod target;

use uatu::vm::DetEngine;

/// Path to the compiled `ltx-vfs` guest `.wasm` (produced by `build.rs`).
pub const GUEST_WASM_PATH: &str = env!("LTX_VFS_GUEST_WASM");

pub fn load_engine() -> Result<DetEngine, String> {
    DetEngine::from_wasm_file(GUEST_WASM_PATH)
}

#[cfg(test)]
mod tests {
    use crate::load_engine;
    use crate::target::LtxVfsTarget;
    use crate::target::WRITE_COMMITS_AFTER_QUIET;
    use uatu::explorer::explore;
    use uatu::explorer::ExploreConfig;
    use uatu::sim::SimConfig;
    use uatu::sim::Universe;
    use uatu::sim::OP_COMPLETES;

    #[test]
    fn deterministic_same_seed_produces_identical_trace_and_state() {
        let engine = load_engine().expect("build/load ltx-vfs guest wasm");
        assert!(
            engine.num_cov_sites > 1_000,
            "expected instrumented sqlite3.c + ltx-vfs coverage sites, got {}",
            engine.num_cov_sites
        );

        let run = |seed: u64| {
            let mut u = Universe::new(
                engine.clone(),
                LtxVfsTarget::default(),
                seed,
                SimConfig::request_scoped(3),
            )
            .expect("universe");
            for _ in 0..80 {
                u.tick().expect("tick");
            }
            (u.state_fingerprint(), u.trace)
        };

        let (fp1, trace1) = run(0x517e_1001);
        let (fp2, trace2) = run(0x517e_1001);
        let (fp3, _) = run(0x517e_1002);

        assert_eq!(fp1, fp2, "same seed must yield identical state fingerprint");
        assert_eq!(trace1, trace2, "same seed must yield identical event trace");
        assert_ne!(fp1, fp3, "different seeds must explore distinct states");
    }

    #[test]
    fn snapshot_fork_and_replay_reproduce_identically() {
        let engine = load_engine().expect("build/load ltx-vfs guest wasm");
        let mut root = Universe::new(
            engine.clone(),
            LtxVfsTarget::default(),
            42,
            SimConfig::request_scoped(3),
        )
        .expect("universe");
        for _ in 0..30 {
            root.tick().expect("root tick");
        }
        let snap = root.snapshot();

        let mut branch_a = Universe::fork_from(engine.clone(), &snap, 101).expect("fork A");
        let mut branch_b = Universe::fork_from(engine.clone(), &snap, 202).expect("fork B");
        for _ in 0..35 {
            branch_a.tick().expect("branch_a tick");
            branch_b.tick().expect("branch_b tick");
        }

        let recipe_a = branch_a.recipe();
        let replayed = Universe::replay(engine.clone(), LtxVfsTarget::default(), &recipe_a)
            .expect("replay branch A");

        assert_eq!(
            branch_a.state_fingerprint(),
            replayed.state_fingerprint(),
            "replay must match forked timeline state"
        );
        assert_eq!(
            branch_a.trace, replayed.trace,
            "replay must match forked timeline trace"
        );
        assert_ne!(branch_a.trace, branch_b.trace);
    }

    #[test]
    fn multiverse_explorer_verifies_linearizability_integrity_branching_and_fencing() {
        let engine = load_engine().expect("build/load ltx-vfs guest wasm");
        let cfg = ExploreConfig {
            root_seed: 7,
            branches: 12,
            steps_per_branch: 90,
            max_corpus: 16,
            sim: SimConfig::request_scoped(3),
            quiet_ticks: 18,
            max_drain_ticks: 2_000,
            stop_on_first_violation: false,
        };
        let report = explore(&engine, &LtxVfsTarget::default(), &cfg).expect("explore");

        assert!(
            report.findings.is_empty(),
            "expected zero invariant violations, got {:?}",
            report.findings
        );
        assert!(
            report.unique_edges_hit > 500,
            "expected deep Wasm edge coverage across sqlite3.c + ltx-vfs, got {}",
            report.unique_edges_hit
        );
        assert!(
            *report.ledger.sometimes.get("write_committed").unwrap_or(&0) > 0,
            "expected committed group writes"
        );
        assert!(
            *report
                .ledger
                .sometimes
                .get("xfetch_zero_copy_hit")
                .unwrap_or(&0)
                > 0,
            "expected zero-copy xFetch hits inside Wasm guest"
        );
        let quiet_writes = &report.ledger.eventually[WRITE_COMMITS_AFTER_QUIET];
        assert_eq!(quiet_writes.opened, cfg.branches as u64);
        assert_eq!(quiet_writes.discharged, cfg.branches as u64);
        let ops = &report.ledger.eventually[OP_COMPLETES];
        assert!(ops.discharged > 0);
        assert_eq!(ops.inconclusive, 0);
    }
}
