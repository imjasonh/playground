//! `ltx-vfs` deterministic Wasm VM test harness powered by `uatu`.

pub mod protocol;
pub mod soak;
pub mod soak_run;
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
    use crate::soak::soak_r2_faults;
    use crate::soak::soak_sim_config;
    use crate::soak::SoakConfig;
    use crate::target::LtxVfsTarget;
    use crate::target::WRITE_COMMITS_AFTER_QUIET;
    use uatu::explorer::explore;
    use uatu::explorer::ExploreConfig;
    use uatu::sim::SimConfig;
    use uatu::sim::Universe;
    use uatu::sim::OP_COMPLETES;
    use uatu::target::VmFaultConfig;
    use uatu_cf::R2FaultConfig;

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
            branches: 24,
            steps_per_branch: 150,
            max_corpus: 24,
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
        for property in [
            "request_ends_outside_transaction",
            "request_leaves_no_attached_databases",
            "request_leaves_no_temp_objects",
            "request_leaves_pragmas_unchanged",
            "request_read_matches_linearizable_snapshot",
            "acked_request_durable_in_r2",
            "keyed_request_applies_at_most_once",
        ] {
            assert!(
                report.ledger.always.get(property).is_some_and(|c| c.0 > 0),
                "expected client requests to check {property}"
            );
        }
        for point in [
            "request_committed_changes",
            "request_rolled_back_open_transaction",
            "request_failed",
        ] {
            assert!(
                *report.ledger.sometimes.get(point).unwrap_or(&0) > 0,
                "expected client requests to reach {point}"
            );
        }
        let quiet_writes = &report.ledger.eventually[WRITE_COMMITS_AFTER_QUIET];
        assert_eq!(quiet_writes.opened, cfg.branches as u64);
        assert_eq!(quiet_writes.discharged, cfg.branches as u64);
        let ops = &report.ledger.eventually[OP_COMPLETES];
        assert!(ops.discharged > 0);
        assert_eq!(ops.inconclusive, 0);
    }

    /// Walks feature branches through DDL and deploys onto `main`, some of which a `UNIQUE`
    /// column refuses, and checks what each deploy leaves behind.
    #[test]
    fn deploys_keep_rows_and_leave_no_shadow_objects() {
        let engine = load_engine().expect("build/load ltx-vfs guest wasm");
        let cfg = ExploreConfig {
            root_seed: 11,
            branches: 32,
            steps_per_branch: 200,
            max_corpus: 24,
            sim: SimConfig::request_scoped(3).with_faults(VmFaultConfig::none()),
            quiet_ticks: 18,
            max_drain_ticks: 2_000,
            stop_on_first_violation: false,
        };
        let target = LtxVfsTarget::deploy_focused(R2FaultConfig::none());
        let report = explore(&engine, &target, &cfg).expect("explore");

        assert!(
            report.findings.is_empty(),
            "expected zero invariant violations, got {:?}",
            report.findings
        );
        for property in [
            "deploy_commit_preserves_rows",
            "deploy_leaves_no_shadow_objects",
            "failed_deploy_leaves_no_shadow_objects",
            "failed_deploy_restores_schema",
        ] {
            assert!(
                report.ledger.always.get(property).is_some_and(|c| c.0 > 0),
                "expected deploys to check {property}"
            );
        }
        for point in [
            "deploy_completed",
            "deploy_shadow_objects_checked",
            "deploy_refused_by_unique_constraint",
            "failed_deploy_cleanup_checked",
        ] {
            assert!(
                *report.ledger.sometimes.get(point).unwrap_or(&0) > 0,
                "expected deploys to reach {point}"
            );
        }
    }

    /// Sends keyed requests to `main` while instances crash, and sends recent keys again, as a
    /// client whose response was lost does, sometimes while the first request is in flight.
    /// Every committed head must show each keyed row applied once, and a retry must get the
    /// first request's transaction ID.
    #[test]
    fn a_retried_keyed_request_applies_once() {
        let engine = load_engine().expect("build/load ltx-vfs guest wasm");
        let cfg = ExploreConfig {
            root_seed: 13,
            branches: 12,
            steps_per_branch: 120,
            max_corpus: 16,
            sim: SimConfig::request_scoped(3),
            quiet_ticks: 18,
            max_drain_ticks: 2_000,
            stop_on_first_violation: false,
        };
        let target = LtxVfsTarget::keyed_focused(R2FaultConfig::none());
        let report = explore(&engine, &target, &cfg).expect("explore");

        assert!(
            report.findings.is_empty(),
            "expected zero invariant violations, got {:?}",
            report.findings
        );
        for property in [
            "keyed_request_applies_at_most_once",
            "keyed_retry_returns_first_txid",
        ] {
            assert!(
                report.ledger.always.get(property).is_some_and(|c| c.0 > 0),
                "expected keyed requests to check {property}"
            );
        }
        for point in [
            "keyed_request_committed",
            "keyed_retry_replayed",
            "concurrent_duplicate_keyed_requests",
        ] {
            assert!(
                *report.ledger.sometimes.get(point).unwrap_or(&0) > 0,
                "expected keyed requests to reach {point}"
            );
        }
    }

    /// Runs the soak target at a small scale, with its faults, until a
    /// deploy beside 20 writers cuts over.
    #[test]
    fn soak_target_cuts_over_a_deploy_beside_20_writers() {
        let engine = load_engine().expect("build/load ltx-vfs guest wasm");
        let target = LtxVfsTarget::soak(
            soak_r2_faults(),
            SoakConfig {
                rows: 2_000,
                chunk_rows: 500,
            },
        );
        let mut u = Universe::new(engine, target, 2, soak_sim_config()).expect("universe");
        let cutover = |u: &Universe<LtxVfsTarget>| {
            *u.ledger
                .sometimes
                .get("soak_cutover_committed")
                .unwrap_or(&0)
                > 0
        };
        let mut ticks = 0;
        while !cutover(&u) && ticks < 6_000 {
            u.tick().expect("tick");
            ticks += 1;
        }
        assert!(
            u.ledger.violations.is_empty(),
            "expected zero invariant violations, got {:?}",
            u.ledger.violations
        );
        assert!(cutover(&u), "no cutover in {ticks} ticks");
        assert!(
            *u.ledger
                .sometimes
                .get("concurrent_write_and_online_deploy")
                .unwrap_or(&0)
                > 0
        );
        assert!(u.ledger.always["soak_model_tracks_main"].0 > 0);
    }
}
