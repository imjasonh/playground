//! `git-server` deterministic Wasm VM test harness powered by `uatu`.

pub mod oracle;
pub mod protocol;
pub mod services;
pub mod target;
pub mod workload;

use uatu::vm::DetEngine;

/// Path to the compiled `git-server` guest `.wasm` (produced by `build.rs`).
pub const GUEST_WASM_PATH: &str = env!("GIT_SERVER_GUEST_WASM");

pub fn load_engine() -> Result<DetEngine, String> {
    DetEngine::from_wasm_file(GUEST_WASM_PATH)
}

#[cfg(test)]
mod tests {
    use crate::load_engine;
    use crate::target::{GitServerTarget, PUSH_ACCEPTED_AFTER_QUIET};
    use uatu::explorer::{explore, ExploreConfig};
    use uatu::sim::{SimConfig, Universe, OP_COMPLETES};

    #[test]
    fn deterministic_same_seed_produces_identical_trace_and_state() {
        let engine = load_engine().expect("build/load git-server guest wasm");
        assert!(
            engine.num_cov_sites > 500,
            "expected hundreds of instrumented coverage sites, got {}",
            engine.num_cov_sites
        );

        let run = |seed: u64| {
            let mut u = Universe::new(
                engine.clone(),
                GitServerTarget::default(),
                seed,
                SimConfig::request_scoped(3),
            )
            .expect("universe");
            for _ in 0..80 {
                u.tick().expect("tick");
            }
            (u.state_fingerprint(), u.trace)
        };

        let (fp1, trace1) = run(0xdead_beef_cafe_0001);
        let (fp2, trace2) = run(0xdead_beef_cafe_0001);
        let (fp3, _trace3) = run(0xdead_beef_cafe_0002);

        assert_eq!(fp1, fp2, "same seed must yield identical state fingerprint");
        assert_eq!(trace1, trace2, "same seed must yield identical event trace");
        assert_ne!(
            fp1, fp3,
            "different seeds should diverge into different states"
        );
    }

    #[test]
    fn snapshot_fork_and_replay_reproduce_identically() {
        let engine = load_engine().expect("build/load git-server guest wasm");
        let mut root = Universe::new(
            engine.clone(),
            GitServerTarget::default(),
            42,
            SimConfig::request_scoped(3),
        )
        .expect("universe");
        for _ in 0..35 {
            root.tick().expect("root tick");
        }
        let snap = root.snapshot();

        let mut branch_a = Universe::fork_from(engine.clone(), &snap, 111).expect("fork A");
        let mut branch_b = Universe::fork_from(engine.clone(), &snap, 222).expect("fork B");
        for _ in 0..40 {
            branch_a.tick().expect("branch_a tick");
            branch_b.tick().expect("branch_b tick");
        }

        let recipe_a = branch_a.recipe();
        let replayed = Universe::replay(engine.clone(), GitServerTarget::default(), &recipe_a)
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
        assert_ne!(
            branch_a.trace, branch_b.trace,
            "different fork salts should explore distinct timelines"
        );
    }

    #[test]
    fn multiverse_explorer_exercises_coverage_and_invariants() {
        let engine = load_engine().expect("build/load git-server guest wasm");
        let cfg = ExploreConfig {
            root_seed: 7,
            branches: 10,
            steps_per_branch: 70,
            max_corpus: 16,
            sim: SimConfig::request_scoped(3),
            quiet_ticks: 15,
            max_drain_ticks: 2_000,
            stop_on_first_violation: false,
        };
        let report = explore(&engine, &GitServerTarget::default(), &cfg).expect("explore");

        assert!(
            report.unique_edges_hit > 100,
            "expected real Wasm edge coverage"
        );
        assert!(report.snapshots_taken > 0, "expected corpus snapshots");
        assert!(
            *report.ledger.sometimes.get("push_accepted").unwrap_or(&0) > 0,
            "expected at least one accepted push"
        );
        assert!(
            *report
                .ledger
                .sometimes
                .get("worker_crashed_mid_op")
                .unwrap_or(&0)
                > 0,
            "expected at least one mid-op worker crash"
        );
        let pushes = &report.ledger.eventually[PUSH_ACCEPTED_AFTER_QUIET];
        assert_eq!(pushes.opened, cfg.branches as u64);
        assert_eq!(pushes.discharged, cfg.branches as u64);
        let ops = &report.ledger.eventually[OP_COMPLETES];
        assert!(ops.discharged > 0);
        assert_eq!(ops.inconclusive, 0);
        assert!(
            report.findings.is_empty(),
            "expected zero invariant violations, got {:?}",
            report.findings
        );
    }
}
