//! `git-server` deterministic Wasm VM test harness powered by `omniscience`.

pub mod protocol;
pub mod services;
pub mod target;
pub mod workload;

use omniscience::vm::DetEngine;

/// Path to the compiled `git-server` guest `.wasm` (produced by `build.rs`).
pub const GUEST_WASM_PATH: &str = env!("GIT_SERVER_GUEST_WASM");

pub fn load_engine() -> Result<DetEngine, String> {
    DetEngine::from_wasm_file(GUEST_WASM_PATH)
}

#[cfg(test)]
mod tests {
    use crate::load_engine;
    use crate::target::GitServerTarget;
    use omniscience::explorer::{explore, ExploreConfig};
    use omniscience::sim::Universe;
    use omniscience::target::VmFaultConfig;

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
                3,
                VmFaultConfig::default(),
            );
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
            3,
            VmFaultConfig::default(),
        );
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
            max_workers: 3,
            max_corpus: 16,
            vm_faults: VmFaultConfig::default(),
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
        assert!(
            report.findings.is_empty(),
            "expected zero invariant violations, got {:?}",
            report.findings
        );
    }
}
