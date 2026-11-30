//! Uatu harness for liquid: runs the Go simulation as a WASI command guest.

pub mod target;

/// Path to the guest built by `build.rs` with `GOOS=wasip1 GOARCH=wasm`.
pub const GUEST_WASM_PATH: &str = env!("LIQUID_GUEST_WASM");

#[cfg(test)]
mod tests {
    use crate::target::LiquidTarget;
    use crate::GUEST_WASM_PATH;
    use uatu::explorer::{explore, ExploreConfig};
    use uatu::sim::{SimConfig, Universe};
    use uatu::vm::DetEngine;

    fn engine() -> DetEngine {
        DetEngine::from_wasm_file(GUEST_WASM_PATH).expect("load the Go guest")
    }

    #[test]
    fn same_seed_same_timeline() {
        let engine = engine();
        let run = |seed: u64| {
            let mut u = Universe::new(
                engine.clone(),
                LiquidTarget::default(),
                seed,
                SimConfig::default(),
            )
            .expect("universe");
            for _ in 0..40 {
                u.tick().expect("tick");
            }
            (u.state_fingerprint(), u.trace)
        };
        let (fp1, trace1) = run(5);
        let (fp2, trace2) = run(5);
        assert_eq!(fp1, fp2);
        assert_eq!(trace1, trace2);
        assert_ne!(fp1, run(6).0);
    }

    #[test]
    fn explorer_runs_the_simulation_without_violations() {
        let engine = engine();
        assert!(engine.num_cov_sites > 1_000, "{}", engine.num_cov_sites);
        let report = explore(
            &engine,
            &LiquidTarget::default(),
            &ExploreConfig {
                root_seed: 7,
                branches: 6,
                steps_per_branch: 40,
                max_corpus: 6,
                sim: SimConfig::default(),
                quiet_ticks: 5,
                max_drain_ticks: 200,
                stop_on_first_violation: false,
            },
        )
        .expect("explore");
        assert!(
            report.findings.is_empty(),
            "{:#?}",
            report.ledger.violations
        );
        let ok = |name: &str| *report.ledger.sometimes.get(name).unwrap_or(&0) > 0;
        assert!(ok("poured"), "{:?}", report.ledger.sometimes);
        assert!(!ok("worker_out_of_fuel"), "{:?}", report.ledger.sometimes);
    }
}
