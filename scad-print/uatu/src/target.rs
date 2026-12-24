//! Runs the JavaScript guest with generated stdin and records what it
//! reports.
//!
//! The guest is a WASI command. Each operation is one run: the first stdin
//! byte picks a scenario in `guest/checks.js`, and the rest is the entropy
//! that the scenario builds its input from. The guest never calls the host:
//! it simulates R2, Stripe, and Slant 3D itself, in `guest/world.js`, and
//! draws their faults from its entropy.

use uatu::choices::Choices;
use uatu::properties::PropertyLedger;
use uatu::target::OpCtx;
use uatu::target::ReqHandled;
use uatu::target::Target;
use uatu::vm::CommandOutput;

/// The scenarios, in the order of `SCENARIOS` in `guest/checks.js`.
const SCENARIOS: [&str; 19] = [
    "paths",
    "project",
    "soup",
    "references",
    "validate",
    "zip-round-trip",
    "hostile-zip",
    "github",
    "hostile-github",
    "order",
    "zip-limits",
    "uploads",
    "github-project",
    "order-scripts",
    "quote-flow",
    "lost-order",
    "order-flow",
    "order-flow",
    "order-flow",
];

/// The most entropy a run gets, which is more than the largest input uses.
const MAX_ENTROPY: usize = 1024;

/// Properties that scad-print is known to break. A failure of one counts as
/// a `sometimes` hit, unless the target is strict. When a bug is fixed,
/// remove its property, or `known_bugs_still_reproduce` fails.
pub const KNOWN_BUGS: [&str; 5] = [
    "an order is not processed once its refund has started after a day of tries",
    "an order is not processed once its refund has started, even when a call lands late",
    "an order is processed at most once, even when a call lands late",
    "an order whose payment went back outside the app is not with Slant 3D",
    "an order with a payment ends placed or refunded, even when the payment is disputed",
];

/// Every run that starts must finish. Uatu counts a run that uses up its
/// fuel as an injected fault, so without this an endless loop would pass.
const FINISHES: &str = "every run finishes within its fuel";

/// The guest ran every check and exited with status 0.
const REPORTS: &str = "every run reports its checks";

#[derive(Debug, Clone, Default)]
pub struct ScadPrintTarget {
    strict: bool,
    started: u64,
    finished: u64,
    /// The label of the last run that started.
    last: String,
    /// A hash of all output so far, for determinism checks.
    digest: u64,
}

impl ScadPrintTarget {
    /// Makes a target. A `strict` one fails on [`KNOWN_BUGS`] too.
    pub fn new(strict: bool) -> Self {
        Self {
            strict,
            ..Self::default()
        }
    }

    /// Records one line of the report that `guest/report.js` describes.
    fn record(&self, line: &str, step: u64, label: &str, ledger: &mut PropertyLedger) {
        let mut fields = line.splitn(3, '\t');
        match (fields.next(), fields.next(), fields.next()) {
            (Some("pass"), Some(property), None) => {
                ledger.always(property, true, step, String::new);
            }
            (Some("fail"), Some(property), Some(_))
                if !self.strict && KNOWN_BUGS.contains(&property) =>
            {
                ledger.sometimes(&format!("known bug: {property}"), true);
            }
            (Some("fail"), Some(property), Some(detail)) => {
                ledger.always(property, false, step, || format!("{label}: {detail}"));
            }
            (Some("seen"), Some(case), None) => ledger.sometimes(case, true),
            _ => ledger.always(REPORTS, false, step, || {
                format!("{label}: unexpected line {line:?}")
            }),
        }
    }
}

impl Target for ScadPrintTarget {
    type OpMeta = String;

    fn next_op(&mut self, choices: &mut Choices, _now_ms: i64) -> (Vec<u8>, String, String) {
        let scenario = choices.gen_range(SCENARIOS.len());
        let len = choices.gen_range(MAX_ENTROPY + 1);
        let mut stdin = vec![0; len + 1];
        stdin[0] = u8::try_from(scenario).expect("there are fewer than 256 scenarios");
        choices.fill_bytes(&mut stdin[1..]);

        let label = format!("{}[{len}]", SCENARIOS[scenario]);
        self.started += 1;
        self.last.clone_from(&label);
        (stdin, label.clone(), label)
    }

    fn handle_req(
        &mut self,
        _label: &mut String,
        _req: &[u8],
        _ctx: &OpCtx<'_>,
        _choices: &mut Choices,
        _ledger: &mut PropertyLedger,
    ) -> ReqHandled {
        unreachable!("the guest doesn't import uatu.call")
    }

    fn on_complete(
        &mut self,
        label: &String,
        result: &[u8],
        ctx: &OpCtx<'_>,
        ledger: &mut PropertyLedger,
    ) -> String {
        self.finished += 1;
        let out = CommandOutput::decode(result).expect("the guest is a command");
        for byte in &out.stdout {
            self.digest = self.digest.wrapping_mul(0x0100_0000_01b3) ^ u64::from(*byte);
        }

        let stdout = String::from_utf8_lossy(&out.stdout);
        let report = stdout.trim_end().strip_suffix("done");
        ledger.always(
            REPORTS,
            out.exit_code == 0 && report.is_some(),
            ctx.step,
            || {
                let stderr = String::from_utf8_lossy(&out.stderr);
                format!("{label}: exit {}: {stdout}{stderr}", out.exit_code)
            },
        );
        let lines: Vec<&str> = report.unwrap_or_default().lines().collect();
        for line in &lines {
            self.record(line, ctx.step, label, ledger);
        }
        let failed = lines.iter().filter(|l| l.starts_with("fail\t")).count();
        format!("{failed} failed of {} reported", lines.len())
    }

    fn check_invariants(&self, step: u64, ledger: &mut PropertyLedger) {
        // A run never suspends, so none is in flight when one ends.
        ledger.always(FINISHES, self.started == self.finished, step, || {
            format!("{} didn't finish", self.last)
        });
    }

    fn state_fingerprint(&self) -> String {
        format!(
            "started={} finished={} digest={:016x}",
            self.started, self.finished, self.digest
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::GUEST_WASM_PATH;
    use uatu::explorer::explore;
    use uatu::explorer::ExploreConfig;
    use uatu::explorer::ExploreReport;
    use uatu::vm::DetEngine;

    /// Every case in `guest/checks.js` that a scenario can reach.
    const CASES: [&str; 50] = [
        "path escapes the root",
        "path uses backslashes",
        "self-include",
        "include cycle",
        "unresolved reference",
        "every file is referenced",
        "library left out of the targets",
        "reference that may mean two files",
        "digest of a file without references",
        "digest of a file whose references find nothing else",
        "digest of a file and its dependencies",
        "edit outside the closure",
        "reference in arbitrary source",
        "comment marker in a file name",
        "project accepted",
        "project rejected",
        "two names for one path",
        "zip read back",
        "zip rejected",
        "damaged zip still read",
        "zip over its limits",
        "zip entries that share data",
        "zip entry with a path to clean",
        "GitHub URL with a path",
        "GitHub input accepted",
        "GitHub input rejected",
        "GitHub name refused",
        "GitHub path without .scad files",
        "GitHub file outside the path",
        "order without a usable cost",
        "order placed",
        "order refunded",
        "second payment for an order",
        "payment that the app did not ask for",
        "payment for a lost order",
        "payment for an order of another program",
        "outside the app: refund",
        "outside the app: part",
        "outside the app: dispute",
        "refund of a disputed payment",
        "refund of a refunded payment",
        "two webhooks at once",
        "sweep beside a webhook",
        "Worker crashed",
        "call took effect after its error",
        "conditional write refused",
        "Stripe answered from an idempotency key",
        "Stripe saved a server error under a key",
        "Slant 3D lost files",
        "quote given while calls fail",
    ];

    fn run(strict: bool) -> ExploreReport {
        let engine = DetEngine::from_wasm_file(GUEST_WASM_PATH).unwrap();
        let cfg = ExploreConfig {
            root_seed: 7,
            branches: 30,
            steps_per_branch: 100,
            ..ExploreConfig::default()
        };
        explore(&engine, &ScadPrintTarget::new(strict), &cfg).unwrap()
    }

    #[test]
    fn explores_every_case_without_new_failures() {
        let report = run(false);
        assert_eq!(report.findings.len(), 0, "{:?}", report.ledger.violations);
        let missed: Vec<_> = CASES
            .iter()
            .filter(|case| report.ledger.sometimes.get(**case).is_none_or(|n| *n == 0))
            .collect();
        assert!(missed.is_empty(), "never reached {missed:?}");
    }

    #[test]
    fn known_bugs_still_reproduce() {
        let report = run(true);
        for property in KNOWN_BUGS {
            let (_, failures) = report.ledger.always[property];
            assert!(
                failures > 0,
                "{property:?} holds now: remove it from KNOWN_BUGS"
            );
        }
    }
}
