//! The uatu [`Target`] for liquid's simulation.
//!
//! Each operation runs the Go guest once with a generated [`Script`] on
//! stdin. The guest steps the simulation and reports what it measured after
//! every step; this target turns the report into properties.

use serde::{Deserialize, Serialize};
use std::fmt::Write as _;
use uatu::choices::Choices;
use uatu::properties::PropertyLedger;
use uatu::target::{OpCtx, ReqHandled, Target};
use uatu::vm::CommandOutput;

/// Scenes in the order of `sim.Scenes`.
const SCENES: [&str; 5] = ["dam", "double", "drop", "pool", "blob"];

/// Tools in the order of `sim.Tool`.
const TOOLS: [&str; 6] = ["none", "push", "pull", "attract", "disperse", "pour"];

/// Most operations in one script, not counting the final step.
const MAX_OPS: usize = 6;

/// Most simulation steps in one script. Each step costs fuel in proportion to
/// the particle count, and a run has to finish within one poll's fuel.
const MAX_STEPS: u32 = 10;

/// How far past the cap a particle's speed may be, for rounding.
const SPEED_SLACK: f64 = 1e-9;

/// Bytes of stderr kept in a failure's detail.
const STDERR_TAIL: usize = 600;

/// Input to one guest run. Matches `script` in guest/main.go.
#[derive(Debug, Clone, Serialize)]
pub struct Script {
    seed: u64,
    width: f64,
    height: f64,
    scene: usize,
    max_particles: usize,
    ops: Vec<Op>,
}

/// One action in a [`Script`]. Matches `op` in guest/main.go.
#[derive(Debug, Clone, Serialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
pub enum Op {
    Brush {
        tool: usize,
        x: f64,
        y: f64,
        vx: f64,
        vy: f64,
        radius: f64,
    },
    Step {
        steps: u32,
    },
    Resize {
        x: f64,
        y: f64,
    },
    Gravity {
        x: f64,
        y: f64,
    },
    Shake {
        x: f64,
        y: f64,
        speed: f64,
    },
}

/// What the guest measured. Matches `report` in guest/main.go.
#[derive(Debug, Clone, Deserialize)]
pub struct Report {
    initial: usize,
    particles: usize,
    max_seen: usize,
    steps: u32,
    outside: f64,
    non_finite: usize,
    max_speed: f64,
    speed_cap: f64,
    poured: usize,
}

/// A value in `[lo, hi]` with one decimal place, so trace labels stay short.
fn tenths(choices: &mut Choices, lo: i64, hi: i64) -> f64 {
    choices.gen_range_i64(lo * 10, hi * 10) as f64 / 10.0
}

/// A tank up to 8 by 5 h. A bigger tank holds enough particles that a few
/// steps, especially after a resize packs them together, can use up a poll's
/// fuel.
fn tank_size(choices: &mut Choices) -> (f64, f64) {
    (tenths(choices, 3, 8), tenths(choices, 3, 5))
}

impl Script {
    fn generate(choices: &mut Choices) -> Self {
        let seed = choices.next_u64() & 0xffff;
        let (width, height) = tank_size(choices);
        let scene = choices.gen_range(SCENES.len());
        let max_particles = if choices.chance(1, 4) {
            0
        } else {
            1 + choices.gen_range(400)
        };
        let mut steps_left = MAX_STEPS;
        let mut ops = Vec::new();
        for _ in 0..1 + choices.gen_range(MAX_OPS) {
            let op = match choices.gen_range(5) {
                0 => Op::Brush {
                    tool: choices.gen_range(TOOLS.len()),
                    x: tenths(choices, -2, 10),
                    y: tenths(choices, -2, 7),
                    vx: tenths(choices, -60, 60),
                    vy: tenths(choices, -60, 60),
                    radius: tenths(choices, 0, 5),
                },
                1 if steps_left > 0 => {
                    let steps = 1 + choices.gen_range(steps_left as usize) as u32;
                    steps_left -= steps;
                    Op::Step { steps }
                }
                2 => {
                    let (x, y) = tank_size(choices);
                    Op::Resize { x, y }
                }
                1 | 3 => Op::Gravity {
                    x: tenths(choices, -1, 1),
                    y: tenths(choices, -1, 1),
                },
                _ => Op::Shake {
                    x: tenths(choices, -1, 1),
                    y: tenths(choices, -1, 1),
                    speed: tenths(choices, 0, 30),
                },
            };
            ops.push(op);
        }
        ops.push(Op::Step {
            steps: steps_left.clamp(1, 4),
        });
        Self {
            seed,
            width,
            height,
            scene,
            max_particles,
            ops,
        }
    }

    fn label(&self) -> String {
        let mut s = format!(
            "{}x{} {} max={} seed={}:",
            self.width, self.height, SCENES[self.scene], self.max_particles, self.seed
        );
        for op in &self.ops {
            let _ = match op {
                Op::Brush {
                    tool,
                    x,
                    y,
                    vx,
                    vy,
                    radius,
                } => write!(s, " {}@({x},{y}) v=({vx},{vy}) r={radius};", TOOLS[*tool]),
                Op::Step { steps } => write!(s, " step {steps};"),
                Op::Resize { x, y } => write!(s, " resize {x}x{y};"),
                Op::Gravity { x, y } => write!(s, " gravity ({x},{y});"),
                Op::Shake { x, y, speed } => write!(s, " shake ({x},{y}) {speed};"),
            };
        }
        s.pop();
        s
    }
}

fn tail(bytes: &[u8]) -> String {
    let text = String::from_utf8_lossy(bytes);
    let start = text.len().saturating_sub(STDERR_TAIL);
    let start = (start..=text.len())
        .find(|&i| text.is_char_boundary(i))
        .unwrap_or(text.len());
    text[start..].to_string()
}

#[derive(Debug, Clone, Default)]
pub struct LiquidTarget {
    runs: u64,
    steps: u64,
    particles: u64,
}

impl Target for LiquidTarget {
    type OpMeta = Script;

    fn next_op(&mut self, choices: &mut Choices, _now_ms: i64) -> (Vec<u8>, Script, String) {
        let script = Script::generate(choices);
        let stdin = serde_json::to_vec(&script).expect("scripts always encode");
        let label = script.label();
        (stdin, script, label)
    }

    fn handle_req(
        &mut self,
        _meta: &mut Script,
        req_bytes: &[u8],
        _ctx: &OpCtx<'_>,
        _choices: &mut Choices,
        _ledger: &mut PropertyLedger,
    ) -> ReqHandled {
        ReqHandled {
            resp_bytes: req_bytes.to_vec(),
            trace_summary: "unexpected uatu.call".to_string(),
            check_invariants: false,
        }
    }

    fn on_complete(
        &mut self,
        script: &Script,
        result_bytes: &[u8],
        ctx: &OpCtx<'_>,
        ledger: &mut PropertyLedger,
    ) -> String {
        let step = ctx.step;
        let out = match CommandOutput::decode(result_bytes) {
            Ok(out) => out,
            Err(e) => return format!("bad result: {e}"),
        };
        self.runs += 1;
        ledger.always("guest_exits_zero", out.exit_code == 0, step, || {
            format!(
                "exit {} running {}\n{}",
                out.exit_code,
                script.label(),
                tail(&out.stderr)
            )
        });
        if out.exit_code != 0 {
            return format!("exit {}", out.exit_code);
        }
        let report: Report = match serde_json::from_slice(&out.stdout) {
            Ok(r) => r,
            Err(e) => {
                ledger.always("guest_report_parses", false, step, || {
                    format!("{e}: {}", String::from_utf8_lossy(&out.stdout))
                });
                return "bad report".to_string();
            }
        };
        self.steps += u64::from(report.steps);
        self.particles += report.particles as u64;

        ledger.always("values_finite", report.non_finite == 0, step, || {
            format!("{} non-finite values", report.non_finite)
        });
        ledger.always("particles_inside_tank", report.outside <= 0.0, step, || {
            format!("a particle was {} h outside the tank", report.outside)
        });
        ledger.always(
            "speed_capped",
            report.max_speed <= report.speed_cap * (1.0 + SPEED_SLACK),
            step,
            || {
                format!(
                    "a particle moved at {} h/s; the cap is {}",
                    report.max_speed, report.speed_cap
                )
            },
        );
        if script.max_particles > 0 {
            let limit = report.initial.max(script.max_particles);
            ledger.always("pour_respects_max", report.max_seen <= limit, step, || {
                format!(
                    "{} particles with max_particles={} and {} at the start",
                    report.max_seen, script.max_particles, report.initial
                )
            });
        }
        ledger.always(
            "only_pour_adds",
            report.particles == report.initial + report.poured,
            step,
            || {
                format!(
                    "{} particles, {} at the start and {} poured",
                    report.particles, report.initial, report.poured
                )
            },
        );
        ledger.sometimes("poured", report.poured > 0);
        ledger.sometimes("hit_speed_cap", report.max_speed >= report.speed_cap);

        format!(
            "{} -> {} particles over {} steps, top speed {:.1}",
            report.initial, report.particles, report.steps, report.max_speed
        )
    }

    fn op_label(&self, script: &Script) -> String {
        script.label()
    }

    fn check_invariants(&self, _step: u64, _ledger: &mut PropertyLedger) {}

    fn state_fingerprint(&self) -> String {
        format!(
            "runs={} steps={} particles={}",
            self.runs, self.steps, self.particles
        )
    }
}
