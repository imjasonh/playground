//! Small-push load model: R2-only pushes against pushes stored inline in the
//! repository's Durable Object.
//!
//! Run:  cargo bench --bench push_sim
//! Env:  PS_PUSHES=40 (measured pushes per arm), PS_SECONDS=120 (simulated
//!       seconds per writer count)
//!
//! The bench has two parts:
//!
//! 1. **Measure.** A real `git` client pushes small commits to the native
//!    server twice, once with [`InlinePolicy::OFF`] and once with
//!    [`InlinePolicy::PRODUCTION`]. For each push it records the R2 Class A
//!    and Class B operations, the Durable Object requests, and the size of the
//!    state document afterward. Like production maintenance, it repacks after
//!    every [`AUTO_REPACK_TRIGGER_PACKS`] pushes.
//! 2. **Model.** Those counts drive a closed-loop queueing simulation. Writers
//!    push back to back, R2 operations run in each request's own time, and
//!    Durable Object requests queue for one server per repository. Latencies
//!    are calibrated to the production run in `benchmark.md`: a 1.1 s
//!    single-writer median and a 16.6 pushes/s ceiling.
//!
//! The model's output is an estimate, not a measurement. The calibration
//! table it prints names every assumed latency.

use git_server::inline::InlinePolicy;
use git_server::maintenance::AUTO_REPACK_TRIGGER_PACKS;
use git_server::refs::StateStore;
use git_server::testutil::{env_usize, git, TestServer};
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::path::Path;

const REPO: &str = "sim.git";
/// The key the server stores `REPO` under.
const REPO_KEY: &str = "sim";
const SEED_FILES: usize = 180;
const SEED_LINES: usize = 40;
const FILES_PER_PUSH: usize = 3;
const LINES_PER_FILE_EDIT: usize = 4;

/// Backend work of a small push in production, from its `Server-Timing`
/// header (`benchmark.md`): the GET of `info/refs` and the POST together.
const PRODUCTION_R2_ARM: PushCost = PushCost {
    class_a: 5.0,
    class_b: 2.0,
    do_requests: 3.0,
    state_kb: 0.0,
};
/// Production single-writer push median (`benchmark.md`, 1 writer).
const MEASURED_SINGLE_WRITER_P50_MS: f64 = 1122.0;
/// Production push ceiling on one repository (`benchmark.md`, 64 writers).
const MEASURED_CEILING_PER_S: f64 = 16.6;
/// Round trip from the Worker to the repository's Durable Object, outside
/// the object's serial section.
const DO_RTT_MS: f64 = 15.0;
/// Spread of every simulated latency around its median.
const JITTER_SIGMA: f64 = 0.3;
const WRITER_COUNTS: [usize; 8] = [1, 4, 8, 16, 32, 64, 128, 256];

/// Backend work for one push, averaged over the measured pushes.
#[derive(Clone, Copy, Default)]
struct PushCost {
    class_a: f64,
    class_b: f64,
    do_requests: f64,
    state_kb: f64,
}

fn main() {
    let pushes = env_usize("PS_PUSHES", 40);
    let seconds = env_usize("PS_SECONDS", 120) as f64;

    let r2 = measure(InlinePolicy::OFF, pushes);
    let inline = measure(InlinePolicy::PRODUCTION, pushes);

    println!("\n== measured backend work per small push (mean of {pushes}) ==");
    println!("| Arm | R2 Class A | R2 Class B | DO requests | State document |");
    println!("|---|---|---|---|---|");
    for (name, c) in [("R2 only", r2), ("Inline", inline)] {
        println!(
            "| {name} | {:.2} | {:.2} | {:.2} | {:.1} KB |",
            c.class_a, c.class_b, c.do_requests, c.state_kb
        );
    }

    // The native server's Class B reads grow with history (repeated block
    // reads of the consolidated pack) where production's don't, so the model
    // starts from production's counts and subtracts what inline measurably
    // saves, keeping at least the inline arm's own measured operations.
    let prod_r2 = PushCost {
        state_kb: r2.state_kb,
        ..PRODUCTION_R2_ARM
    };
    let prod_inline = PushCost {
        class_a: (prod_r2.class_a - (r2.class_a - inline.class_a)).max(inline.class_a),
        class_b: (prod_r2.class_b - (r2.class_b - inline.class_b)).max(inline.class_b),
        do_requests: prod_r2.do_requests + inline.do_requests - r2.do_requests,
        state_kb: inline.state_kb,
    };
    println!("\n== modeled production work per push ==");
    println!("| Arm | R2 Class A | R2 Class B | DO requests | State document |");
    println!("|---|---|---|---|---|");
    for (name, c) in [("R2 only", prod_r2), ("Inline", prod_inline)] {
        println!(
            "| {name} | {:.0} | {:.0} | {:.0} | {:.1} KB |",
            c.class_a, c.class_b, c.do_requests, c.state_kb
        );
    }

    let scenarios = [
        ("puts 120 ms, gets 40 ms, +0.05 ms/KB", 120.0, 40.0, 0.05),
        ("puts 60 ms, gets 30 ms, +0.05 ms/KB", 60.0, 30.0, 0.05),
        ("puts 160 ms, gets 50 ms, +0.05 ms/KB", 160.0, 50.0, 0.05),
        ("puts 120 ms, gets 40 ms, +0.5 ms/KB", 120.0, 40.0, 0.5),
    ];
    for (name, put_ms, get_ms, per_kb) in scenarios {
        Scenario::calibrated(name, put_ms, get_ms, per_kb, prod_r2).report(
            prod_r2,
            prod_inline,
            seconds,
        );
    }
}

/// Push `pushes` small commits through a native server with `policy` and
/// return the mean backend work per push.
fn measure(policy: InlinePolicy, pushes: usize) -> PushCost {
    let server = TestServer::start_with(git_server::http::DEFAULT_PUSH_LIMIT_BYTES, policy);
    let tmp = tempfile::tempdir().unwrap();
    let src = tmp.path();
    git(src, &["init", "-q", "-b", "main", "."]);
    let mut rng = Rng(0x9e3779b97f4a7c15);
    for f in 0..SEED_FILES {
        let body: String = (0..SEED_LINES)
            .map(|l| format!("seed {f} line {l} {}\n", rng.next() % 100_000))
            .collect();
        write(src, &file_name(f), &body);
    }
    git(src, &["add", "."]);
    git(src, &["commit", "-q", "-m", "seed"]);
    git(src, &["remote", "add", "origin", &server.url(REPO)]);
    git(src, &["push", "-q", "origin", "main"]);
    let (status, _) = server.post(&format!("/api/{REPO}/repack"));
    assert_eq!(status, 200, "seed repack");

    let mut total = PushCost::default();
    for i in 0..pushes {
        if i > 0 && i % AUTO_REPACK_TRIGGER_PACKS == 0 {
            let (status, _) = server.post(&format!("/api/{REPO}/repack"));
            assert_eq!(status, 200, "repack before push {i}");
        }
        for _ in 0..FILES_PER_PUSH {
            let f = (rng.next() as usize) % SEED_FILES;
            let path = src.join(file_name(f));
            let mut body = std::fs::read_to_string(&path).unwrap();
            for l in 0..LINES_PER_FILE_EDIT {
                body.push_str(&format!("push {i} edit {l} {}\n", rng.next() % 100_000));
            }
            write(src, &file_name(f), &body);
        }
        git(src, &["commit", "-q", "-am", &format!("push {i}")]);
        server.store.reset_op_counts();
        server.states.reset_op_count();
        git(src, &["push", "-q", "origin", "main"]);
        let ops = server.store.op_counts();
        total.class_a += ops.class_a as f64;
        total.class_b += ops.class_b as f64;
        total.do_requests += server.states.op_count() as f64;
        let loaded = futures::executor::block_on(server.states.load(REPO_KEY)).unwrap();
        total.state_kb += serde_json::to_vec(&loaded.state).unwrap().len() as f64 / 1000.0;
    }
    let n = pushes as f64;
    PushCost {
        class_a: total.class_a / n,
        class_b: total.class_b / n,
        do_requests: total.do_requests / n,
        state_kb: total.state_kb / n,
    }
}

fn file_name(f: usize) -> String {
    format!("src/d{}/f{f}.txt", f % 12)
}

fn write(root: &Path, rel: &str, body: &str) {
    let path = root.join(rel);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, body).unwrap();
}

/// Assumed latencies, with the client's share solved so the R2-only arm
/// matches the production single-writer median.
struct Scenario {
    name: &'static str,
    put_ms: f64,
    get_ms: f64,
    /// Durable Object service time per request with an empty state.
    do_service_ms: f64,
    /// Added service time per KB of state document, for its parse and write.
    do_ms_per_kb: f64,
    /// Everything outside the server: the git processes, TLS, and the
    /// network between client and Worker.
    client_ms: f64,
}

impl Scenario {
    fn calibrated(name: &'static str, put_ms: f64, get_ms: f64, per_kb: f64, r2: PushCost) -> Self {
        let serial_ms = 1000.0 / MEASURED_CEILING_PER_S / r2.do_requests;
        let do_service_ms = serial_ms - per_kb * r2.state_kb;
        let server_ms =
            r2.class_a * put_ms + r2.class_b * get_ms + r2.do_requests * (DO_RTT_MS + serial_ms);
        Scenario {
            name,
            put_ms,
            get_ms,
            do_service_ms,
            do_ms_per_kb: per_kb,
            client_ms: MEASURED_SINGLE_WRITER_P50_MS - server_ms,
        }
    }

    fn report(&self, r2: PushCost, inline: PushCost, seconds: f64) {
        println!("\n== model: {} ==", self.name);
        println!(
            "client {:.0} ms, DO round trip {DO_RTT_MS:.0} ms, DO service {:.1} ms + {} ms/KB",
            self.client_ms, self.do_service_ms, self.do_ms_per_kb
        );
        println!("| Writers | R2 pushes/s | R2 p50 | R2 p95 | Inline pushes/s | Inline p50 | Inline p95 |");
        println!("|---|---|---|---|---|---|---|");
        for writers in WRITER_COUNTS {
            let a = simulate(&self.steps(r2), writers, seconds);
            let b = simulate(&self.steps(inline), writers, seconds);
            println!(
                "| {writers} | {:.1} | {:.0} ms | {:.0} ms | {:.1} | {:.0} ms | {:.0} ms |",
                a.per_s, a.p50, a.p95, b.per_s, b.p50, b.p95
            );
        }
    }

    /// One push as a sequence of steps. Fractional mean op counts round to
    /// the nearest whole operation.
    fn steps(&self, cost: PushCost) -> Vec<Step> {
        let service = self.do_service_ms + self.do_ms_per_kb * cost.state_kb;
        let do_requests = cost.do_requests.round() as usize;
        let mut steps = vec![Step::Wait(self.client_ms / 2.0)];
        for i in 0..do_requests {
            if i + 1 == do_requests {
                steps.extend((0..cost.class_b.round() as usize).map(|_| Step::Wait(self.get_ms)));
                steps.extend((0..cost.class_a.round() as usize).map(|_| Step::Wait(self.put_ms)));
            }
            steps.push(Step::DurableObject(service));
        }
        steps.push(Step::Wait(self.client_ms / 2.0));
        steps
    }
}

#[derive(Clone, Copy)]
enum Step {
    /// Time spent outside the Durable Object's serial section.
    Wait(f64),
    /// One Durable Object request with this service time.
    DurableObject(f64),
}

struct SimResult {
    per_s: f64,
    p50: f64,
    p95: f64,
}

/// Closed-loop simulation: `writers` push back to back for `seconds`.
fn simulate(steps: &[Step], writers: usize, seconds: f64) -> SimResult {
    #[derive(PartialEq, Eq, PartialOrd, Ord)]
    enum Event {
        /// The writer finished its previous step and starts step `.1`.
        Next(usize, usize),
        /// The writer's request reached the Durable Object for step `.1`.
        Arrive(usize, usize),
    }
    let horizon_us = (seconds * 1e6) as u64;
    let mut rng = Rng(0x2545f4914f6cdd1d ^ writers as u64);
    let mut queue = BinaryHeap::new();
    // Stagger starts across one push so writers don't move in lockstep.
    let mut started: Vec<u64> = (0..writers)
        .map(|_| (rng.uniform() * MEASURED_SINGLE_WRITER_P50_MS * 1e3) as u64)
        .collect();
    for (w, &offset) in started.iter().enumerate() {
        queue.push(Reverse((offset, Event::Next(w, 0))));
    }
    let mut do_free_us = 0u64;
    let mut latencies = Vec::new();
    while let Some(Reverse((now, event))) = queue.pop() {
        if now > horizon_us {
            break;
        }
        match event {
            Event::Next(w, i) if i == steps.len() => {
                latencies.push((now - started[w]) as f64 / 1e3);
                started[w] = now;
                queue.push(Reverse((now, Event::Next(w, 0))));
            }
            Event::Next(w, i) => match steps[i] {
                Step::Wait(ms) => {
                    let done = now + rng.jitter_us(ms);
                    queue.push(Reverse((done, Event::Next(w, i + 1))));
                }
                Step::DurableObject(_) => {
                    let arrive = now + rng.jitter_us(DO_RTT_MS / 2.0);
                    queue.push(Reverse((arrive, Event::Arrive(w, i))));
                }
            },
            Event::Arrive(w, i) => {
                let Step::DurableObject(service) = steps[i] else {
                    unreachable!("only Durable Object steps arrive");
                };
                do_free_us = do_free_us.max(now) + rng.jitter_us(service);
                let done = do_free_us + rng.jitter_us(DO_RTT_MS / 2.0);
                queue.push(Reverse((done, Event::Next(w, i + 1))));
            }
        }
    }
    latencies.sort_by(f64::total_cmp);
    let pct = |p: f64| {
        latencies
            .get(((latencies.len() as f64 * p) as usize).min(latencies.len().saturating_sub(1)))
            .copied()
            .unwrap_or(f64::NAN)
    };
    SimResult {
        per_s: latencies.len() as f64 / seconds,
        p50: pct(0.5),
        p95: pct(0.95),
    }
}

/// xorshift64, so every run prints the same numbers.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn uniform(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1u64 << 53) as f64
    }

    /// A lognormal sample with median `ms`, in microseconds.
    fn jitter_us(&mut self, ms: f64) -> u64 {
        let (u1, u2) = (self.uniform().max(f64::MIN_POSITIVE), self.uniform());
        let normal = (-2.0 * u1.ln()).sqrt() * (std::f64::consts::TAU * u2).cos();
        (ms * (JITTER_SIGMA * normal).exp() * 1e3) as u64
    }
}
