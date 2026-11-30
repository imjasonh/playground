use crate::abi::{RawDelivery, RawPollOutcome};
use crate::choices::Choices;
use crate::db;
use crate::explorer::{explore, ExploreConfig};
use crate::properties::PropertyLedger;
use crate::shrink::shrink;
use crate::sim::{SimConfig, Universe, OP_COMPLETES};
use crate::target::{Envelope, OpCtx, ReqHandled, Target, VmFaultConfig};
use crate::vm::{DetEngine, GuestVm, DEFAULT_STEP_FUEL};
use wasm_encoder::{
    CodeSection, ConstExpr, DataSection, EntityType, ExportKind, ExportSection, Function,
    FunctionSection, GlobalSection, GlobalType, ImportSection, Instruction, MemArg, MemorySection,
    MemoryType, Module, TypeSection, ValType,
};

/// Address of the `{"Ready":[d]}` template in the toy guest's memory.
const READY_AT: u32 = 1100;

/// Builds a minimal guest that exports the poll ABI.
///
/// Each operation makes one host call, then completes with
/// `Ready([n % 10])`, where `n` counts the operations this instance has
/// completed. A fresh instance therefore answers 1, and a reused one more,
/// which makes state that survives between operations visible to tests.
pub(crate) fn build_toy_guest_wasm() -> Vec<u8> {
    let pending_json =
        serde_json::to_vec(&RawPollOutcome::Pending(vec![(1, vec![7])])).expect("pending");
    let ready_json = serde_json::to_vec(&RawPollOutcome::Ready(vec![0])).expect("ready");
    let digit_at = READY_AT + ready_json.iter().position(|&b| b == b'0').unwrap() as u32;

    let mut m = Module::new();

    // 0: () -> f64, 1: (i32) -> i32, 2: (i32, i32) -> (), 3: () -> i64
    let mut types = TypeSection::new();
    types.ty().function([], [ValType::F64]);
    types.ty().function([ValType::I32], [ValType::I32]);
    types.ty().function([ValType::I32, ValType::I32], []);
    types.ty().function([], [ValType::I64]);
    m.section(&types);

    let mut imports = ImportSection::new();
    imports.import("env", "host_now_ms", EntityType::Function(0));
    m.section(&imports);

    let mut funcs = FunctionSection::new();
    for ty in [1, 2, 2, 2, 3] {
        funcs.function(ty);
    }
    m.section(&funcs);

    let mut mems = MemorySection::new();
    mems.memory(MemoryType {
        minimum: 1,
        maximum: None,
        memory64: false,
        shared: false,
        page_size_log2: None,
    });
    m.section(&mems);

    // Global 0: 0 before the host call is answered, 1 after.
    // Global 1: bump allocator pointer.
    // Global 2: operations completed by this instance.
    let mut globals = GlobalSection::new();
    for init in [0, 2048, 0] {
        globals.global(
            GlobalType {
                val_type: ValType::I32,
                mutable: true,
                shared: false,
            },
            &ConstExpr::i32_const(init),
        );
    }
    m.section(&globals);

    let mut exports = ExportSection::new();
    exports.export("memory", ExportKind::Memory, 0);
    exports.export("guest_alloc", ExportKind::Func, 1);
    exports.export("guest_dealloc", ExportKind::Func, 2);
    exports.export("guest_start", ExportKind::Func, 3);
    exports.export("guest_deliver", ExportKind::Func, 4);
    exports.export("guest_poll", ExportKind::Func, 5);
    m.section(&exports);

    let mut code = CodeSection::new();

    let mut f = Function::new([(1, ValType::I32)]);
    for i in [
        Instruction::GlobalGet(1),
        Instruction::LocalTee(1),
        Instruction::LocalGet(0),
        Instruction::I32Add,
        Instruction::GlobalSet(1),
        Instruction::LocalGet(1),
        Instruction::End,
    ] {
        f.instruction(&i);
    }
    code.function(&f);

    let mut f = Function::new([]);
    f.instruction(&Instruction::End);
    code.function(&f);

    let mut f = Function::new([]);
    for i in [
        Instruction::I32Const(0),
        Instruction::GlobalSet(0),
        Instruction::Call(0),
        Instruction::Drop,
        Instruction::End,
    ] {
        f.instruction(&i);
    }
    code.function(&f);

    let mut f = Function::new([]);
    for i in [
        Instruction::I32Const(1),
        Instruction::GlobalSet(0),
        Instruction::GlobalGet(2),
        Instruction::I32Const(1),
        Instruction::I32Add,
        Instruction::GlobalSet(2),
        Instruction::I32Const(digit_at as i32),
        Instruction::GlobalGet(2),
        Instruction::I32Const(10),
        Instruction::I32RemU,
        Instruction::I32Const(b'0' as i32),
        Instruction::I32Add,
        Instruction::I32Store8(MemArg {
            offset: 0,
            align: 0,
            memory_index: 0,
        }),
        Instruction::End,
    ] {
        f.instruction(&i);
    }
    code.function(&f);

    let packed_pending = (1024u64 << 32) | pending_json.len() as u64;
    let packed_ready = ((READY_AT as u64) << 32) | ready_json.len() as u64;
    let mut f = Function::new([]);
    for i in [
        Instruction::GlobalGet(0),
        Instruction::I32Eqz,
        Instruction::If(wasm_encoder::BlockType::Result(ValType::I64)),
        Instruction::I64Const(packed_pending as i64),
        Instruction::Else,
        Instruction::I64Const(packed_ready as i64),
        Instruction::End,
        Instruction::End,
    ] {
        f.instruction(&i);
    }
    code.function(&f);
    m.section(&code);

    let mut data = DataSection::new();
    data.active(0, &ConstExpr::i32_const(1024), pending_json);
    data.active(0, &ConstExpr::i32_const(READY_AT as i32), ready_json);
    m.section(&data);

    m.finish()
}

#[derive(Debug, Clone, Default)]
struct ToyTarget {
    reqs_handled: u64,
    completed: u64,
    results: Vec<u8>,
    /// Forward each external operation to the next node once.
    gossip: bool,
    outbox: Vec<Envelope<u64>>,
}

/// Operation metadata at or above this value marks a forwarded operation.
const FORWARDED: u64 = 1000;

impl Target for ToyTarget {
    type OpMeta = u64;

    fn next_op(&mut self, choices: &mut Choices, _now_ms: i64) -> (Vec<u8>, u64, String) {
        let id = choices.gen_range(FORWARDED as usize) as u64;
        (vec![id as u8], id, format!("op({id})"))
    }

    fn handle_req(
        &mut self,
        _meta: &mut u64,
        _req: &[u8],
        _ctx: &OpCtx<'_>,
        _choices: &mut Choices,
        _ledger: &mut PropertyLedger,
    ) -> ReqHandled {
        self.reqs_handled += 1;
        ReqHandled {
            resp_bytes: vec![1],
            trace_summary: "req->ok".to_string(),
            check_invariants: true,
        }
    }

    fn on_complete(
        &mut self,
        meta: &u64,
        result: &[u8],
        ctx: &OpCtx<'_>,
        ledger: &mut PropertyLedger,
    ) -> String {
        self.completed += 1;
        self.results.extend_from_slice(result);
        ledger.always(
            "toy_result_is_digit",
            matches!(result, [0..=9]),
            ctx.step,
            || format!("unexpected result {result:?}"),
        );
        ledger.sometimes("toy_completed", true);
        ledger.sometimes("toy_forwarded_completed", *meta >= FORWARDED);
        if let (true, Some(node), true) = (self.gossip, ctx.node, *meta < FORWARDED) {
            self.outbox.push(Envelope {
                to: (node + 1) % 2,
                bytes: vec![0],
                meta: meta + FORWARDED,
                label: format!("fwd({meta})"),
            });
        }
        format!("done op({meta}) -> {result:?}")
    }

    fn drain_outbox(&mut self) -> Vec<Envelope<u64>> {
        std::mem::take(&mut self.outbox)
    }

    fn op_label(&self, meta: &u64) -> String {
        format!("op({meta})")
    }

    fn check_invariants(&self, step: u64, ledger: &mut PropertyLedger) {
        ledger.always(
            "completed_le_reqs",
            self.completed <= self.reqs_handled,
            step,
            || format!("completed {} > reqs {}", self.completed, self.reqs_handled),
        );
    }

    fn state_fingerprint(&self) -> String {
        format!(
            "reqs={} done={} results={:?}",
            self.reqs_handled, self.completed, self.results
        )
    }
}

fn toy_engine() -> DetEngine {
    DetEngine::from_raw_wasm(&build_toy_guest_wasm()).expect("instrument & compile toy wasm")
}

#[test]
fn guest_snapshot_restores_globals_and_memory() {
    let engine = toy_engine();
    assert!(engine.num_cov_sites >= 7);

    let mut vm = GuestVm::new(&engine, 1000.0).unwrap();
    vm.start(&[1], 1000.0, DEFAULT_STEP_FUEL).unwrap();
    let p1 = vm.poll(1000.0, DEFAULT_STEP_FUEL).unwrap();
    assert!(matches!(p1, RawPollOutcome::Pending(_)));
    let snap = vm.snapshot();
    assert!(snap.globals.len() >= 3);
    let mut restored = GuestVm::restore(&engine, &snap, 1000.0).unwrap();
    restored
        .deliver(
            &RawDelivery {
                req_id: 1,
                resp: vec![1],
            },
            1000.0,
        )
        .unwrap();
    let p2 = restored.poll(1000.0, DEFAULT_STEP_FUEL).unwrap();
    assert!(matches!(p2, RawPollOutcome::Ready(ref b) if b == &[1]));
}

#[test]
fn request_scoped_fork_and_replay_are_deterministic() {
    let engine = toy_engine();
    let faults = VmFaultConfig {
        worker_crash_permille: 20,
        clock_jump_permille: 50,
        clock_jump_range_ms: (1_000, 10_000),
        clock_skew_ms: 4_000,
        fuel_kill_permille: 15,
        ..VmFaultConfig::default()
    };
    let sim = SimConfig::request_scoped(4).with_faults(faults);

    let mut u = Universe::new(engine.clone(), ToyTarget::default(), 1337, sim).unwrap();
    for _ in 0..60 {
        u.tick().unwrap();
    }
    assert!(
        *u.ledger.sometimes.get("warm_instance_reused").unwrap_or(&0) > 0,
        "expected warm instances to be reused"
    );
    assert!(
        u.target.results.iter().any(|&r| r > 1),
        "a warm instance should carry its counter into the next operation: {:?}",
        u.target.results
    );

    let snap = u.snapshot();
    let mut branch = Universe::fork_from(engine.clone(), &snap, 0xdead_beef).unwrap();
    for _ in 0..40 {
        branch.tick().unwrap();
    }
    let replayed =
        Universe::replay(engine.clone(), ToyTarget::default(), &branch.recipe()).unwrap();
    assert_eq!(branch.state_fingerprint(), replayed.state_fingerprint());
    assert_eq!(branch.trace, replayed.trace);

    // The recorded choices replay the same timeline with no seed or forks.
    let mut recipe = branch.recipe();
    recipe.choices = Some(branch.choices.record().to_vec());
    recipe.root_seed = 0;
    recipe.branch_path.clear();
    let from_choices = Universe::replay(engine, ToyTarget::default(), &recipe).unwrap();
    assert_eq!(branch.state_fingerprint(), from_choices.state_fingerprint());
    assert_eq!(branch.trace, from_choices.trace);
}

#[test]
fn a_node_keeps_its_memory_between_operations() {
    let engine = toy_engine();
    let sim = SimConfig::nodes(1).with_faults(VmFaultConfig::none());
    let mut u = Universe::new(engine, ToyTarget::default(), 5, sim).unwrap();
    for _ in 0..80 {
        u.tick().unwrap();
    }
    let results = &u.target.results;
    assert!(results.len() >= 5, "too few completions: {results:?}");
    let expected: Vec<u8> = (1..=results.len()).map(|n| (n % 10) as u8).collect();
    assert_eq!(results, &expected);
}

#[test]
fn nodes_exchange_messages_and_replay_deterministically() {
    let engine = toy_engine();
    let target = ToyTarget {
        gossip: true,
        ..ToyTarget::default()
    };
    let faults = VmFaultConfig {
        worker_crash_permille: 30,
        net: crate::target::NetFaultConfig {
            drop_permille: 100,
            duplicate_permille: 100,
            partition_permille: 30,
            partition_ticks: (5, 20),
        },
        ..VmFaultConfig::default()
    };
    let sim = SimConfig::nodes(2).with_faults(faults);
    let mut u = Universe::new(engine.clone(), target.clone(), 99, sim).unwrap();
    for _ in 0..300 {
        u.tick().unwrap();
    }
    for name in [
        "toy_forwarded_completed",
        "message_dropped",
        "message_duplicated",
        "network_partitioned",
        "node_restarted",
    ] {
        assert!(
            *u.ledger.sometimes.get(name).unwrap_or(&0) > 0,
            "expected {name}: {:?}",
            u.ledger.sometimes
        );
    }
    let replayed = Universe::replay(engine, target, &u.recipe()).unwrap();
    assert_eq!(u.state_fingerprint(), replayed.state_fingerprint());
    assert_eq!(u.trace, replayed.trace);
}

#[test]
fn explorer_checks_that_operations_eventually_complete() {
    let engine = toy_engine();
    let report = explore(
        &engine,
        &ToyTarget::default(),
        &ExploreConfig {
            root_seed: 1,
            branches: 6,
            steps_per_branch: 40,
            max_corpus: 8,
            sim: SimConfig::default(),
            quiet_ticks: 15,
            max_drain_ticks: 500,
            stop_on_first_violation: false,
        },
    )
    .unwrap();
    assert!(report.findings.is_empty(), "{:?}", report.findings);
    assert!(report.unique_edges_hit > 0);
    assert!(report.unique_sites_hit > 0);
    assert!(*report.ledger.sometimes.get("toy_completed").unwrap_or(&0) > 0);
    let ev = &report.ledger.eventually[OP_COMPLETES];
    assert!(ev.discharged > 0);
    assert_eq!(ev.failed, 0);
    assert_eq!(ev.inconclusive, 0, "the drain resolves every obligation");
}

/// A target whose operations stop being answered once the run is quiet, so
/// they never complete.
#[derive(Clone, Default)]
struct StuckAfterQuietTarget {
    inner: ToyTarget,
    quiet: bool,
}

impl Target for StuckAfterQuietTarget {
    type OpMeta = u64;

    fn next_op(&mut self, choices: &mut Choices, now_ms: i64) -> (Vec<u8>, u64, String) {
        self.inner.next_op(choices, now_ms)
    }

    fn handle_req(
        &mut self,
        meta: &mut u64,
        req: &[u8],
        ctx: &OpCtx<'_>,
        choices: &mut Choices,
        ledger: &mut PropertyLedger,
    ) -> ReqHandled {
        if self.quiet {
            ledger.eventually("toy_quiet_completion", "any", 5_000, ctx.step, || {
                "an operation completes after the quiet phase starts".to_string()
            });
        }
        self.inner.handle_req(meta, req, ctx, choices, ledger)
    }

    fn on_complete(
        &mut self,
        meta: &u64,
        result: &[u8],
        ctx: &OpCtx<'_>,
        ledger: &mut PropertyLedger,
    ) -> String {
        // Completions after the quiet phase are not credited.
        if !self.quiet {
            ledger.discharge("toy_quiet_completion", "any");
        }
        self.inner.on_complete(meta, result, ctx, ledger)
    }

    fn on_quiet(&mut self, _step: u64, _ledger: &mut PropertyLedger) {
        self.quiet = true;
    }

    fn op_label(&self, meta: &u64) -> String {
        self.inner.op_label(meta)
    }

    fn check_invariants(&self, step: u64, ledger: &mut PropertyLedger) {
        self.inner.check_invariants(step, ledger);
    }

    fn state_fingerprint(&self) -> String {
        format!("{} quiet={}", self.inner.state_fingerprint(), self.quiet)
    }
}

#[test]
fn eventually_fails_when_the_deadline_passes_in_the_quiet_phase() {
    let engine = toy_engine();
    let sim = SimConfig::default().with_faults(VmFaultConfig::none());
    let mut u = Universe::new(engine.clone(), StuckAfterQuietTarget::default(), 3, sim).unwrap();
    for _ in 0..10 {
        u.tick().unwrap();
    }
    u.begin_quiet();
    for _ in 0..200 {
        u.tick().unwrap();
        if u.ledger.has_violations() {
            break;
        }
    }
    assert_eq!(u.ledger.violations.len(), 1, "{:?}", u.ledger.violations);
    assert_eq!(u.ledger.violations[0].property, "toy_quiet_completion");

    let replayed = Universe::replay(engine, StuckAfterQuietTarget::default(), &u.recipe()).unwrap();
    assert_eq!(replayed.ledger.violations, u.ledger.violations);
}

/// A toy target with a planted concurrency bug (fires only when two or more
/// operations overlap after three completions).
#[derive(Clone, Default)]
struct PlantedBugTarget {
    inner: ToyTarget,
    concurrent_overlap_after_3: bool,
}

impl Target for PlantedBugTarget {
    type OpMeta = u64;

    fn next_op(&mut self, choices: &mut Choices, now_ms: i64) -> (Vec<u8>, u64, String) {
        self.inner.next_op(choices, now_ms)
    }

    fn on_spawn_active(&mut self, active: &[&u64], ledger: &mut PropertyLedger) {
        if active.len() >= 2 && self.inner.completed >= 3 {
            self.concurrent_overlap_after_3 = true;
            ledger.sometimes("overlap_after_3", true);
        }
    }

    fn handle_req(
        &mut self,
        meta: &mut u64,
        req: &[u8],
        ctx: &OpCtx<'_>,
        choices: &mut Choices,
        ledger: &mut PropertyLedger,
    ) -> ReqHandled {
        self.inner.handle_req(meta, req, ctx, choices, ledger)
    }

    fn on_complete(
        &mut self,
        meta: &u64,
        result: &[u8],
        ctx: &OpCtx<'_>,
        ledger: &mut PropertyLedger,
    ) -> String {
        self.inner.on_complete(meta, result, ctx, ledger)
    }

    fn op_label(&self, meta: &u64) -> String {
        self.inner.op_label(meta)
    }

    fn check_invariants(&self, step: u64, ledger: &mut PropertyLedger) {
        self.inner.check_invariants(step, ledger);
        ledger.always(
            "planted_race_bug",
            !self.concurrent_overlap_after_3,
            step,
            || "planted concurrent overlap bug triggered".to_string(),
        );
    }

    fn state_fingerprint(&self) -> String {
        format!(
            "{} bug={}",
            self.inner.state_fingerprint(),
            self.concurrent_overlap_after_3
        )
    }
}

#[test]
fn explorer_finds_and_deterministically_replays_planted_concurrency_bug() {
    let engine = toy_engine();
    let report = explore(
        &engine,
        &PlantedBugTarget::default(),
        &ExploreConfig {
            root_seed: 7,
            branches: 12,
            steps_per_branch: 40,
            max_corpus: 8,
            sim: SimConfig::default(),
            quiet_ticks: 0,
            max_drain_ticks: 0,
            stop_on_first_violation: true,
        },
    )
    .unwrap();

    assert_eq!(report.findings.len(), 1);
    let finding = &report.findings[0];
    assert_eq!(finding.violation.property, "planted_race_bug");

    let replayed = Universe::replay(engine, PlantedBugTarget::default(), &finding.recipe).unwrap();
    assert_eq!(replayed.ledger.violations.len(), 1);
    assert_eq!(replayed.ledger.violations[0].property, "planted_race_bug");
    assert_eq!(replayed.ledger.violations[0].step, finding.violation.step);
}

#[test]
fn shrinking_keeps_the_failure_and_makes_the_run_smaller() {
    let engine = toy_engine();
    let mut u = Universe::new(
        engine.clone(),
        PlantedBugTarget::default(),
        11,
        SimConfig::default(),
    )
    .unwrap();
    while !u.ledger.has_violations() {
        assert!(u.step < 2_000, "the planted bug never fired");
        u.tick().unwrap();
    }
    let original = u.recipe();

    let report = shrink(
        &engine,
        &PlantedBugTarget::default(),
        &original,
        None,
        2_000,
    )
    .unwrap();
    assert_eq!(report.violation.property, "planted_race_bug");
    assert_eq!(report.original_steps, original.total_steps);
    let shrunk = report
        .recipe
        .choices
        .as_ref()
        .expect("a shrunk recipe has choices");
    assert!(report.recipe.total_steps <= original.total_steps);
    assert!(shrunk.len() < report.original_choices, "{report:?}");
    assert!(
        !report.trace.iter().any(|l| l.contains("CRASHED")),
        "a shrunk run needs no crash to overlap operations: {:#?}",
        report.trace
    );

    let replayed =
        Universe::replay(engine.clone(), PlantedBugTarget::default(), &report.recipe).unwrap();
    assert_eq!(replayed.ledger.violations[0], report.violation);
    assert_eq!(replayed.trace, report.trace);

    let again = shrink(
        &engine,
        &PlantedBugTarget::default(),
        &original,
        None,
        2_000,
    )
    .unwrap();
    assert_eq!(again.recipe, report.recipe, "shrinking is deterministic");
}

#[test]
fn shrinking_an_eventually_failure_keeps_the_quiet_phase() {
    let engine = toy_engine();
    let sim = SimConfig::default();
    let mut u = Universe::new(engine.clone(), StuckAfterQuietTarget::default(), 5, sim).unwrap();
    for _ in 0..30 {
        u.tick().unwrap();
    }
    u.begin_quiet();
    while !u.ledger.has_violations() {
        assert!(u.step < 500, "the obligation never failed");
        u.tick().unwrap();
    }
    let report = shrink(
        &engine,
        &StuckAfterQuietTarget::default(),
        &u.recipe(),
        Some("toy_quiet_completion"),
        1_000,
    )
    .unwrap();
    assert_eq!(report.violation.property, "toy_quiet_completion");
    assert!(report.recipe.total_steps <= u.step);
    assert_eq!(report.recipe.quiet_from_step, Some(30));
    let replayed =
        Universe::replay(engine, StuckAfterQuietTarget::default(), &report.recipe).unwrap();
    assert_eq!(replayed.ledger.violations[0], report.violation);
}

#[test]
fn shrinking_a_passing_recipe_is_an_error() {
    let engine = toy_engine();
    let mut u = Universe::new(
        engine.clone(),
        ToyTarget::default(),
        1,
        SimConfig::default(),
    )
    .unwrap();
    for _ in 0..20 {
        u.tick().unwrap();
    }
    assert!(shrink(&engine, &ToyTarget::default(), &u.recipe(), None, 10).is_err());
}

#[test]
fn the_recipe_database_saves_each_failure_once() {
    let dir = std::env::temp_dir().join(format!("uatu-db-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(db::load(&dir).unwrap().is_empty());

    let engine = toy_engine();
    let mut u = Universe::new(engine, ToyTarget::default(), 1, SimConfig::default()).unwrap();
    u.tick().unwrap();
    let recipe = u.recipe();
    let a = db::save(&dir, "some/property", &recipe).unwrap();
    let b = db::save(&dir, "some/property", &recipe).unwrap();
    assert_eq!(a, b);
    assert!(a
        .file_name()
        .unwrap()
        .to_str()
        .unwrap()
        .starts_with("some_property-"));
    let loaded = db::load(&dir).unwrap();
    assert_eq!(loaded, vec![(a, recipe)]);
    std::fs::remove_dir_all(&dir).unwrap();
}
