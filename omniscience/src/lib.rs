//! `omniscience`: general-purpose deterministic multi-VM Wasm hypervisor and
//! coverage-guided multiverse explorer (Antithesis-style).
//!
//! Completely target-agnostic: any Wasm application can plug in by adding a
//! `<app>/omniscience/` harness crate that implements [`target::Target`] and
//! calls [`cli::run_target`], with zero changes to `omniscience` itself.

pub mod abi;
pub mod cf;
pub mod cli;
pub mod explorer;
pub mod instrument;
pub mod properties;
pub mod rng;
pub mod sim;
pub mod target;
pub mod vm;

#[cfg(test)]
mod tests {
    use crate::abi::RawPollOutcome;
    use crate::explorer::{explore, ExploreConfig};
    use crate::properties::PropertyLedger;
    use crate::rng::DetRng;
    use crate::sim::Universe;
    use crate::target::{ReqHandled, Target, VmFaultConfig};
    use crate::vm::{DetEngine, WorkerVm, DEFAULT_STEP_FUEL};
    use wasm_encoder::{
        CodeSection, ConstExpr, DataSection, EntityType, ExportKind, ExportSection, Function,
        FunctionSection, GlobalSection, GlobalType, ImportSection, Instruction, MemorySection,
        MemoryType, Module, TypeSection, ValType,
    };

    /// Build a minimal valid Wasm guest that exports the 5-function
    /// `omniscience` ABI (`guest_alloc`, `guest_dealloc`, `guest_start`,
    /// `guest_deliver`, `guest_poll`), uses a mutable global counter and
    /// branches on it (so instrumentation + mutable-global snapshotting are
    /// both exercised), and returns `RawPollOutcome::Ready([counter])`.
    fn build_toy_guest_wasm() -> Vec<u8> {
        // Static JSON payloads placed in linear memory:
        // offset 1024: {"Pending":[[1,[7]]]}
        // offset 1100: {"Ready":[42]}
        let pending_json = serde_json::to_vec(&RawPollOutcome::Pending(vec![(1, vec![7])]))
            .expect("serialize pending");
        let ready_json =
            serde_json::to_vec(&RawPollOutcome::Ready(vec![42])).expect("serialize ready");

        let mut m = Module::new();

        // Types:
        // 0: () -> f64         (host_now_ms)
        // 1: (i32) -> i32      (guest_alloc)
        // 2: (i32, i32) -> ()  (guest_dealloc, guest_start, guest_deliver)
        // 3: () -> i64         (guest_poll)
        let mut types = TypeSection::new();
        types.ty().function([], [ValType::F64]);
        types.ty().function([ValType::I32], [ValType::I32]);
        types.ty().function([ValType::I32, ValType::I32], []);
        types.ty().function([], [ValType::I64]);
        m.section(&types);

        let mut imports = ImportSection::new();
        imports.import("env", "host_now_ms", EntityType::Function(0));
        m.section(&imports);

        // Defined functions (indices 1..=5 before instrumentation):
        // 1: guest_alloc (type 1)
        // 2: guest_dealloc (type 2)
        // 3: guest_start (type 2)
        // 4: guest_deliver (type 2)
        // 5: guest_poll (type 3)
        let mut funcs = FunctionSection::new();
        funcs.function(1);
        funcs.function(2);
        funcs.function(2);
        funcs.function(2);
        funcs.function(3);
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

        // Mutable global 0: state (0 = first poll -> Pending, 1 = delivered -> Ready).
        // Mutable global 1: bump allocator pointer starting at 2048.
        let mut globals = GlobalSection::new();
        globals.global(
            GlobalType {
                val_type: ValType::I32,
                mutable: true,
                shared: false,
            },
            &ConstExpr::i32_const(0),
        );
        globals.global(
            GlobalType {
                val_type: ValType::I32,
                mutable: true,
                shared: false,
            },
            &ConstExpr::i32_const(2048),
        );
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

        // guest_alloc(len) -> bump ptr
        let mut f_alloc = Function::new([(1, ValType::I32)]);
        f_alloc.instruction(&Instruction::GlobalGet(1));
        f_alloc.instruction(&Instruction::LocalTee(1));
        f_alloc.instruction(&Instruction::LocalGet(0));
        f_alloc.instruction(&Instruction::I32Add);
        f_alloc.instruction(&Instruction::GlobalSet(1));
        f_alloc.instruction(&Instruction::LocalGet(1));
        f_alloc.instruction(&Instruction::End);
        code.function(&f_alloc);

        // guest_dealloc(ptr, len) -> noop
        let mut f_dealloc = Function::new([]);
        f_dealloc.instruction(&Instruction::End);
        code.function(&f_dealloc);

        // guest_start(ptr, len) -> state = 0; call host_now_ms()
        let mut f_start = Function::new([]);
        f_start.instruction(&Instruction::I32Const(0));
        f_start.instruction(&Instruction::GlobalSet(0));
        f_start.instruction(&Instruction::Call(0));
        f_start.instruction(&Instruction::Drop);
        f_start.instruction(&Instruction::End);
        code.function(&f_start);

        // guest_deliver(ptr, len) -> state = 1
        let mut f_deliver = Function::new([]);
        f_deliver.instruction(&Instruction::I32Const(1));
        f_deliver.instruction(&Instruction::GlobalSet(0));
        f_deliver.instruction(&Instruction::End);
        code.function(&f_deliver);

        // guest_poll() -> if state == 0 { (1024 << 32) | pending_len } else { (1100 << 32) | ready_len }
        let packed_pending = ((1024u64) << 32) | (pending_json.len() as u64);
        let packed_ready = ((1100u64) << 32) | (ready_json.len() as u64);
        let mut f_poll = Function::new([]);
        f_poll.instruction(&Instruction::GlobalGet(0));
        f_poll.instruction(&Instruction::I32Eqz);
        f_poll.instruction(&Instruction::If(wasm_encoder::BlockType::Result(
            ValType::I64,
        )));
        f_poll.instruction(&Instruction::I64Const(packed_pending as i64));
        f_poll.instruction(&Instruction::Else);
        f_poll.instruction(&Instruction::I64Const(packed_ready as i64));
        f_poll.instruction(&Instruction::End);
        f_poll.instruction(&Instruction::End);
        code.function(&f_poll);

        m.section(&code);

        let mut data = DataSection::new();
        data.active(0, &ConstExpr::i32_const(1024), pending_json);
        data.active(0, &ConstExpr::i32_const(1100), ready_json);
        m.section(&data);

        m.finish()
    }

    #[derive(Debug, Clone, Default)]
    struct ToyTarget {
        reqs_handled: u64,
        completed: u64,
    }

    impl Target for ToyTarget {
        type OpMeta = u64;

        fn next_op(&mut self, rng: &mut DetRng, _now_ms: i64) -> (Vec<u8>, u64, String) {
            let id = rng.next_u64() % 1000;
            (vec![id as u8], id, format!("op({id})"))
        }

        fn handle_req(
            &mut self,
            _worker_id: u64,
            _meta: &mut u64,
            _req_bytes: &[u8],
            _active_worker_ids: &[u64],
            _rng: &mut DetRng,
            _now_ms: i64,
            _step: u64,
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
            _worker_id: u64,
            meta: &u64,
            result_bytes: &[u8],
            step: u64,
            ledger: &mut PropertyLedger,
        ) -> String {
            self.completed += 1;
            ledger.always("toy_result_is_42", result_bytes == [42], step, || {
                format!("unexpected result {result_bytes:?}")
            });
            ledger.sometimes("toy_completed", true);
            format!("done op({meta})")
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
            format!("reqs={} done={}", self.reqs_handled, self.completed)
        }
    }

    #[test]
    fn core_instrumentation_snapshot_replay_and_explore() {
        let raw = build_toy_guest_wasm();
        let engine = DetEngine::from_raw_wasm(&raw).expect("instrument & compile toy wasm");
        assert!(engine.num_cov_sites >= 7);

        // Verify WorkerVm mutable global snapshot/restore works cleanly.
        let mut vm = WorkerVm::new(&engine, 1000.0).unwrap();
        vm.start(&[1], 1000.0, DEFAULT_STEP_FUEL).unwrap();
        let p1 = vm.poll(1000.0, DEFAULT_STEP_FUEL).unwrap();
        assert!(matches!(p1, RawPollOutcome::Pending(_)));
        let snap = vm.snapshot();
        assert!(snap.globals.len() >= 2);
        let mut restored = WorkerVm::restore(&engine, &snap, 1000.0).unwrap();
        restored
            .deliver(
                &crate::abi::RawDelivery {
                    req_id: 1,
                    resp: vec![1],
                },
                1000.0,
            )
            .unwrap();
        let p2 = restored.poll(1000.0, DEFAULT_STEP_FUEL).unwrap();
        assert!(matches!(p2, RawPollOutcome::Ready(ref b) if b == &[42]));

        // Verify Universe determinism + snapshot fork + replay.
        let mut u = Universe::new(
            engine.clone(),
            ToyTarget::default(),
            42,
            3,
            VmFaultConfig::default(),
        );
        for _ in 0..25 {
            u.tick().unwrap();
        }
        let usnap = u.snapshot();
        let mut branch = Universe::fork_from(engine.clone(), &usnap, 999).unwrap();
        for _ in 0..25 {
            branch.tick().unwrap();
        }
        let replayed =
            Universe::replay(engine.clone(), ToyTarget::default(), &branch.recipe()).unwrap();
        assert_eq!(branch.state_fingerprint(), replayed.state_fingerprint());
        assert_eq!(branch.trace, replayed.trace);

        // Verify multiverse explorer works generically on ToyTarget.
        let report = explore(
            &engine,
            &ToyTarget::default(),
            &ExploreConfig {
                root_seed: 1,
                branches: 6,
                steps_per_branch: 30,
                max_workers: 3,
                max_corpus: 8,
                vm_faults: VmFaultConfig::default(),
                stop_on_first_violation: false,
            },
        )
        .unwrap();
        assert!(report.findings.is_empty());
        assert!(report.unique_edges_hit > 0);
        assert!(report.unique_sites_hit > 0);
        assert!(*report.ledger.sometimes.get("toy_completed").unwrap_or(&0) > 0);
    }

    #[test]
    fn warm_isolate_pool_and_clock_skew_are_deterministic_across_fork_and_replay() {
        let raw = build_toy_guest_wasm();
        let engine = DetEngine::from_raw_wasm(&raw).unwrap();
        let faults = VmFaultConfig {
            worker_crash_permille: 20,
            clock_jump_permille: 50,
            clock_jump_range_ms: (1_000, 10_000),
            clock_skew_ms: 4_000,
            fuel_kill_permille: 15,
            warm_isolate_pool: 3,
        };

        let mut u = Universe::new(engine.clone(), ToyTarget::default(), 1337, 4, faults);
        for _ in 0..60 {
            u.tick().unwrap();
        }
        assert!(
            *u.ledger.sometimes.get("warm_isolate_reused").unwrap_or(&0) > 0,
            "expected warm isolates to be reused"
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
    }

    /// A toy target with a planted concurrency bug (fires only when >=2 workers
    /// overlap after >=3 completions) to self-test `explore()` + `replay()`.
    #[derive(Clone, Default)]
    struct PlantedBugTarget {
        inner: ToyTarget,
        concurrent_overlap_after_3: bool,
    }

    impl Target for PlantedBugTarget {
        type OpMeta = u64;

        fn next_op(&mut self, rng: &mut DetRng, now_ms: i64) -> (Vec<u8>, u64, String) {
            self.inner.next_op(rng, now_ms)
        }

        fn on_spawn_active(&mut self, active_metas: &[&u64], ledger: &mut PropertyLedger) {
            if active_metas.len() >= 2 && self.inner.completed >= 3 {
                self.concurrent_overlap_after_3 = true;
                ledger.sometimes("overlap_after_3", true);
            }
        }

        fn handle_req(
            &mut self,
            worker_id: u64,
            meta: &mut u64,
            req_bytes: &[u8],
            active_worker_ids: &[u64],
            rng: &mut DetRng,
            now_ms: i64,
            step: u64,
            ledger: &mut PropertyLedger,
        ) -> ReqHandled {
            self.inner.handle_req(
                worker_id,
                meta,
                req_bytes,
                active_worker_ids,
                rng,
                now_ms,
                step,
                ledger,
            )
        }

        fn on_complete(
            &mut self,
            worker_id: u64,
            meta: &u64,
            result_bytes: &[u8],
            step: u64,
            ledger: &mut PropertyLedger,
        ) -> String {
            self.inner
                .on_complete(worker_id, meta, result_bytes, step, ledger)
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
        let raw = build_toy_guest_wasm();
        let engine = DetEngine::from_raw_wasm(&raw).unwrap();

        let report = explore(
            &engine,
            &PlantedBugTarget::default(),
            &ExploreConfig {
                root_seed: 7,
                branches: 12,
                steps_per_branch: 40,
                max_workers: 3,
                max_corpus: 8,
                vm_faults: VmFaultConfig::default(),
                stop_on_first_violation: true,
            },
        )
        .unwrap();

        assert_eq!(report.findings.len(), 1);
        let finding = &report.findings[0];
        assert_eq!(finding.violation.property, "planted_race_bug");

        let replayed =
            Universe::replay(engine, PlantedBugTarget::default(), &finding.recipe).unwrap();
        assert_eq!(replayed.ledger.violations.len(), 1);
        assert_eq!(replayed.ledger.violations[0].property, "planted_race_bug");
        assert_eq!(replayed.ledger.violations[0].step, finding.violation.step);
    }
}
