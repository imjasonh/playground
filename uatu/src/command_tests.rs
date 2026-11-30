use crate::abi::{RawDelivery, RawPollOutcome};
use crate::command::CommandTarget;
use crate::explorer::{explore, ExploreConfig};
use crate::shrink::shrink;
use crate::sim::{SimConfig, Universe};
use crate::vm::{CommandOutput, DetEngine, GuestAbi, GuestVm, DEFAULT_STEP_FUEL};

const WASI: &str = "wasi_snapshot_preview1";

fn engine(wat_src: &str) -> DetEngine {
    DetEngine::from_raw_wasm(&wat::parse_str(wat_src).unwrap()).unwrap()
}

/// Runs a command guest that makes no host calls to completion.
fn run(engine: &DetEngine, stdin: &[u8], now_ms: f64) -> CommandOutput {
    let mut vm = GuestVm::new(engine, now_ms).unwrap();
    vm.start(stdin, now_ms, DEFAULT_STEP_FUEL).unwrap();
    match vm.poll(now_ms, DEFAULT_STEP_FUEL).unwrap() {
        RawPollOutcome::Ready(bytes) => CommandOutput::decode(&bytes).unwrap(),
        other => panic!("expected a finished command, got {other:?}"),
    }
}

/// Reads stdin, writes it reversed to stdout, and exits with its length.
fn reverse_wat() -> String {
    format!(
        r#"(module
  (import "{WASI}" "fd_read" (func $fd_read (param i32 i32 i32 i32) (result i32)))
  (import "{WASI}" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "{WASI}" "proc_exit" (func $proc_exit (param i32)))
  (memory (export "memory") 1)
  (func (export "_start")
    (local $n i32) (local $i i32)
    (i32.store (i32.const 0) (i32.const 100))
    (i32.store (i32.const 4) (i32.const 64))
    (drop (call $fd_read (i32.const 0) (i32.const 0) (i32.const 1) (i32.const 8)))
    (local.set $n (i32.load (i32.const 8)))
    (block $done
      (loop $next
        (br_if $done (i32.ge_u (local.get $i) (local.get $n)))
        (i32.store8
          (i32.sub (i32.add (i32.const 300) (local.get $n)) (i32.add (local.get $i) (i32.const 1)))
          (i32.load8_u (i32.add (i32.const 100) (local.get $i))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $next)))
    (i32.store (i32.const 0) (i32.const 300))
    (i32.store (i32.const 4) (local.get $n))
    (drop (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))
    (call $proc_exit (local.get $n))))"#
    )
}

#[test]
fn a_command_guest_reads_stdin_and_reports_its_output() {
    let engine = engine(&reverse_wat());
    assert_eq!(engine.abi(), GuestAbi::Command);
    let out = run(&engine, b"uatu", 0.0);
    assert_eq!(
        out,
        CommandOutput {
            exit_code: 4,
            stdout: b"utau".to_vec(),
            stderr: Vec::new(),
        }
    );
}

#[test]
fn the_wasi_clock_and_random_are_deterministic() {
    let wat_src = format!(
        r#"(module
  (import "{WASI}" "clock_time_get" (func $clock (param i32 i64 i32) (result i32)))
  (import "{WASI}" "random_get" (func $random (param i32 i32) (result i32)))
  (import "{WASI}" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (memory (export "memory") 1)
  (func (export "_start")
    (drop (call $clock (i32.const 1) (i64.const 0) (i32.const 100)))
    (drop (call $random (i32.const 108) (i32.const 8)))
    (i32.store (i32.const 0) (i32.const 100))
    (i32.store (i32.const 4) (i32.const 16))
    (drop (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))))"#
    );
    let engine = engine(&wat_src);
    let a = run(&engine, b"", 1_500.0);
    let b = run(&engine, b"", 1_500.0);
    assert_eq!(a, b);
    assert_eq!(a.exit_code, 0);
    let clock = u64::from_le_bytes(a.stdout[..8].try_into().unwrap());
    assert_eq!(clock, 1_500_000_000);
    assert_ne!(&a.stdout[8..], &[0u8; 8]);
}

#[test]
fn uatu_call_without_asyncify_is_a_load_error() {
    let wat_src = r#"(module
  (import "uatu" "call" (func $call (param i32 i32) (result i32)))
  (memory (export "memory") 1)
  (func (export "_start") (drop (call $call (i32.const 0) (i32.const 0)))))"#;
    let err = DetEngine::from_raw_wasm(&wat::parse_str(wat_src).unwrap())
        .err()
        .expect("loading should fail");
    assert!(err.contains("--asyncify"), "{err}");
}

/// A command guest, asyncified by hand the way `wasm-opt --asyncify`
/// would: it reads stdin, sends it with `uatu.call`, and traps when the
/// response starts with a byte below 0x40. The local `$n` lives across the
/// call, so it's saved in the Asyncify data while the guest is suspended.
fn asyncified_wat() -> String {
    format!(
        r#"(module
  (import "uatu" "call" (func $call (param i32 i32) (result i32)))
  (import "uatu" "read_response" (func $read (param i32)))
  (import "{WASI}" "fd_read" (func $fd_read (param i32 i32 i32 i32) (result i32)))
  (memory (export "memory") 1)
  (global $state (mut i32) (i32.const 0))
  (global $data (mut i32) (i32.const 0))
  (func (export "asyncify_start_unwind") (param i32)
    (global.set $state (i32.const 1)) (global.set $data (local.get 0)))
  (func (export "asyncify_stop_unwind") (global.set $state (i32.const 0)))
  (func (export "asyncify_start_rewind") (param i32)
    (global.set $state (i32.const 2)) (global.set $data (local.get 0)))
  (func (export "asyncify_stop_rewind") (global.set $state (i32.const 0)))
  (func (export "_start")
    (local $n i32) (local $len i32) (local $cur i32)
    (if (i32.eq (global.get $state) (i32.const 2))
      (then
        (local.set $cur (i32.sub (i32.load (global.get $data)) (i32.const 4)))
        (i32.store (global.get $data) (local.get $cur))
        (local.set $n (i32.load (local.get $cur))))
      (else
        (i32.store (i32.const 0) (i32.const 100))
        (i32.store (i32.const 4) (i32.const 64))
        (drop (call $fd_read (i32.const 0) (i32.const 0) (i32.const 1) (i32.const 8)))
        (local.set $n (i32.load (i32.const 8)))))
    (local.set $len (call $call (i32.const 100) (local.get $n)))
    (if (i32.eq (global.get $state) (i32.const 1))
      (then
        (local.set $cur (i32.load (global.get $data)))
        (i32.store (local.get $cur) (local.get $n))
        (i32.store (global.get $data) (i32.add (local.get $cur) (i32.const 4)))
        (return)))
    (if (i32.ne (local.get $len) (local.get $n)) (then unreachable))
    (call $read (i32.const 200))
    (if (i32.gt_u (local.get $len) (i32.const 0))
      (then (if (i32.lt_u (i32.load8_u (i32.const 200)) (i32.const 0x40))
        (then unreachable))))))"#
    )
}

#[test]
fn uatu_call_suspends_and_resumes_a_command_guest() {
    let engine = engine(&asyncified_wat());
    let mut vm = GuestVm::new(&engine, 0.0).unwrap();
    vm.start(b"hello", 0.0, DEFAULT_STEP_FUEL).unwrap();
    let RawPollOutcome::Pending(reqs) = vm.poll(0.0, DEFAULT_STEP_FUEL).unwrap() else {
        panic!("the guest should suspend in uatu.call");
    };
    assert_eq!(reqs, vec![(0, b"hello".to_vec())]);

    let mut resumed = GuestVm::restore(&engine, &vm.snapshot(), 0.0).unwrap();
    for vm in [&mut vm, &mut resumed] {
        vm.deliver(
            &RawDelivery {
                req_id: 0,
                resp: b"hello".to_vec(),
            },
            0.0,
        )
        .unwrap();
        let RawPollOutcome::Ready(bytes) = vm.poll(0.0, DEFAULT_STEP_FUEL).unwrap() else {
            panic!("the guest should finish after the response");
        };
        assert_eq!(CommandOutput::decode(&bytes).unwrap().exit_code, 0);
    }
}

#[test]
fn fuzzing_a_command_guest_finds_and_shrinks_a_trap() {
    let engine = engine(&asyncified_wat());
    let report = explore(
        &engine,
        &CommandTarget::default(),
        &ExploreConfig {
            root_seed: 3,
            branches: 8,
            steps_per_branch: 30,
            max_corpus: 4,
            sim: SimConfig::default(),
            quiet_ticks: 0,
            max_drain_ticks: 0,
            stop_on_first_violation: true,
        },
    )
    .unwrap();
    let finding = report.findings.first().expect("the trap should be found");
    assert_eq!(finding.violation.property, "no_guest_panic");

    let shrunk = shrink(
        &engine,
        &CommandTarget::default(),
        &finding.recipe,
        Some("no_guest_panic"),
        2_000,
    )
    .unwrap();
    let starts: Vec<&String> = shrunk
        .trace
        .iter()
        .filter(|l| l.contains(" spawn "))
        .collect();
    assert_eq!(starts.len(), 1, "{:#?}", shrunk.trace);
    assert!(
        starts[0].ends_with("spawn stdin[1]=00"),
        "{:#?}",
        shrunk.trace
    );
    assert!(
        shrunk.violation.detail.contains("unreachable"),
        "{}",
        shrunk.violation.detail
    );

    let replayed = Universe::replay(engine, CommandTarget::default(), &shrunk.recipe).unwrap();
    assert_eq!(replayed.ledger.violations[0], shrunk.violation);
}

#[test]
fn command_guests_cannot_be_nodes() {
    let engine = engine(&reverse_wat());
    let err = Universe::new(engine, CommandTarget::default(), 1, SimConfig::nodes(2))
        .err()
        .expect("nodes should be refused");
    assert!(err.contains("command guest"), "{err}");
}

/// Calls `poll_oneoff` with subscription pointer `subs`, event pointer
/// `events`, and count `n`, and exits with the errno.
fn poll_oneoff_errno(subs: u32, events: u32, n: u32) -> i32 {
    let wat_src = format!(
        r#"(module
  (import "{WASI}" "poll_oneoff" (func $poll (param i32 i32 i32 i32) (result i32)))
  (import "{WASI}" "proc_exit" (func $proc_exit (param i32)))
  (memory (export "memory") 1)
  (func (export "_start")
    (call $proc_exit
      (call $poll (i32.const {subs}) (i32.const {events}) (i32.const {n}) (i32.const 0)))))"#,
        subs = subs as i32,
        events = events as i32,
        n = n as i32,
    );
    run(&engine(&wat_src), b"", 0.0).exit_code
}

#[test]
fn poll_oneoff_rejects_bad_buffers_without_allocating() {
    const FAULT: i32 = 21;
    const INVAL: i32 = 28;
    assert_eq!(poll_oneoff_errno(0, 0, 0x7fff_ffff), FAULT);
    assert_eq!(poll_oneoff_errno(0xffff_ff00, 0, 1), FAULT);
    assert_eq!(poll_oneoff_errno(0, 0xffff_fff0, 1), FAULT);
    assert_eq!(poll_oneoff_errno(0, 0, 0), INVAL);
}
