//! Deterministic Wasm VM host built on `wasmtime`.
//!
//! Each guest instance is a [`GuestVm`] with:
//! - deterministic fuel metering (instruction counting + CPU-limit fault injection),
//! - canonical NaN arithmetic,
//! - virtual wall clock (`env::host_now_ms` and the WASI clocks),
//! - AFL-style edge-coverage bitmap (`uatu::cov_hit`),
//! - a deterministic WASI preview1 shim (see [`crate::wasi`]),
//! - exact snapshot/restore of linear memory, all mutable Wasm globals, and
//!   host-side state.
//!
//! A guest speaks one of two ABIs ([`GuestAbi`]). A poll guest exports
//! `guest_start`, `guest_deliver`, and `guest_poll`. A command guest is an
//! ordinary WASI program: it reads its operation from stdin, makes host
//! calls with `uatu.call`, and its exit code and output are the result.
//!
//! Any guest can also draw values from the universe's [`Choices`] with
//! `uatu.draw` and report properties with `uatu.assert`. Neither suspends
//! the guest, so a program that can't be asyncified, such as a Go program,
//! can call them.

use crate::abi::{RawDelivery, RawPollOutcome};
use crate::choices::Choices;
use crate::instrument::{instrument_wasm, FuncCovInfo, InstrumentedWasm};
use crate::wasi::{self, ProcExit, WasiState};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use wasmtime::{
    Caller, Config, Engine, FuncType, Global, Linker, Memory, Module, Store, Trap, TypedFunc, Val,
    WasmBacktraceDetails,
};

/// Size of the per-VM AFL-style edge-coverage bitmap (must be a power of 2).
pub const COV_MAP_SIZE: usize = 1 << 14;
const COV_MAP_MASK: usize = COV_MAP_SIZE - 1;

/// Default generous fuel budget per poll step (can be lowered to inject CPU OOMs).
pub const DEFAULT_STEP_FUEL: u64 = 50_000_000;

/// Bytes the host adds to a command guest's memory for Asyncify to save
/// its stack in while a `uatu.call` is suspended.
const ASYNCIFY_STACK_BYTES: u32 = 64 * 1024;

const ASYNCIFY_HINT: &str = "run `wasm-opt --asyncify --pass-arg=asyncify-imports@uatu.call` \
     on the guest, then `uatu instrument`";

/// How the host drives a guest.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GuestAbi {
    /// Exports `guest_alloc`, `guest_dealloc`, `guest_start`,
    /// `guest_deliver`, and `guest_poll`. One instance can run many
    /// operations.
    Poll,
    /// A WASI command that exports `_start`. Each instance runs one
    /// operation.
    Command,
}

/// Result of a command guest's operation, JSON-encoded in
/// [`RawPollOutcome::Ready`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CommandOutput {
    pub exit_code: i32,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

impl CommandOutput {
    pub fn decode(bytes: &[u8]) -> Result<Self, String> {
        serde_json::from_slice(bytes).map_err(|e| format!("invalid CommandOutput json: {e}"))
    }
}

/// Which kind of property a `uatu.assert` call reports.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AssertKind {
    Always,
    Sometimes,
}

/// One `uatu.assert` call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GuestAssertion {
    pub kind: AssertKind,
    pub name: String,
    pub ok: bool,
    pub detail: String,
}

/// Longest assertion name or detail the host keeps, in bytes.
const MAX_ASSERT_TEXT: usize = 4096;

/// Defines the `env` and `uatu` host functions, and returns their
/// `(module, name)` pairs.
fn define_host(
    linker: &mut Linker<VmStoreData>,
) -> Result<Vec<(&'static str, &'static str)>, String> {
    let mut defined = Vec::new();
    let err = |module: &str, name: &str, e: wasmtime::Error| format!("link {module}.{name}: {e}");
    let (m, n) = ("env", "host_now_ms");
    linker
        .func_wrap(m, n, |caller: Caller<'_, VmStoreData>| caller.data().now_ms)
        .map_err(|e| err(m, n, e))?;
    defined.push((m, n));
    let (m, n) = ("uatu", "cov_hit");
    linker
        .func_wrap(m, n, |mut caller: Caller<'_, VmStoreData>, site_id: i32| {
            caller.data_mut().record_site(site_id as u32);
        })
        .map_err(|e| err(m, n, e))?;
    defined.push((m, n));
    let (m, n) = ("uatu", "call");
    linker
        .func_wrap(m, n, uatu_call)
        .map_err(|e| err(m, n, e))?;
    defined.push((m, n));
    let (m, n) = ("uatu", "read_response");
    linker
        .func_wrap(m, n, uatu_read_response)
        .map_err(|e| err(m, n, e))?;
    defined.push((m, n));
    let (m, n) = ("uatu", "draw");
    linker
        .func_wrap(m, n, uatu_draw)
        .map_err(|e| err(m, n, e))?;
    defined.push((m, n));
    let (m, n) = ("uatu", "assert");
    linker
        .func_wrap(m, n, uatu_assert)
        .map_err(|e| err(m, n, e))?;
    defined.push((m, n));
    Ok(defined)
}

/// The `(module, name)` imports that a guest VM implements: the `env` and
/// `uatu` host functions and the implemented part of the WASI shim. A guest
/// VM answers other `wasi_snapshot_preview1` functions with `ENOSYS` and
/// traps on any other import when it is called. Each maps to its function
/// type in `engine`.
pub fn defined_imports(
    engine: &Engine,
) -> Result<BTreeMap<(&'static str, &'static str), FuncType>, String> {
    let mut linker = Linker::new(engine);
    let mut names: BTreeSet<_> = define_host(&mut linker)?.into_iter().collect();
    names.extend(
        wasi::define_shim(&mut linker)?
            .into_iter()
            .map(|name| (wasi::MODULE, name)),
    );
    let mut store = Store::new(engine, VmStoreData::new(0.0, 0));
    names
        .into_iter()
        .map(|(m, n)| {
            let ty = linker
                .get(&mut store, m, n)
                .and_then(|e| e.into_func())
                .ok_or_else(|| format!("{m}.{n} is not a defined function"))?
                .ty(&store);
            Ok(((m, n), ty))
        })
        .collect()
}

/// Shared, immutable deterministic Wasm engine and compiled guest module.
#[derive(Clone)]
pub struct DetEngine {
    engine: Engine,
    module: Module,
    linker: Arc<Linker<VmStoreData>>,
    abi: GuestAbi,
    asyncify: bool,
    args: Arc<[Vec<u8>]>,
    env: Arc<[Vec<u8>]>,
    pub num_cov_sites: u32,
    pub cov_funcs: Arc<Vec<FuncCovInfo>>,
}

impl DetEngine {
    /// Load, instrument, and compile a guest `.wasm` file from disk.
    pub fn from_wasm_file(path: impl AsRef<std::path::Path>) -> Result<Self, String> {
        let p = path.as_ref();
        let raw = std::fs::read(p)
            .map_err(|e| format!("failed to read guest wasm at {}: {e}", p.display()))?;
        Self::from_raw_wasm(&raw)
    }

    /// Instrument and compile an arbitrary `uatu` guest Wasm module.
    pub fn from_raw_wasm(raw_wasm: &[u8]) -> Result<Self, String> {
        let InstrumentedWasm {
            bytes,
            num_sites,
            funcs,
        } = instrument_wasm(raw_wasm)?;
        Self::compile(&bytes, num_sites, funcs)
    }

    /// Compiles a guest without coverage instrumentation, for runs that
    /// don't steer by coverage. Coverage calls cost fuel and time at every
    /// branch.
    ///
    /// Instrumentation also exports the guest's mutable globals, so a
    /// snapshot of a VM from this engine holds its memory and host state
    /// but no globals. Don't fork such a VM.
    pub fn without_coverage(raw_wasm: &[u8]) -> Result<Self, String> {
        Self::compile(raw_wasm, 0, Vec::new())
    }

    fn compile(bytes: &[u8], num_sites: u32, funcs: Vec<FuncCovInfo>) -> Result<Self, String> {
        let mut cfg = Config::new();
        cfg.consume_fuel(true);
        cfg.cranelift_nan_canonicalization(true);
        // Relaxed SIMD may otherwise give different results on x86-64 and
        // AArch64, so a recipe saved on one wouldn't replay on the other.
        cfg.relaxed_simd_deterministic(true);
        // Trap messages go into traces, so they can't depend on the
        // environment, as `WASMTIME_BACKTRACE_DETAILS` would make them.
        cfg.wasm_backtrace_details(WasmBacktraceDetails::Disable);

        let engine = Engine::new(&cfg).map_err(|e| format!("wasmtime engine error: {e}"))?;
        let module =
            Module::new(&engine, bytes).map_err(|e| format!("wasmtime module error: {e}"))?;

        let exports = |name: &str| module.get_export(name).is_some();
        let abi = if exports("guest_poll") {
            GuestAbi::Poll
        } else if exports("_start") {
            GuestAbi::Command
        } else {
            return Err(
                "guest exports neither `guest_poll` (poll ABI) nor `_start` (WASI command)".into(),
            );
        };
        let asyncify = [
            "asyncify_start_unwind",
            "asyncify_stop_unwind",
            "asyncify_start_rewind",
            "asyncify_stop_rewind",
        ]
        .into_iter()
        .all(exports);
        let imports_call = module
            .imports()
            .any(|i| i.module() == "uatu" && i.name() == "call");
        if imports_call && (abi != GuestAbi::Command || !asyncify) {
            return Err(format!(
                "guest imports `uatu.call`, which needs a command guest with Asyncify: {ASYNCIFY_HINT}"
            ));
        }

        let mut linker: Linker<VmStoreData> = Linker::new(&engine);
        define_host(&mut linker)?;
        wasi::add_to_linker(&mut linker, &module)?;
        linker
            .define_unknown_imports_as_traps(&module)
            .map_err(|e| format!("link unknown imports: {e}"))?;

        Ok(Self {
            engine,
            module,
            linker: Arc::new(linker),
            abi,
            asyncify,
            args: Arc::new([]),
            env: Arc::new([]),
            num_cov_sites: num_sites,
            cov_funcs: Arc::new(funcs),
        })
    }

    pub fn abi(&self) -> GuestAbi {
        self.abi
    }

    /// Sets the command-line arguments that guests see. The first is the
    /// program name; with none, guests see the name `guest` alone.
    pub fn with_args(mut self, args: &[String]) -> Self {
        self.args = nul_terminated(args);
        self
    }

    /// Sets the environment that guests see, as `NAME=VALUE` entries.
    pub fn with_env(mut self, env: &[String]) -> Self {
        self.env = nul_terminated(env);
        self
    }
}

fn nul_terminated(strings: &[String]) -> Arc<[Vec<u8>]> {
    strings
        .iter()
        .map(|s| {
            let mut b = s.as_bytes().to_vec();
            b.push(0);
            b
        })
        .collect()
}

/// Where a command guest is in its one operation.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
enum Phase {
    /// No operation yet.
    #[default]
    Idle,
    /// Started; `_start` runs at the next poll.
    Started,
    /// `uatu.call` began unwinding the guest's stack.
    Unwinding,
    /// Waiting for a response to `request`.
    Suspended,
    /// A response arrived; the next poll rewinds into `uatu.call`.
    Delivered,
    /// Rewinding the guest's stack back into `uatu.call`.
    Rewinding,
    /// `_start` returned or the guest called `proc_exit`.
    Finished(i32),
}

/// Command ABI state, kept in the store so host functions can reach it.
#[derive(Debug, Clone, Default)]
struct CommandState {
    phase: Phase,
    request: Option<(u64, Vec<u8>)>,
    response: Vec<u8>,
    next_req_id: u64,
    asyncify_data: u32,
}

/// Host state attached to one `wasmtime::Store`.
pub struct VmStoreData {
    pub now_ms: f64,
    prev_loc: u32,
    /// Asyncify replays guest code while it unwinds and rewinds; that code
    /// didn't run in the guest's terms, so it records no coverage.
    suppress_cov: bool,
    pub(crate) wasi: WasiState,
    cmd: CommandState,
    /// The universe's choices, lent to the VM for one call into the guest.
    choices: Option<Choices>,
    /// `uatu.assert` calls since the last `drain_guest_events()`.
    assertions: Vec<GuestAssertion>,
    /// `uatu.draw` calls since the last `drain_guest_events()`.
    draws: u64,
    /// How many `uatu.draw` calls may run before the next drain; the next
    /// one traps with [`VmTrap::DrawLimit`].
    draw_limit: u64,
    /// The values `uatu.draw` returned, when [`GuestVm::log_draws`] asked
    /// for them.
    drawn: Option<Vec<u64>>,
    /// Edges hit since the last `drain_edges()` call.
    cov_bitmap: Vec<u8>,
    /// Indices of non-zero entries in `cov_bitmap` for O(touched) draining.
    touched_edges: Vec<u16>,
    /// Sites hit since the last `drain_sites()` call.
    hit_sites: Vec<bool>,
    /// Indices of `true` entries in `hit_sites` for O(touched) draining.
    touched_sites: Vec<u32>,
}

impl VmStoreData {
    fn new(now_ms: f64, num_sites: u32) -> Self {
        Self {
            now_ms,
            prev_loc: 0,
            suppress_cov: false,
            wasi: WasiState::default(),
            cmd: CommandState::default(),
            choices: None,
            assertions: Vec::new(),
            draws: 0,
            draw_limit: u64::MAX,
            drawn: None,
            cov_bitmap: vec![0u8; COV_MAP_SIZE],
            touched_edges: Vec::new(),
            hit_sites: vec![false; num_sites as usize + 1],
            touched_sites: Vec::new(),
        }
    }

    #[inline]
    fn record_site(&mut self, site_id: u32) {
        if self.suppress_cov {
            return;
        }
        let s_idx = site_id as usize;
        if s_idx < self.hit_sites.len() && !self.hit_sites[s_idx] {
            self.hit_sites[s_idx] = true;
            self.touched_sites.push(site_id);
        }
        let edge = ((self.prev_loc ^ site_id) as usize) & COV_MAP_MASK;
        let slot = &mut self.cov_bitmap[edge];
        if *slot == 0 {
            self.touched_edges.push(edge as u16);
        }
        *slot = slot.saturating_add(1);
        self.prev_loc = site_id >> 1;
    }

    fn drain_edges(&mut self) -> Vec<(u16, u8)> {
        let mut out = Vec::with_capacity(self.touched_edges.len());
        for edge in self.touched_edges.drain(..) {
            let count = self.cov_bitmap[edge as usize];
            self.cov_bitmap[edge as usize] = 0;
            out.push((edge, count));
        }
        out
    }

    fn drain_sites(&mut self) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.touched_sites.len());
        for site in self.touched_sites.drain(..) {
            self.hit_sites[site as usize] = false;
            out.push(site);
        }
        out
    }
}

fn guest_func<P, R>(
    caller: &mut Caller<'_, VmStoreData>,
    name: &str,
) -> wasmtime::Result<TypedFunc<P, R>>
where
    P: wasmtime::WasmParams,
    R: wasmtime::WasmResults,
{
    caller
        .get_export(name)
        .and_then(|e| e.into_func())
        .ok_or_else(|| wasmtime::Error::msg(format!("guest has no `{name}` export")))?
        .typed(&*caller)
}

/// `uatu.call(ptr, len) -> i32`: sends the request at `ptr..ptr+len` to the
/// target and returns the response's length. The guest then copies the
/// response out with `uatu.read_response`.
///
/// The first time through, it saves the request and starts an Asyncify
/// unwind so `_start` returns to the host. When the response arrives, the
/// host rewinds into this call, which then returns.
fn uatu_call(mut caller: Caller<'_, VmStoreData>, ptr: i32, len: i32) -> wasmtime::Result<i32> {
    if caller.data().cmd.phase == Phase::Rewinding {
        guest_func::<(), ()>(&mut caller, "asyncify_stop_rewind")?.call(&mut caller, ())?;
        let store = caller.data_mut();
        store.cmd.phase = Phase::Started;
        store.suppress_cov = false;
        return Ok(store.cmd.response.len() as i32);
    }
    let mem = caller
        .get_export("memory")
        .and_then(|e| e.into_memory())
        .ok_or_else(|| wasmtime::Error::msg("guest has no `memory` export"))?;
    let start = ptr as u32 as usize;
    let request = mem
        .data(&caller)
        .get(start..start + len as u32 as usize)
        .ok_or_else(|| wasmtime::Error::msg(format!("uatu.call out of bounds: {ptr}+{len}")))?
        .to_vec();
    // `GuestVm::new` checked that the stack fits below 4 GiB.
    let data = caller.data().cmd.asyncify_data;
    let header = [
        (data + 8).to_le_bytes(),
        (data + ASYNCIFY_STACK_BYTES).to_le_bytes(),
    ]
    .concat();
    mem.write(&mut caller, data as usize, &header)?;
    let store = caller.data_mut();
    let id = store.cmd.next_req_id;
    store.cmd.next_req_id += 1;
    store.cmd.request = Some((id, request));
    store.cmd.phase = Phase::Unwinding;
    store.suppress_cov = true;
    guest_func::<i32, ()>(&mut caller, "asyncify_start_unwind")?.call(&mut caller, data as i32)?;
    Ok(0)
}

/// `uatu.read_response(dst)`: copies the last `uatu.call` response to `dst`.
fn uatu_read_response(mut caller: Caller<'_, VmStoreData>, dst: i32) -> wasmtime::Result<()> {
    let mem = caller
        .get_export("memory")
        .and_then(|e| e.into_memory())
        .ok_or_else(|| wasmtime::Error::msg("guest has no `memory` export"))?;
    let response = std::mem::take(&mut caller.data_mut().cmd.response);
    mem.write(&mut caller, dst as u32 as usize, &response)
        .map_err(|e| wasmtime::Error::msg(format!("uatu.read_response: {e}")))?;
    caller.data_mut().cmd.response = response;
    Ok(())
}

/// `uatu.draw(bound) -> u64`: a value in `[0, bound)`, or any `u64` when
/// `bound` is 0, drawn from the universe's choices so that the shrinker
/// can make it smaller. A VM run outside a universe draws from its WASI
/// generator. Traps once the VM's draw limit is spent.
fn uatu_draw(mut caller: Caller<'_, VmStoreData>, bound: i64) -> wasmtime::Result<i64> {
    let data = caller.data_mut();
    if data.draws >= data.draw_limit {
        return Err(wasmtime::Error::new(DrawLimit));
    }
    data.draws += 1;
    let bound = bound as u64;
    let v = match data.choices.as_mut() {
        Some(choices) => choices.draw(bound),
        None => {
            let r = data.wasi.next_random();
            if bound == 0 {
                r
            } else {
                r % bound
            }
        }
    };
    if let Some(drawn) = data.drawn.as_mut() {
        drawn.push(v);
    }
    Ok(v as i64)
}

/// The error `uatu.draw` traps with when the VM's draw limit is spent.
#[derive(Debug)]
struct DrawLimit;

impl std::fmt::Display for DrawLimit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "uatu.draw passed the draw limit")
    }
}

impl std::error::Error for DrawLimit {}

/// `uatu.assert(kind, name_ptr, name_len, ok, detail_ptr, detail_len)`:
/// records an `always` (kind 0) or `sometimes` (kind 1) assertion.
fn uatu_assert(
    mut caller: Caller<'_, VmStoreData>,
    kind: i32,
    name_ptr: i32,
    name_len: i32,
    ok: i32,
    detail_ptr: i32,
    detail_len: i32,
) -> wasmtime::Result<()> {
    let kind = match kind {
        0 => AssertKind::Always,
        1 => AssertKind::Sometimes,
        other => {
            return Err(wasmtime::Error::msg(format!(
                "uatu.assert: bad kind {other}"
            )))
        }
    };
    let mem = caller
        .get_export("memory")
        .and_then(|e| e.into_memory())
        .ok_or_else(|| wasmtime::Error::msg("guest has no `memory` export"))?;
    let text = |ptr: i32, len: i32| -> wasmtime::Result<String> {
        let start = ptr as u32 as usize;
        let len = (len as u32 as usize).min(MAX_ASSERT_TEXT);
        let bytes = mem.data(&caller).get(start..start + len).ok_or_else(|| {
            wasmtime::Error::msg(format!("uatu.assert out of bounds: {ptr}+{len}"))
        })?;
        Ok(String::from_utf8_lossy(bytes).into_owned())
    };
    let assertion = GuestAssertion {
        kind,
        name: text(name_ptr, name_len)?,
        ok: ok != 0,
        detail: text(detail_ptr, detail_len)?,
    };
    caller.data_mut().assertions.push(assertion);
    Ok(())
}

/// Serializable value of a mutable Wasm global.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GlobalVal {
    I32(i32),
    I64(i64),
    F32(u32),
    F64(u64),
}

/// Pure-data snapshot of a single guest VM's complete mutable state.
#[derive(Debug, Clone)]
pub struct GuestSnapshot {
    pub memory: Vec<u8>,
    pub globals: Vec<(String, GlobalVal)>,
    pub prev_loc: u32,
    pub fuel_used: u64,
    wasi: WasiState,
    cmd: CommandState,
}

/// Failure modes when executing a guest VM step.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VmTrap {
    OutOfFuel,
    /// The guest called `uatu.draw` more times than
    /// [`GuestVm::set_draw_limit`] allowed.
    DrawLimit,
    Trap(String),
}

impl std::fmt::Display for VmTrap {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            VmTrap::OutOfFuel => write!(f, "guest out of fuel (CPU limit)"),
            VmTrap::DrawLimit => write!(f, "guest passed the draw limit"),
            VmTrap::Trap(s) => write!(f, "guest trap: {s}"),
        }
    }
}

#[derive(Clone)]
struct PollFuncs {
    alloc: TypedFunc<u32, u32>,
    dealloc: TypedFunc<(u32, u32), ()>,
    start: TypedFunc<(u32, u32), ()>,
    deliver: TypedFunc<(u32, u32), ()>,
    poll: TypedFunc<(), u64>,
}

#[derive(Clone)]
struct CommandFuncs {
    start: TypedFunc<(), ()>,
    /// `asyncify_start_rewind` and `asyncify_stop_unwind`, when the guest
    /// was asyncified.
    asyncify: Option<(TypedFunc<i32, ()>, TypedFunc<(), ()>)>,
}

#[derive(Clone)]
enum Entry {
    Poll(PollFuncs),
    Command(CommandFuncs),
}

/// One isolated deterministic guest Wasm instance.
pub struct GuestVm {
    store: Store<VmStoreData>,
    memory: Memory,
    mutable_globals: Vec<(String, Global)>,
    entry: Entry,
    pub fuel_used: u64,
}

fn typed<P, R>(
    instance: &wasmtime::Instance,
    store: &mut Store<VmStoreData>,
    name: &str,
) -> Result<TypedFunc<P, R>, String>
where
    P: wasmtime::WasmParams,
    R: wasmtime::WasmResults,
{
    instance
        .get_typed_func::<P, R>(store, name)
        .map_err(|e| format!("{name}: {e}"))
}

impl GuestVm {
    /// Instantiate a fresh guest VM.
    pub fn new(engine: &DetEngine, now_ms: f64) -> Result<Self, String> {
        let mut store = Store::new(
            &engine.engine,
            VmStoreData::new(now_ms, engine.num_cov_sites),
        );
        store.data_mut().wasi.args = engine.args.clone();
        store.data_mut().wasi.env = engine.env.clone();
        store
            .set_fuel(DEFAULT_STEP_FUEL)
            .map_err(|e| format!("set_fuel: {e}"))?;
        let instance = engine
            .linker
            .instantiate(&mut store, &engine.module)
            .map_err(|e| format!("instantiate guest: {e}"))?;

        let memory = instance
            .get_memory(&mut store, "memory")
            .ok_or("guest missing exported `memory`")?;

        let mut mutable_globals = Vec::new();
        for export in engine.module.exports() {
            if export.name().starts_with("__omni_g_") {
                if let Some(g) = instance.get_global(&mut store, export.name()) {
                    mutable_globals.push((export.name().to_string(), g));
                }
            }
        }

        let entry = match engine.abi {
            GuestAbi::Poll => Entry::Poll(PollFuncs {
                alloc: typed(&instance, &mut store, "guest_alloc")?,
                dealloc: typed(&instance, &mut store, "guest_dealloc")?,
                start: typed(&instance, &mut store, "guest_start")?,
                deliver: typed(&instance, &mut store, "guest_deliver")?,
                poll: typed(&instance, &mut store, "guest_poll")?,
            }),
            GuestAbi::Command => {
                let asyncify = if engine.asyncify {
                    let pages = memory
                        .grow(&mut store, u64::from(ASYNCIFY_STACK_BYTES.div_ceil(65536)))
                        .map_err(|e| format!("grow memory for the Asyncify stack: {e}"))?;
                    let data = u32::try_from(pages * 65536)
                        .ok()
                        .filter(|d| d.checked_add(ASYNCIFY_STACK_BYTES).is_some())
                        .ok_or("no room below 4 GiB for the Asyncify stack")?;
                    store.data_mut().cmd.asyncify_data = data;
                    Some((
                        typed(&instance, &mut store, "asyncify_start_rewind")?,
                        typed(&instance, &mut store, "asyncify_stop_unwind")?,
                    ))
                } else {
                    None
                };
                Entry::Command(CommandFuncs {
                    start: typed(&instance, &mut store, "_start")?,
                    asyncify,
                })
            }
        };

        Ok(Self {
            store,
            memory,
            mutable_globals,
            entry,
            fuel_used: 0,
        })
    }

    /// Reports whether this instance can run another operation after one
    /// completes, as a warm instance on a serverless platform does.
    pub fn reusable(&self) -> bool {
        matches!(self.entry, Entry::Poll(_))
    }

    /// Capture an exact, pure-data snapshot of this guest VM.
    pub fn snapshot(&mut self) -> GuestSnapshot {
        let memory = self.memory.data(&self.store).to_vec();
        let mut globals = Vec::with_capacity(self.mutable_globals.len());
        for (name, g) in &self.mutable_globals {
            let val = match g.get(&mut self.store) {
                Val::I32(v) => GlobalVal::I32(v),
                Val::I64(v) => GlobalVal::I64(v),
                Val::F32(v) => GlobalVal::F32(v),
                Val::F64(v) => GlobalVal::F64(v),
                other => panic!("unsupported mutable global type in {name}: {other:?}"),
            };
            globals.push((name.clone(), val));
        }
        let data = self.store.data();
        GuestSnapshot {
            memory,
            globals,
            prev_loc: data.prev_loc,
            fuel_used: self.fuel_used,
            wasi: data.wasi.clone(),
            cmd: data.cmd.clone(),
        }
    }

    /// Restore a guest VM from a previously captured [`GuestSnapshot`].
    pub fn restore(engine: &DetEngine, snap: &GuestSnapshot, now_ms: f64) -> Result<Self, String> {
        let mut vm = Self::new(engine, now_ms)?;

        // Grow linear memory to match snapshot size.
        let cur_bytes = vm.memory.data(&vm.store).len();
        if snap.memory.len() > cur_bytes {
            let extra_bytes = snap.memory.len() - cur_bytes;
            let extra_pages = extra_bytes.div_ceil(65536) as u64;
            vm.memory
                .grow(&mut vm.store, extra_pages)
                .map_err(|e| format!("memory grow during restore: {e}"))?;
        }
        vm.memory.data_mut(&mut vm.store)[..snap.memory.len()].copy_from_slice(&snap.memory);

        // Restore all mutable globals.
        if vm.mutable_globals.len() != snap.globals.len() {
            return Err(format!(
                "snapshot has {} globals, but the guest exports {}",
                snap.globals.len(),
                vm.mutable_globals.len()
            ));
        }
        for ((name, g), (snap_name, snap_val)) in vm.mutable_globals.iter().zip(snap.globals.iter())
        {
            if name != snap_name {
                return Err(format!("snapshot global {snap_name} doesn't match {name}"));
            }
            let val = match *snap_val {
                GlobalVal::I32(v) => Val::I32(v),
                GlobalVal::I64(v) => Val::I64(v),
                GlobalVal::F32(v) => Val::F32(v),
                GlobalVal::F64(v) => Val::F64(v),
            };
            g.set(&mut vm.store, val)
                .map_err(|e| format!("restore global {name}: {e}"))?;
        }

        let data = vm.store.data_mut();
        data.prev_loc = snap.prev_loc;
        data.wasi = snap.wasi.clone();
        data.cmd = snap.cmd.clone();
        vm.fuel_used = snap.fuel_used;
        Ok(vm)
    }

    /// Drain edge-coverage hits recorded since the last drain.
    pub fn drain_edges(&mut self) -> Vec<(u16, u8)> {
        self.store.data_mut().drain_edges()
    }

    /// Drain unique site IDs hit since the last drain.
    pub fn drain_sites(&mut self) -> Vec<u32> {
        self.store.data_mut().drain_sites()
    }

    /// Lends `choices` to the guest's `uatu.draw` calls until
    /// [`Self::take_choices`].
    pub fn lend_choices(&mut self, choices: Choices) {
        self.store.data_mut().choices = Some(choices);
    }

    /// Takes back the choices that [`Self::lend_choices`] lent.
    pub fn take_choices(&mut self) -> Option<Choices> {
        self.store.data_mut().choices.take()
    }

    /// Lets the guest call `uatu.draw` `limit` more times before the next
    /// [`Self::drain_guest_events`]. The call after that traps with
    /// [`VmTrap::DrawLimit`].
    pub fn set_draw_limit(&mut self, limit: u64) {
        self.store.data_mut().draw_limit = limit;
    }

    /// Makes the VM keep the values `uatu.draw` returns, for
    /// [`Self::take_drawn`].
    pub fn log_draws(&mut self) {
        self.store.data_mut().drawn.get_or_insert_with(Vec::new);
    }

    /// Takes the values `uatu.draw` returned since the last call, when
    /// [`Self::log_draws`] asked for them.
    pub fn take_drawn(&mut self) -> Vec<u64> {
        self.store
            .data_mut()
            .drawn
            .as_mut()
            .map(std::mem::take)
            .unwrap_or_default()
    }

    /// Seeds the generator behind the guest's WASI `random_get`.
    pub fn seed_random(&mut self, seed: u64) {
        self.store.data_mut().wasi.seed_random(seed);
    }

    /// Drains the `uatu.assert` calls and the count of `uatu.draw` calls
    /// made since the last drain.
    pub fn drain_guest_events(&mut self) -> (Vec<GuestAssertion>, u64) {
        let data = self.store.data_mut();
        (
            std::mem::take(&mut data.assertions),
            std::mem::take(&mut data.draws),
        )
    }

    fn write_guest_bytes(&mut self, f: &PollFuncs, bytes: &[u8]) -> Result<(u32, u32), VmTrap> {
        let len = bytes.len() as u32;
        let ptr = f.alloc.call(&mut self.store, len).map_err(classify_trap)?;
        let mem = self.memory.data_mut(&mut self.store);
        let start = ptr as usize;
        mem.get_mut(start..start + bytes.len())
            .ok_or_else(|| VmTrap::Trap(format!("guest_alloc returned out-of-bounds {ptr}")))?
            .copy_from_slice(bytes);
        Ok((ptr, len))
    }

    fn with_fuel<T>(
        &mut self,
        now_ms: f64,
        fuel_budget: u64,
        f: impl FnOnce(&mut Self) -> Result<T, VmTrap>,
    ) -> Result<T, VmTrap> {
        self.store.data_mut().now_ms = now_ms;
        self.store
            .set_fuel(fuel_budget)
            .map_err(|e| VmTrap::Trap(e.to_string()))?;
        let res = f(self);
        let remaining = self.store.get_fuel().unwrap_or(0);
        self.fuel_used += fuel_budget.saturating_sub(remaining);
        res
    }

    /// Start a new opaque operation payload inside this guest VM. A command
    /// guest gets the payload as stdin and runs at the next [`Self::poll`].
    pub fn start(&mut self, op_bytes: &[u8], now_ms: f64, fuel_budget: u64) -> Result<(), VmTrap> {
        let f = match &self.entry {
            Entry::Poll(f) => f.clone(),
            Entry::Command(_) => {
                let data = self.store.data_mut();
                if data.cmd.phase != Phase::Idle {
                    return Err(VmTrap::Trap(
                        "a command guest runs one operation per instance".into(),
                    ));
                }
                data.wasi.stdin = op_bytes.to_vec();
                data.wasi.stdin_pos = 0;
                data.cmd.phase = Phase::Started;
                return Ok(());
            }
        };
        self.with_fuel(now_ms, fuel_budget, |vm| {
            let (ptr, len) = vm.write_guest_bytes(&f, op_bytes)?;
            let r = f
                .start
                .call(&mut vm.store, (ptr, len))
                .map_err(classify_trap);
            let _ = f.dealloc.call(&mut vm.store, (ptr, len));
            r
        })
    }

    /// Deliver a [`RawDelivery`] to a suspended guest VM.
    pub fn deliver(&mut self, delivery: &RawDelivery, now_ms: f64) -> Result<(), VmTrap> {
        let f = match &self.entry {
            Entry::Poll(f) => f.clone(),
            Entry::Command(_) => {
                let cmd = &mut self.store.data_mut().cmd;
                let expected = cmd.request.as_ref().map(|(id, _)| *id);
                if cmd.phase != Phase::Suspended || expected != Some(delivery.req_id) {
                    return Err(VmTrap::Trap(format!(
                        "unexpected delivery for request {} (waiting on {expected:?})",
                        delivery.req_id
                    )));
                }
                cmd.request = None;
                cmd.response = delivery.resp.clone();
                cmd.phase = Phase::Delivered;
                return Ok(());
            }
        };
        let encoded = serde_json::to_vec(delivery).expect("serialize RawDelivery");
        self.with_fuel(now_ms, DEFAULT_STEP_FUEL, |vm| {
            let (ptr, len) = vm.write_guest_bytes(&f, &encoded)?;
            let r = f
                .deliver
                .call(&mut vm.store, (ptr, len))
                .map_err(classify_trap);
            let _ = f.dealloc.call(&mut vm.store, (ptr, len));
            r
        })
    }

    /// Poll the guest VM once until it suspends on hostcalls or finishes.
    pub fn poll(&mut self, now_ms: f64, fuel_budget: u64) -> Result<RawPollOutcome, VmTrap> {
        self.with_fuel(now_ms, fuel_budget, |vm| match vm.entry.clone() {
            Entry::Poll(f) => vm.poll_guest(&f),
            Entry::Command(f) => vm.run_command(&f),
        })
    }

    fn poll_guest(&mut self, f: &PollFuncs) -> Result<RawPollOutcome, VmTrap> {
        let packed = f.poll.call(&mut self.store, ()).map_err(classify_trap)?;
        let ptr = (packed >> 32) as u32;
        let len = (packed & 0xffff_ffff) as u32;
        let bytes = self
            .memory
            .data(&self.store)
            .get(ptr as usize..ptr as usize + len as usize)
            .ok_or_else(|| VmTrap::Trap(format!("guest_poll returned out-of-bounds {ptr}+{len}")))?
            .to_vec();
        let _ = f.dealloc.call(&mut self.store, (ptr, len));
        serde_json::from_slice(&bytes)
            .map_err(|e| VmTrap::Trap(format!("invalid RawPollOutcome json: {e}")))
    }

    /// Runs a command guest until it calls `uatu.call` or finishes.
    fn run_command(&mut self, f: &CommandFuncs) -> Result<RawPollOutcome, VmTrap> {
        let phase = self.store.data().cmd.phase.clone();
        match phase {
            Phase::Started => {}
            Phase::Delivered => {
                let (start_rewind, _) = f.asyncify.as_ref().expect("a delivery implies Asyncify");
                let data = self.store.data_mut();
                data.cmd.phase = Phase::Rewinding;
                data.suppress_cov = true;
                let at = data.cmd.asyncify_data as i32;
                start_rewind
                    .call(&mut self.store, at)
                    .map_err(classify_trap)?;
            }
            Phase::Suspended => {
                let req = self.store.data().cmd.request.clone();
                return Ok(RawPollOutcome::Pending(req.into_iter().collect()));
            }
            Phase::Finished(code) => return Ok(self.command_output(code)),
            Phase::Idle | Phase::Unwinding | Phase::Rewinding => {
                return Err(VmTrap::Trap(format!(
                    "command guest polled while {phase:?}"
                )));
            }
        }

        let result = f.start.call(&mut self.store, ());
        let data = self.store.data_mut();
        data.suppress_cov = false;
        let code = match result {
            Ok(()) => match data.cmd.phase {
                Phase::Unwinding => {
                    let (_, stop_unwind) = f.asyncify.as_ref().expect("an unwind implies Asyncify");
                    stop_unwind
                        .call(&mut self.store, ())
                        .map_err(classify_trap)?;
                    let cmd = &mut self.store.data_mut().cmd;
                    cmd.phase = Phase::Suspended;
                    let req = cmd.request.clone();
                    return Ok(RawPollOutcome::Pending(req.into_iter().collect()));
                }
                Phase::Rewinding => {
                    return Err(VmTrap::Trap(
                        "the guest returned while rewinding into uatu.call".into(),
                    ));
                }
                _ => 0,
            },
            Err(e) => match e.downcast_ref::<ProcExit>() {
                Some(ProcExit(code)) => *code,
                None => return Err(self.with_stderr(classify_trap(e))),
            },
        };
        self.store.data_mut().cmd.phase = Phase::Finished(code);
        Ok(self.command_output(code))
    }

    fn command_output(&self, exit_code: i32) -> RawPollOutcome {
        let wasi = &self.store.data().wasi;
        let out = CommandOutput {
            exit_code,
            stdout: wasi.stdout.clone(),
            stderr: wasi.stderr.clone(),
        };
        RawPollOutcome::Ready(serde_json::to_vec(&out).expect("serialize CommandOutput"))
    }

    /// Adds the end of the guest's stderr to a trap, where a panic message
    /// usually is.
    fn with_stderr(&self, trap: VmTrap) -> VmTrap {
        let stderr = &self.store.data().wasi.stderr;
        match trap {
            VmTrap::Trap(msg) if !stderr.is_empty() => {
                let tail = &stderr[stderr.len().saturating_sub(400)..];
                let tail = String::from_utf8_lossy(tail);
                VmTrap::Trap(format!("{msg}; stderr: {}", tail.trim_end()))
            }
            other => other,
        }
    }
}

fn classify_trap(err: wasmtime::Error) -> VmTrap {
    if let Some(trap) = err.downcast_ref::<Trap>() {
        if *trap == Trap::OutOfFuel {
            return VmTrap::OutOfFuel;
        }
    }
    if err.downcast_ref::<DrawLimit>().is_some() {
        return VmTrap::DrawLimit;
    }
    let cause = err.root_cause().to_string();
    let top = err.to_string();
    if top == cause {
        VmTrap::Trap(cause)
    } else {
        VmTrap::Trap(format!("{cause}; {top}"))
    }
}
