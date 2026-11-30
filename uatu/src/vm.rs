//! Deterministic Wasm VM host built on `wasmtime`.
//!
//! Each guest instance is a [`GuestVm`] with:
//! - deterministic fuel metering (instruction counting + CPU-limit fault injection),
//! - canonical NaN arithmetic,
//! - virtual wall clock (`env::host_now_ms`),
//! - AFL-style edge-coverage bitmap (`uatu::cov_hit`),
//! - exact snapshot/restore of linear memory and all mutable Wasm globals.

use crate::abi::{RawDelivery, RawPollOutcome};
use crate::instrument::{instrument_wasm, FuncCovInfo, InstrumentedWasm};
use std::sync::Arc;
use wasmtime::{Caller, Config, Engine, Global, Linker, Memory, Module, Store, Trap, Val};

/// Size of the per-VM AFL-style edge-coverage bitmap (must be a power of 2).
pub const COV_MAP_SIZE: usize = 1 << 14;
const COV_MAP_MASK: usize = COV_MAP_SIZE - 1;

/// Default generous fuel budget per poll step (can be lowered to inject CPU OOMs).
pub const DEFAULT_STEP_FUEL: u64 = 50_000_000;

/// Shared, immutable deterministic Wasm engine and compiled guest module.
#[derive(Clone)]
pub struct DetEngine {
    engine: Engine,
    module: Module,
    linker: Arc<Linker<VmStoreData>>,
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

        let mut cfg = Config::new();
        cfg.consume_fuel(true);
        cfg.cranelift_nan_canonicalization(true);

        let engine = Engine::new(&cfg).map_err(|e| format!("wasmtime engine error: {e}"))?;
        let module =
            Module::new(&engine, &bytes).map_err(|e| format!("wasmtime module error: {e}"))?;

        let mut linker: Linker<VmStoreData> = Linker::new(&engine);
        linker
            .func_wrap("env", "host_now_ms", |caller: Caller<'_, VmStoreData>| {
                caller.data().now_ms
            })
            .map_err(|e| format!("link host_now_ms: {e}"))?;
        linker
            .func_wrap(
                "uatu",
                "cov_hit",
                |mut caller: Caller<'_, VmStoreData>, site_id: i32| {
                    caller.data_mut().record_site(site_id as u32);
                },
            )
            .map_err(|e| format!("link cov_hit: {e}"))?;

        Ok(Self {
            engine,
            module,
            linker: Arc::new(linker),
            num_cov_sites: num_sites,
            cov_funcs: Arc::new(funcs),
        })
    }
}

/// Host state attached to one `wasmtime::Store`.
pub struct VmStoreData {
    pub now_ms: f64,
    prev_loc: u32,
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
            cov_bitmap: vec![0u8; COV_MAP_SIZE],
            touched_edges: Vec::new(),
            hit_sites: vec![false; num_sites as usize + 1],
            touched_sites: Vec::new(),
        }
    }

    #[inline]
    fn record_site(&mut self, site_id: u32) {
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
}

/// Failure modes when executing a guest VM step.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VmTrap {
    OutOfFuel,
    Trap(String),
}

impl std::fmt::Display for VmTrap {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            VmTrap::OutOfFuel => write!(f, "guest out of fuel (CPU limit)"),
            VmTrap::Trap(s) => write!(f, "guest trap: {s}"),
        }
    }
}

/// One isolated deterministic guest Wasm instance.
pub struct GuestVm {
    store: Store<VmStoreData>,
    memory: Memory,
    mutable_globals: Vec<(String, Global)>,
    fn_alloc: wasmtime::TypedFunc<u32, u32>,
    fn_dealloc: wasmtime::TypedFunc<(u32, u32), ()>,
    fn_start: wasmtime::TypedFunc<(u32, u32), ()>,
    fn_deliver: wasmtime::TypedFunc<(u32, u32), ()>,
    fn_poll: wasmtime::TypedFunc<(), u64>,
    pub fuel_used: u64,
}

impl GuestVm {
    /// Instantiate a fresh guest VM.
    pub fn new(engine: &DetEngine, now_ms: f64) -> Result<Self, String> {
        let mut store = Store::new(
            &engine.engine,
            VmStoreData::new(now_ms, engine.num_cov_sites),
        );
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

        let fn_alloc = instance
            .get_typed_func::<u32, u32>(&mut store, "guest_alloc")
            .map_err(|e| format!("guest_alloc: {e}"))?;
        let fn_dealloc = instance
            .get_typed_func::<(u32, u32), ()>(&mut store, "guest_dealloc")
            .map_err(|e| format!("guest_dealloc: {e}"))?;
        let fn_start = instance
            .get_typed_func::<(u32, u32), ()>(&mut store, "guest_start")
            .map_err(|e| format!("guest_start: {e}"))?;
        let fn_deliver = instance
            .get_typed_func::<(u32, u32), ()>(&mut store, "guest_deliver")
            .map_err(|e| format!("guest_deliver: {e}"))?;
        let fn_poll = instance
            .get_typed_func::<(), u64>(&mut store, "guest_poll")
            .map_err(|e| format!("guest_poll: {e}"))?;

        Ok(Self {
            store,
            memory,
            mutable_globals,
            fn_alloc,
            fn_dealloc,
            fn_start,
            fn_deliver,
            fn_poll,
            fuel_used: 0,
        })
    }

    /// Capture an exact, pure-data snapshot of this guest VM.
    /// Reports whether this instance can run another operation after one
    /// completes, as a warm instance on a serverless platform does.
    pub fn reusable(&self) -> bool {
        true
    }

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
        GuestSnapshot {
            memory,
            globals,
            prev_loc: self.store.data().prev_loc,
            fuel_used: self.fuel_used,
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
        for ((name, g), (snap_name, snap_val)) in vm.mutable_globals.iter().zip(snap.globals.iter())
        {
            debug_assert_eq!(name, snap_name);
            let val = match *snap_val {
                GlobalVal::I32(v) => Val::I32(v),
                GlobalVal::I64(v) => Val::I64(v),
                GlobalVal::F32(v) => Val::F32(v),
                GlobalVal::F64(v) => Val::F64(v),
            };
            g.set(&mut vm.store, val)
                .map_err(|e| format!("restore global {name}: {e}"))?;
        }

        vm.store.data_mut().prev_loc = snap.prev_loc;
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

    fn write_guest_bytes(&mut self, bytes: &[u8]) -> Result<(u32, u32), VmTrap> {
        let len = bytes.len() as u32;
        let ptr = self
            .fn_alloc
            .call(&mut self.store, len)
            .map_err(classify_trap)?;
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

    /// Start a new opaque operation payload inside this guest VM.
    pub fn start(&mut self, op_bytes: &[u8], now_ms: f64, fuel_budget: u64) -> Result<(), VmTrap> {
        self.with_fuel(now_ms, fuel_budget, |vm| {
            let (ptr, len) = vm.write_guest_bytes(op_bytes)?;
            let r = vm
                .fn_start
                .call(&mut vm.store, (ptr, len))
                .map_err(classify_trap);
            let _ = vm.fn_dealloc.call(&mut vm.store, (ptr, len));
            r
        })
    }

    /// Deliver a [`RawDelivery`] to a suspended guest VM.
    pub fn deliver(&mut self, delivery: &RawDelivery, now_ms: f64) -> Result<(), VmTrap> {
        let encoded = serde_json::to_vec(delivery).expect("serialize RawDelivery");
        self.with_fuel(now_ms, DEFAULT_STEP_FUEL, |vm| {
            let (ptr, len) = vm.write_guest_bytes(&encoded)?;
            let r = vm
                .fn_deliver
                .call(&mut vm.store, (ptr, len))
                .map_err(classify_trap);
            let _ = vm.fn_dealloc.call(&mut vm.store, (ptr, len));
            r
        })
    }

    /// Poll the guest VM once until it suspends on hostcalls or finishes.
    pub fn poll(&mut self, now_ms: f64, fuel_budget: u64) -> Result<RawPollOutcome, VmTrap> {
        self.with_fuel(now_ms, fuel_budget, |vm| {
            let packed = vm.fn_poll.call(&mut vm.store, ()).map_err(classify_trap)?;
            let ptr = (packed >> 32) as u32;
            let len = (packed & 0xffff_ffff) as u32;
            let bytes = vm
                .memory
                .data(&vm.store)
                .get(ptr as usize..ptr as usize + len as usize)
                .ok_or_else(|| {
                    VmTrap::Trap(format!("guest_poll returned out-of-bounds {ptr}+{len}"))
                })?
                .to_vec();
            let _ = vm.fn_dealloc.call(&mut vm.store, (ptr, len));
            serde_json::from_slice(&bytes)
                .map_err(|e| VmTrap::Trap(format!("invalid RawPollOutcome json: {e}")))
        })
    }
}

fn classify_trap(err: wasmtime::Error) -> VmTrap {
    if let Some(trap) = err.downcast_ref::<Trap>() {
        if *trap == Trap::OutOfFuel {
            return VmTrap::OutOfFuel;
        }
    }
    VmTrap::Trap(err.to_string())
}
