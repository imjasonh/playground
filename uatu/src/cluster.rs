//! Deterministic multi-process Wasm runner.
//!
//! Runs multiple WASI preview1 Wasm binaries (including unmodified Go
//! `GOOS=wasip1` daemons built with the `uatu/go/netoverlay` overlay) inside a
//! single deterministic thread using `wasmtime` async fibers, a shared virtual
//! clock, per-process [`Vfs`] and environment variables, and a shared
//! [`VirtualNet`] TCP/Unix socket switchboard.
//!
//! Every scheduling choice and `random_get` draw comes from a seeded
//! [`Choices`] stream, so multi-process runs replay identically.

use crate::choices::Choices;
use crate::net::VirtualNet;
use crate::vfs::{self, Vfs, ROOT_PREOPEN_FD};
use crate::vm::{AssertKind, GuestAssertion};
use crate::wasi::ProcExit;
use std::collections::BTreeSet;
use std::future::Future;
use std::pin::Pin;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, RawWaker, RawWakerVTable, Waker};
use wasmtime::{Caller, Config, Engine, ExternType, Linker, Memory, Module, Store, Val, ValType};

const WASI_MODULE: &str = "wasi_snapshot_preview1";
const UATU_MODULE: &str = "uatu";

const ERRNO_SUCCESS: i32 = 0;
const ERRNO_BADF: i32 = 8;
const ERRNO_FAULT: i32 = 21;
const ERRNO_INVAL: i32 = 28;
const ERRNO_NOSYS: i32 = 52;
const ERRNO_SPIPE: i32 = 70;
const FILETYPE_CHARACTER_DEVICE: u8 = 2;
const EVENTTYPE_CLOCK: u8 = 0;
const SUBSCRIPTION_SIZE: u32 = 48;
const EVENT_SIZE: u32 = 32;
const MAX_CLOCK_ID: i32 = 3;
const SUBCLOCKFLAG_ABSTIME: u16 = 1;
const MAX_CAPTURE: usize = 1 << 20;

/// Specification for one Wasm "process" in a [`Cluster`].
#[derive(Clone)]
pub struct ProcessSpec {
    pub name: String,
    pub module: Module,
    pub args: Vec<String>,
    pub env: Vec<(String, String)>,
    pub vfs: Vfs,
}

/// Shared deterministic state across all processes in a [`Cluster`].
pub struct SharedState {
    pub now_ns: u64,
    pub net: VirtualNet,
    pub choices: Choices,
    pub assertions: Vec<GuestAssertion>,
}

/// Live observable state of one process (accessible while its fiber is suspended).
///
/// The counters are cheap scheduler diagnostics. They answer "is this process
/// making progress, and how": a process stuck in `sched_yield` or zero-timeout
/// `poll_oneoff` loops while its peers sleep shows up as high `sched_yields` /
/// `poll_oneoff_now` with flat `net_reads`. See [`ProcState::counters_summary`].
#[derive(Debug, Default, Clone)]
pub struct ProcState {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    /// Virtual time at which the process next becomes runnable.
    pub wake_at_ns: u64,
    /// Total `poll_oneoff` calls.
    pub polls: usize,
    /// `poll_oneoff` calls that waited on a clock subscription only (sleeps).
    pub poll_oneoff_sleep: usize,
    /// `poll_oneoff` calls with a zero timeout (non-blocking readiness checks).
    pub poll_oneoff_now: usize,
    /// `poll_oneoff` calls that waited on at least one socket fd.
    pub poll_oneoff_fd: usize,
    /// `sched_yield` calls (advance virtual time slightly; see `sched_yield`).
    pub sched_yields: usize,
    /// Virtual socket reads that returned data or EOF.
    pub net_reads: usize,
    /// Virtual socket reads that returned EAGAIN.
    pub net_read_again: usize,
    /// Virtual socket writes.
    pub net_writes: usize,
    pub exited: Option<i32>,
    pub trapped: Option<String>,
}

impl ProcState {
    /// One-line summary of the scheduler counters, for failure diagnostics.
    pub fn counters_summary(&self) -> String {
        format!(
            "polls={} sleep={} now={} fd={} sched_yield={} reads={} (again={}) writes={}",
            self.polls,
            self.poll_oneoff_sleep,
            self.poll_oneoff_now,
            self.poll_oneoff_fd,
            self.sched_yields,
            self.net_reads,
            self.net_read_again,
            self.net_writes,
        )
    }
}

struct ProcStoreData {
    name: String,
    args: Vec<Vec<u8>>,
    env: Vec<Vec<u8>>,
    vfs: Vfs,
    rng: u64,
    shared: Arc<Mutex<SharedState>>,
    state: Arc<Mutex<ProcState>>,
}

impl ProcStoreData {
    fn next_random(&mut self) -> u64 {
        self.rng = self.rng.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.rng;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

struct RunningProc {
    name: String,
    state: Arc<Mutex<ProcState>>,
    future: Pin<Box<dyn Future<Output = ()>>>,
}

/// Cooperative yield future that returns `Pending` once and `Ready` on the
/// next poll.
struct YieldOnce(bool);

impl YieldOnce {
    fn new() -> Self {
        Self(false)
    }
}

impl Future for YieldOnce {
    type Output = ();
    fn poll(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<()> {
        if self.0 {
            Poll::Ready(())
        } else {
            self.0 = true;
            Poll::Pending
        }
    }
}

fn noop_waker() -> Waker {
    fn clone(_: *const ()) -> RawWaker {
        RawWaker::new(std::ptr::null(), &VTABLE)
    }
    fn noop(_: *const ()) {}
    static VTABLE: RawWakerVTable = RawWakerVTable::new(clone, noop, noop, noop);
    unsafe { Waker::from_raw(RawWaker::new(std::ptr::null(), &VTABLE)) }
}

/// Deterministic multi-process Wasm cluster.
pub struct Cluster {
    engine: Engine,
    shared: Arc<Mutex<SharedState>>,
    procs: Vec<RunningProc>,
    specs: Vec<ProcessSpec>,
    seed: u64,
}

impl Cluster {
    /// Creates an engine configured for deterministic async multi-process Wasm.
    pub fn new_engine() -> Result<Engine, String> {
        let mut cfg = Config::new();
        cfg.cranelift_nan_canonicalization(true);
        cfg.consume_fuel(true);
        cfg.async_support(true);
        // Go binaries can use deep stacks during TLS/crypto init.
        cfg.max_wasm_stack(4 * 1024 * 1024);
        cfg.async_stack_size(8 * 1024 * 1024);
        Engine::new(&cfg).map_err(|e| format!("create cluster engine: {e}"))
    }

    pub fn compile_file(
        engine: &Engine,
        path: impl AsRef<std::path::Path>,
    ) -> Result<Module, String> {
        let raw = std::fs::read(path.as_ref())
            .map_err(|e| format!("read {}: {e}", path.as_ref().display()))?;
        Module::new(engine, &raw).map_err(|e| format!("compile {}: {e}", path.as_ref().display()))
    }

    pub fn new(engine: Engine, seed: u64) -> Self {
        // Start virtual clock at 2027-01-01T00:00:00Z so 10-year TLS certs
        // generated in 2026 are within their validity window.
        let epoch_ns: u64 = 1_798_761_600_000_000_000;
        let shared = Arc::new(Mutex::new(SharedState {
            now_ns: epoch_ns,
            net: VirtualNet::new(),
            choices: Choices::from_seed(seed),
            assertions: Vec::new(),
        }));
        Self {
            engine,
            shared,
            procs: Vec::new(),
            specs: Vec::new(),
            seed,
        }
    }

    pub fn shared(&self) -> Arc<Mutex<SharedState>> {
        Arc::clone(&self.shared)
    }

    pub fn now_ns(&self) -> u64 {
        self.shared.lock().unwrap().now_ns
    }

    /// Spawns a new Wasm process inside the cluster.
    pub fn spawn(&mut self, spec: ProcessSpec) -> Result<(), String> {
        let idx = self.specs.len() as u64;
        self.specs.push(spec.clone());
        let proc = self.start_proc(&spec, self.seed.wrapping_add(idx.wrapping_mul(0x9e37_79b9)))?;
        self.procs.push(proc);
        Ok(())
    }

    /// Abruptly kills `name` (dropping its listeners and resetting connections)
    /// and restarts it from its original [`ProcessSpec`].
    pub fn restart(&mut self, name: &str, generation: u64) -> Result<(), String> {
        self.shared.lock().unwrap().net.drop_owner(name);
        let Some(pos) = self.procs.iter().position(|p| p.name == name) else {
            return Err(format!("unknown process {name}"));
        };
        let spec = self.specs[pos].clone();
        let proc = self.start_proc(
            &spec,
            self.seed.wrapping_add(generation.wrapping_mul(0x517c_c1b7)),
        )?;
        self.procs[pos] = proc;
        Ok(())
    }

    fn start_proc(&self, spec: &ProcessSpec, proc_seed: u64) -> Result<RunningProc, String> {
        let mut linker = Linker::<ProcStoreData>::new(&self.engine);
        link_wasi_and_uatu(&mut linker, &spec.module)?;

        let mut args: Vec<Vec<u8>> = if spec.args.is_empty() {
            vec![format!("{}\0", spec.name).into_bytes()]
        } else {
            spec.args
                .iter()
                .map(|a| {
                    let mut b = a.as_bytes().to_vec();
                    b.push(0);
                    b
                })
                .collect()
        };
        if args.is_empty() {
            args.push(b"guest\0".to_vec());
        }
        let env: Vec<Vec<u8>> = spec
            .env
            .iter()
            .map(|(k, v)| format!("{k}={v}\0").into_bytes())
            .collect();

        let state = Arc::new(Mutex::new(ProcState::default()));
        let store_data = ProcStoreData {
            name: spec.name.clone(),
            args,
            env,
            vfs: spec.vfs.clone(),
            rng: proc_seed,
            shared: Arc::clone(&self.shared),
            state: Arc::clone(&state),
        };
        let mut store = Store::new(&self.engine, store_data);
        store
            .set_fuel(u64::MAX / 2)
            .map_err(|e| format!("set fuel: {e}"))?;
        store
            .fuel_async_yield_interval(Some(5_000_000))
            .map_err(|e| format!("set fuel yield interval: {e}"))?;

        let module = spec.module.clone();
        let state_for_fut = Arc::clone(&state);
        let fut = async move {
            let inst = match linker.instantiate_async(&mut store, &module).await {
                Ok(i) => i,
                Err(e) => {
                    state_for_fut.lock().unwrap().trapped = Some(format!("instantiate: {e}"));
                    return;
                }
            };
            let start = match inst.get_typed_func::<(), ()>(&mut store, "_start") {
                Ok(f) => f,
                Err(e) => {
                    state_for_fut.lock().unwrap().trapped = Some(format!("missing _start: {e}"));
                    return;
                }
            };
            match start.call_async(&mut store, ()).await {
                Ok(()) => {
                    state_for_fut.lock().unwrap().exited = Some(0);
                }
                Err(e) => {
                    if let Some(exit) = e.downcast_ref::<ProcExit>() {
                        state_for_fut.lock().unwrap().exited = Some(exit.0);
                    } else {
                        state_for_fut.lock().unwrap().trapped = Some(format!("{e}"));
                    }
                }
            }
        };

        Ok(RunningProc {
            name: spec.name.clone(),
            state,
            future: Box::pin(fut),
        })
    }

    /// Runs the cluster deterministically for up to `max_steps` cooperative
    /// scheduler ticks or until `stop_when` returns true (or all processes exit).
    pub fn run_until(
        &mut self,
        max_steps: usize,
        mut stop_when: impl FnMut(&Self) -> bool,
    ) -> usize {
        let waker = noop_waker();
        let mut cx = Context::from_waker(&waker);
        let mut steps = 0;

        while steps < max_steps {
            if stop_when(self) {
                break;
            }
            let now = self.shared.lock().unwrap().now_ns;
            let mut runnable = Vec::new();
            let mut next_wake: Option<u64> = None;
            let mut any_alive = false;

            for (i, p) in self.procs.iter().enumerate() {
                let st = p.state.lock().unwrap();
                if st.exited.is_some() || st.trapped.is_some() {
                    continue;
                }
                any_alive = true;
                if st.wake_at_ns <= now {
                    runnable.push(i);
                } else {
                    next_wake = Some(next_wake.map_or(st.wake_at_ns, |cur| cur.min(st.wake_at_ns)));
                }
            }
            if !any_alive {
                break;
            }
            if runnable.is_empty() {
                if let Some(wake) = next_wake {
                    self.shared.lock().unwrap().now_ns = wake;
                    continue;
                } else {
                    break;
                }
            }
            let pick = if runnable.len() == 1 {
                runnable[0]
            } else {
                let idx = self
                    .shared
                    .lock()
                    .unwrap()
                    .choices
                    .gen_range(runnable.len());
                runnable[idx]
            };
            self.procs[pick].state.lock().unwrap().polls += 1;
            let _ = self.procs[pick].future.as_mut().poll(&mut cx);
            steps += 1;
        }
        steps
    }

    pub fn proc_polls(&self, name: &str) -> usize {
        self.procs
            .iter()
            .find(|p| p.name == name)
            .map(|p| p.state.lock().unwrap().polls)
            .unwrap_or(0)
    }

    pub fn proc_state(&self, name: &str) -> Option<ProcState> {
        self.procs
            .iter()
            .find(|p| p.name == name)
            .map(|p| p.state.lock().unwrap().clone())
    }

    pub fn proc_stdout(&self, name: &str) -> String {
        self.procs
            .iter()
            .find(|p| p.name == name)
            .map(|p| String::from_utf8_lossy(&p.state.lock().unwrap().stdout).into_owned())
            .unwrap_or_default()
    }

    pub fn proc_stderr(&self, name: &str) -> String {
        self.procs
            .iter()
            .find(|p| p.name == name)
            .map(|p| String::from_utf8_lossy(&p.state.lock().unwrap().stderr).into_owned())
            .unwrap_or_default()
    }

    pub fn proc_exit(&self, name: &str) -> Option<i32> {
        self.procs
            .iter()
            .find(|p| p.name == name)
            .and_then(|p| p.state.lock().unwrap().exited)
    }

    pub fn proc_trap(&self, name: &str) -> Option<String> {
        self.procs
            .iter()
            .find(|p| p.name == name)
            .and_then(|p| p.state.lock().unwrap().trapped.clone())
    }
}

// --- Memory helpers ---

fn memory(caller: &mut Caller<'_, ProcStoreData>) -> Option<Memory> {
    caller.get_export("memory").and_then(|e| e.into_memory())
}

fn slice(mem: &[u8], ptr: u32, len: usize) -> Option<&[u8]> {
    let start = ptr as usize;
    mem.get(start..start.checked_add(len)?)
}

fn slice_mut(mem: &mut [u8], ptr: u32, len: usize) -> Option<&mut [u8]> {
    let start = ptr as usize;
    mem.get_mut(start..start.checked_add(len)?)
}

fn offset(base: u32, n: u32, size: u32) -> Option<u32> {
    base.checked_add(n.checked_mul(size)?)
}

fn read_u16(mem: &[u8], ptr: u32) -> Option<u16> {
    Some(u16::from_le_bytes(slice(mem, ptr, 2)?.try_into().ok()?))
}

fn read_u32(mem: &[u8], ptr: u32) -> Option<u32> {
    Some(u32::from_le_bytes(slice(mem, ptr, 4)?.try_into().ok()?))
}

fn read_u64(mem: &[u8], ptr: u32) -> Option<u64> {
    Some(u64::from_le_bytes(slice(mem, ptr, 8)?.try_into().ok()?))
}

fn write_bytes(mem: &mut [u8], ptr: u32, bytes: &[u8]) -> Option<()> {
    slice_mut(mem, ptr, bytes.len())?.copy_from_slice(bytes);
    Some(())
}

fn write_u32(mem: &mut [u8], ptr: u32, v: u32) -> Option<()> {
    write_bytes(mem, ptr, &v.to_le_bytes())
}

fn write_u64(mem: &mut [u8], ptr: u32, v: u64) -> Option<()> {
    write_bytes(mem, ptr, &v.to_le_bytes())
}

fn with_mem(
    caller: &mut Caller<'_, ProcStoreData>,
    f: impl FnOnce(&mut [u8], &mut ProcStoreData) -> Option<i32>,
) -> i32 {
    let Some(mem) = memory(caller) else {
        return ERRNO_FAULT;
    };
    let (data, store) = mem.data_and_store_mut(caller);
    f(data, store).unwrap_or(ERRNO_FAULT)
}

fn iovecs(mem: &[u8], iovs: u32, count: u32) -> Option<Vec<(u32, usize)>> {
    slice(mem, iovs, offset(0, count, 8)? as usize)?;
    (0..count)
        .map(|i| {
            let at = offset(iovs, i, 8)?;
            Some((read_u32(mem, at)?, read_u32(mem, at + 4)? as usize))
        })
        .collect()
}

fn is_stdio(fd: i32) -> bool {
    (0..=2).contains(&fd)
}

fn encode_filestat(stat: &mut [u8; 64], node: &vfs::VfsNode) {
    stat[16] = node.filetype();
    stat[24..32].copy_from_slice(&1u64.to_le_bytes());
    stat[32..40].copy_from_slice(&node.size().to_le_bytes());
    let m = node.mtime_ns().to_le_bytes();
    stat[40..48].copy_from_slice(&m);
    stat[48..56].copy_from_slice(&m);
    stat[56..64].copy_from_slice(&m);
}

fn capture(buf: &mut Vec<u8>, bytes: &[u8]) {
    let room = MAX_CAPTURE.saturating_sub(buf.len());
    buf.extend_from_slice(&bytes[..bytes.len().min(room)]);
}

fn link_wasi_and_uatu(linker: &mut Linker<ProcStoreData>, module: &Module) -> Result<(), String> {
    let mut defined_wasi = BTreeSet::new();
    let mut def = |name: &'static str| {
        defined_wasi.insert(name);
        name
    };
    let err = |m: &str, name: &str, e: wasmtime::Error| format!("link {m}::{name}: {e}");

    // --- WASI args & env ---
    let name = def("args_sizes_get");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>, argc: i32, size: i32| -> i32 {
                with_mem(&mut caller, |mem, store| {
                    write_u32(mem, argc as u32, store.args.len() as u32)?;
                    write_u32(
                        mem,
                        size as u32,
                        store.args.iter().map(|a| a.len()).sum::<usize>() as u32,
                    )?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("args_get");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>, argv: i32, buf: i32| -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let mut at = buf as u32;
                    for (i, arg) in store.args.iter().enumerate() {
                        write_u32(mem, offset(argv as u32, i as u32, 4)?, at)?;
                        write_bytes(mem, at, arg)?;
                        at = at.checked_add(arg.len() as u32)?;
                    }
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("environ_sizes_get");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>, count: i32, size: i32| -> i32 {
                with_mem(&mut caller, |mem, store| {
                    write_u32(mem, count as u32, store.env.len() as u32)?;
                    write_u32(
                        mem,
                        size as u32,
                        store.env.iter().map(|e| e.len()).sum::<usize>() as u32,
                    )?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("environ_get");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>, environ: i32, buf: i32| -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let mut at = buf as u32;
                    for (i, entry) in store.env.iter().enumerate() {
                        write_u32(mem, offset(environ as u32, i as u32, 4)?, at)?;
                        write_bytes(mem, at, entry)?;
                        at = at.checked_add(entry.len() as u32)?;
                    }
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    // --- WASI clocks & random ---
    let name = def("clock_res_get");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>, id: i32, res: i32| -> i32 {
                if !(0..=MAX_CLOCK_ID).contains(&id) {
                    return ERRNO_INVAL;
                }
                with_mem(&mut caller, |mem, _| {
                    write_u64(mem, res as u32, 1_000_000)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("clock_time_get");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>, id: i32, _prec: i64, out: i32| -> i32 {
                if !(0..=MAX_CLOCK_ID).contains(&id) {
                    return ERRNO_INVAL;
                }
                with_mem(&mut caller, |mem, store| {
                    let now = store.shared.lock().unwrap().now_ns;
                    write_u64(mem, out as u32, now)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("random_get");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>, buf: i32, len: i32| -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let out = slice_mut(mem, buf as u32, len as u32 as usize)?;
                    for chunk in out.chunks_mut(8) {
                        let r = store.next_random().to_le_bytes();
                        chunk.copy_from_slice(&r[..chunk.len()]);
                    }
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    // --- WASI VFS + stdio ---
    let name = def("fd_write");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>,
             fd: i32,
             iovs: i32,
             count: i32,
             nwritten: i32|
             -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let vecs = iovecs(mem, iovs as u32, count as u32)?;
                    if fd == 1 || fd == 2 {
                        let mut total = 0usize;
                        let mut st = store.state.lock().unwrap();
                        for (buf, len) in vecs {
                            let bytes = slice(mem, buf, len)?;
                            if fd == 1 {
                                capture(&mut st.stdout, bytes);
                            } else {
                                capture(&mut st.stderr, bytes);
                            }
                            total = total.saturating_add(len);
                        }
                        drop(st);
                        write_u32(
                            mem,
                            nwritten as u32,
                            u32::try_from(total).unwrap_or(u32::MAX),
                        )?;
                        return Some(ERRNO_SUCCESS);
                    }
                    let now = store.shared.lock().unwrap().now_ns;
                    let Some(open) = store.vfs.get_fd(fd) else {
                        return Some(ERRNO_BADF);
                    };
                    let mut pos = if open.append {
                        store.vfs.stat_fd(fd).map(|n| n.size()).unwrap_or(0)
                    } else {
                        open.pos
                    };
                    let mut total = 0usize;
                    for (buf, len) in vecs {
                        let bytes = slice(mem, buf, len)?.to_vec();
                        match store.vfs.write_at(fd, pos, &bytes, now) {
                            Ok(n) => {
                                pos = pos.saturating_add(n as u64);
                                total = total.saturating_add(n);
                            }
                            Err(e) => return Some(e),
                        }
                    }
                    if let Some(open) = store.vfs.get_fd_mut(fd) {
                        open.pos = pos;
                    }
                    write_u32(
                        mem,
                        nwritten as u32,
                        u32::try_from(total).unwrap_or(u32::MAX),
                    )?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("fd_pwrite");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>,
             fd: i32,
             iovs: i32,
             count: i32,
             off: i64,
             nwritten: i32|
             -> i32 {
                if off < 0 {
                    return ERRNO_INVAL;
                }
                with_mem(&mut caller, |mem, store| {
                    let vecs = iovecs(mem, iovs as u32, count as u32)?;
                    let now = store.shared.lock().unwrap().now_ns;
                    let mut pos = off as u64;
                    let mut total = 0usize;
                    for (buf, len) in vecs {
                        let bytes = slice(mem, buf, len)?.to_vec();
                        match store.vfs.write_at(fd, pos, &bytes, now) {
                            Ok(n) => {
                                pos = pos.saturating_add(n as u64);
                                total = total.saturating_add(n);
                            }
                            Err(e) => return Some(e),
                        }
                    }
                    write_u32(
                        mem,
                        nwritten as u32,
                        u32::try_from(total).unwrap_or(u32::MAX),
                    )?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("fd_read");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>,
             fd: i32,
             iovs: i32,
             count: i32,
             nread: i32|
             -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let vecs = iovecs(mem, iovs as u32, count as u32)?;
                    if fd == 0 {
                        write_u32(mem, nread as u32, 0)?;
                        return Some(ERRNO_SUCCESS);
                    }
                    let Some(open) = store.vfs.get_fd(fd) else {
                        return Some(ERRNO_BADF);
                    };
                    let mut pos = open.pos;
                    let mut total = 0usize;
                    for (buf, len) in vecs {
                        let dst = slice_mut(mem, buf, len)?;
                        match store.vfs.read_at(fd, pos, dst) {
                            Ok(n) => {
                                pos = pos.saturating_add(n as u64);
                                total = total.saturating_add(n);
                                if n < len {
                                    break;
                                }
                            }
                            Err(e) => return Some(e),
                        }
                    }
                    if let Some(open) = store.vfs.get_fd_mut(fd) {
                        open.pos = pos;
                    }
                    write_u32(mem, nread as u32, u32::try_from(total).ok()?)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("fd_pread");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>,
             fd: i32,
             iovs: i32,
             count: i32,
             off: i64,
             nread: i32|
             -> i32 {
                if off < 0 {
                    return ERRNO_INVAL;
                }
                with_mem(&mut caller, |mem, store| {
                    let vecs = iovecs(mem, iovs as u32, count as u32)?;
                    let mut pos = off as u64;
                    let mut total = 0usize;
                    for (buf, len) in vecs {
                        let dst = slice_mut(mem, buf, len)?;
                        match store.vfs.read_at(fd, pos, dst) {
                            Ok(n) => {
                                pos = pos.saturating_add(n as u64);
                                total = total.saturating_add(n);
                                if n < len {
                                    break;
                                }
                            }
                            Err(e) => return Some(e),
                        }
                    }
                    write_u32(mem, nread as u32, u32::try_from(total).ok()?)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("fd_fdstat_get");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>, fd: i32, out: i32| -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let (ftype, flags): (u8, u16) = if is_stdio(fd) {
                        (FILETYPE_CHARACTER_DEVICE, 0)
                    } else if let Some(open) = store.vfs.get_fd(fd) {
                        let ft = if open.is_dir {
                            vfs::FILETYPE_DIRECTORY
                        } else {
                            vfs::FILETYPE_REGULAR_FILE
                        };
                        let fl = if open.append {
                            vfs::FDFLAGS_APPEND as u16
                        } else {
                            0
                        };
                        (ft, fl)
                    } else {
                        return Some(ERRNO_BADF);
                    };
                    let mut stat = [0u8; 24];
                    stat[0] = ftype;
                    stat[2..4].copy_from_slice(&flags.to_le_bytes());
                    stat[8..16].copy_from_slice(&u64::MAX.to_le_bytes());
                    stat[16..24].copy_from_slice(&u64::MAX.to_le_bytes());
                    write_bytes(mem, out as u32, &stat)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("fd_fdstat_set_flags");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>, fd: i32, flags: i32| -> i32 {
                if is_stdio(fd) {
                    return ERRNO_SUCCESS;
                }
                let Some(open) = caller.data_mut().vfs.get_fd_mut(fd) else {
                    return ERRNO_BADF;
                };
                open.append = (flags as u32) & vfs::FDFLAGS_APPEND != 0;
                ERRNO_SUCCESS
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("fd_filestat_get");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>, fd: i32, out: i32| -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let mut stat = [0u8; 64];
                    if is_stdio(fd) {
                        stat[16] = FILETYPE_CHARACTER_DEVICE;
                    } else {
                        match store.vfs.stat_fd(fd) {
                            Ok(node) => encode_filestat(&mut stat, node),
                            Err(e) => return Some(e),
                        }
                    }
                    write_bytes(mem, out as u32, &stat)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("path_filestat_get");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>,
             dirfd: i32,
             _flags: i32,
             path_ptr: i32,
             path_len: i32,
             out: i32|
             -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let path_bytes = slice(mem, path_ptr as u32, path_len as u32 as usize)?;
                    let Ok(path_str) = std::str::from_utf8(path_bytes) else {
                        return Some(ERRNO_INVAL);
                    };
                    let mut stat = [0u8; 64];
                    match store.vfs.stat_path(dirfd, path_str) {
                        Ok(node) => encode_filestat(&mut stat, node),
                        Err(e) => return Some(e),
                    }
                    write_bytes(mem, out as u32, &stat)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("fd_filestat_set_size");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>, fd: i32, size: i64| -> i32 {
                if size < 0 {
                    return ERRNO_INVAL;
                }
                let now = caller.data().shared.lock().unwrap().now_ns;
                caller.data_mut().vfs.set_size(fd, size as u64, now)
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("fd_prestat_get");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>, fd: i32, out: i32| -> i32 {
                if fd != ROOT_PREOPEN_FD {
                    return ERRNO_BADF;
                }
                with_mem(&mut caller, |mem, _| {
                    let mut buf = [0u8; 8];
                    buf[4..8].copy_from_slice(&1u32.to_le_bytes());
                    write_bytes(mem, out as u32, &buf)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("fd_prestat_dir_name");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>, fd: i32, path: i32, path_len: i32| -> i32 {
                if fd != ROOT_PREOPEN_FD {
                    return ERRNO_BADF;
                }
                if path_len < 1 {
                    return ERRNO_INVAL;
                }
                with_mem(&mut caller, |mem, _| {
                    write_bytes(mem, path as u32, b"/")?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("path_open");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>,
             dirfd: i32,
             _dirflags: i32,
             path_ptr: i32,
             path_len: i32,
             oflags: i32,
             _rb: i64,
             _ri: i64,
             fdflags: i32,
             out_fd: i32|
             -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let path_bytes = slice(mem, path_ptr as u32, path_len as u32 as usize)?;
                    let Ok(path_str) = std::str::from_utf8(path_bytes) else {
                        return Some(ERRNO_INVAL);
                    };
                    let now = store.shared.lock().unwrap().now_ns;
                    match store
                        .vfs
                        .open(dirfd, path_str, oflags as u32, fdflags as u32, now)
                    {
                        Ok(fd) => {
                            write_u32(mem, out_fd as u32, fd as u32)?;
                            Some(ERRNO_SUCCESS)
                        }
                        Err(e) => Some(e),
                    }
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("fd_readdir");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>,
             fd: i32,
             buf_ptr: i32,
             buf_len: i32,
             cookie: i64,
             bufused: i32|
             -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let entries = match store.vfs.list_dir(fd) {
                        Ok(e) => e,
                        Err(e) => return Some(e),
                    };
                    let dst = slice_mut(mem, buf_ptr as u32, buf_len as u32 as usize)?;
                    let mut written = 0usize;
                    let start = cookie.max(0) as usize;
                    for (idx, (entry_name, ftype)) in entries.iter().enumerate().skip(start) {
                        let name_bytes = entry_name.as_bytes();
                        let mut hdr = [0u8; 24];
                        hdr[0..8].copy_from_slice(&((idx + 1) as u64).to_le_bytes());
                        hdr[8..16].copy_from_slice(&((idx + 1) as u64).to_le_bytes());
                        hdr[16..20].copy_from_slice(&(name_bytes.len() as u32).to_le_bytes());
                        hdr[20] = *ftype;
                        let rem = dst.len() - written;
                        if rem == 0 {
                            break;
                        }
                        let hcopy = hdr.len().min(rem);
                        dst[written..written + hcopy].copy_from_slice(&hdr[..hcopy]);
                        written += hcopy;
                        let rem = dst.len() - written;
                        if rem == 0 {
                            break;
                        }
                        let ncopy = name_bytes.len().min(rem);
                        dst[written..written + ncopy].copy_from_slice(&name_bytes[..ncopy]);
                        written += ncopy;
                        if ncopy < name_bytes.len() {
                            break;
                        }
                    }
                    write_u32(mem, bufused as u32, written as u32)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("path_create_directory");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>,
             dirfd: i32,
             path_ptr: i32,
             path_len: i32|
             -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let path_bytes = slice(mem, path_ptr as u32, path_len as u32 as usize)?;
                    let Ok(path_str) = std::str::from_utf8(path_bytes) else {
                        return Some(ERRNO_INVAL);
                    };
                    let now = store.shared.lock().unwrap().now_ns;
                    Some(store.vfs.mkdir(dirfd, path_str, now))
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("path_unlink_file");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>,
             dirfd: i32,
             path_ptr: i32,
             path_len: i32|
             -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let path_bytes = slice(mem, path_ptr as u32, path_len as u32 as usize)?;
                    let Ok(path_str) = std::str::from_utf8(path_bytes) else {
                        return Some(ERRNO_INVAL);
                    };
                    Some(store.vfs.unlink_file(dirfd, path_str))
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("path_remove_directory");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>,
             dirfd: i32,
             path_ptr: i32,
             path_len: i32|
             -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let path_bytes = slice(mem, path_ptr as u32, path_len as u32 as usize)?;
                    let Ok(path_str) = std::str::from_utf8(path_bytes) else {
                        return Some(ERRNO_INVAL);
                    };
                    Some(store.vfs.rmdir(dirfd, path_str))
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("path_rename");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>,
             old_fd: i32,
             old_ptr: i32,
             old_len: i32,
             new_fd: i32,
             new_ptr: i32,
             new_len: i32|
             -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let old_bytes = slice(mem, old_ptr as u32, old_len as u32 as usize)?;
                    let new_bytes = slice(mem, new_ptr as u32, new_len as u32 as usize)?;
                    let (Ok(old_s), Ok(new_s)) = (
                        std::str::from_utf8(old_bytes),
                        std::str::from_utf8(new_bytes),
                    ) else {
                        return Some(ERRNO_INVAL);
                    };
                    Some(store.vfs.rename(old_fd, old_s, new_fd, new_s))
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("fd_close");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>, fd: i32| -> i32 {
                if is_stdio(fd) {
                    ERRNO_SUCCESS
                } else {
                    caller.data_mut().vfs.close(fd)
                }
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("fd_seek");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>,
             fd: i32,
             delta: i64,
             whence: i32,
             newoffset: i32|
             -> i32 {
                if is_stdio(fd) {
                    return ERRNO_SPIPE;
                }
                with_mem(&mut caller, |mem, store| {
                    match store.vfs.seek(fd, delta, whence as u8) {
                        Ok(pos) => {
                            write_u64(mem, newoffset as u32, pos)?;
                            Some(ERRNO_SUCCESS)
                        }
                        Err(e) => Some(e),
                    }
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("fd_tell");
    linker
        .func_wrap(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>, fd: i32, out: i32| -> i32 {
                if is_stdio(fd) {
                    return ERRNO_SPIPE;
                }
                with_mem(&mut caller, |mem, store| {
                    let Some(open) = store.vfs.get_fd(fd) else {
                        return Some(ERRNO_BADF);
                    };
                    write_u64(mem, out as u32, open.pos)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("fd_sync");
    linker
        .func_wrap(WASI_MODULE, name, |_: i32| -> i32 { ERRNO_SUCCESS })
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("fd_datasync");
    linker
        .func_wrap(WASI_MODULE, name, |_: i32| -> i32 { ERRNO_SUCCESS })
        .map_err(|e| err(WASI_MODULE, name, e))?;

    // --- Cooperative async poll_oneoff & sched_yield ---
    let name = def("poll_oneoff");
    linker
        .func_wrap_async(
            WASI_MODULE,
            name,
            |mut caller: Caller<'_, ProcStoreData>,
             (subs, events, count, nevents): (i32, i32, i32, i32)| {
                Box::new(async move {
                    let (subs, events, count) = (subs as u32, events as u32, count as u32);
                    if count == 0 {
                        return ERRNO_INVAL;
                    }
                    let parsed = {
                        let Some(mem) = memory(&mut caller) else {
                            return ERRNO_FAULT;
                        };
                        let (data, store) = mem.data_and_store_mut(&mut caller);
                        let now = store.shared.lock().unwrap().now_ns;
                        let Some(_) = slice(
                            data,
                            subs,
                            offset(0, count, SUBSCRIPTION_SIZE).unwrap_or(u32::MAX) as usize,
                        ) else {
                            return ERRNO_FAULT;
                        };
                        let Some(_) = slice(
                            data,
                            events,
                            offset(0, count, EVENT_SIZE).unwrap_or(u32::MAX) as usize,
                        ) else {
                            return ERRNO_FAULT;
                        };
                        let mut parsed = Vec::with_capacity(count as usize);
                        for i in 0..count {
                            let sub = offset(subs, i, SUBSCRIPTION_SIZE).unwrap();
                            let userdata = read_u64(data, sub).unwrap();
                            let tag = data[(sub + 8) as usize];
                            let (deadline, error) = if tag == EVENTTYPE_CLOCK {
                                let timeout = read_u64(data, sub + 24).unwrap();
                                let flags = read_u16(data, sub + 40).unwrap();
                                let dl = if flags & SUBCLOCKFLAG_ABSTIME != 0 {
                                    timeout
                                } else {
                                    now.saturating_add(timeout)
                                };
                                (Some(dl), 0u16)
                            } else {
                                let fd = read_u32(data, sub + 16).unwrap() as i32;
                                (None, if is_stdio(fd) { 0 } else { ERRNO_BADF as u16 })
                            };
                            parsed.push((userdata, tag, deadline, error));
                        }
                        parsed
                    };

                    let only_clocks = parsed.iter().all(|&(_, tag, _, _)| tag == EVENTTYPE_CLOCK);
                    let wake = if only_clocks {
                        parsed.iter().filter_map(|&(_, _, d, _)| d).min()
                    } else {
                        None
                    };
                    {
                        let now = caller.data().shared.lock().unwrap().now_ns;
                        let mut st = caller.data().state.lock().unwrap();
                        if let Some(wake) = wake {
                            if wake > now {
                                st.wake_at_ns = wake;
                                st.poll_oneoff_sleep += 1;
                            } else {
                                st.wake_at_ns = now.saturating_add(10_000);
                                st.poll_oneoff_now += 1;
                            }
                        } else {
                            st.wake_at_ns = now.saturating_add(10_000);
                            st.poll_oneoff_fd += 1;
                        }
                    }
                    YieldOnce::new().await;

                    with_mem(&mut caller, |mem, store| {
                        let now = store.shared.lock().unwrap().now_ns;
                        let mut n = 0u32;
                        for (userdata, tag, deadline, error) in parsed {
                            if wake.is_some() && deadline.is_some_and(|d| d > now) {
                                continue;
                            }
                            let mut event = [0u8; EVENT_SIZE as usize];
                            event[..8].copy_from_slice(&userdata.to_le_bytes());
                            event[8..10].copy_from_slice(&error.to_le_bytes());
                            event[10] = tag;
                            write_bytes(mem, offset(events, n, EVENT_SIZE)?, &event)?;
                            n += 1;
                        }
                        write_u32(mem, nevents as u32, n)?;
                        Some(ERRNO_SUCCESS)
                    })
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("sched_yield");
    linker
        .func_wrap_async(
            WASI_MODULE,
            name,
            |caller: Caller<'_, ProcStoreData>, (): ()| {
                Box::new(async move {
                    {
                        let now = caller.data().shared.lock().unwrap().now_ns;
                        let mut st = caller.data().state.lock().unwrap();
                        st.sched_yields += 1;
                        // Go's wasip1 runtime has no blocking primitive: an idle
                        // goroutine parked in `notetsleepg` (e.g. os/signal's
                        // watcher) spins on `sched_yield` + `Gosched`. Charge a full
                        // millisecond per yield, the same granularity as the net
                        // overlay's retry sleep, so an idle spinner costs ~1 step/ms
                        // of virtual time instead of 10.
                        st.wake_at_ns = now.saturating_add(1_000_000);
                    }
                    YieldOnce::new().await;
                    ERRNO_SUCCESS
                })
            },
        )
        .map_err(|e| err(WASI_MODULE, name, e))?;

    let name = def("proc_exit");
    linker
        .func_wrap(WASI_MODULE, name, |code: i32| -> wasmtime::Result<()> {
            Err(wasmtime::Error::new(ProcExit(code)))
        })
        .map_err(|e| err(WASI_MODULE, name, e))?;

    // Stub any remaining WASI preview1 imports with ENOSYS.
    let mut stubbed = BTreeSet::new();
    for import in module.imports() {
        if import.module() != WASI_MODULE
            || defined_wasi.contains(import.name())
            || !stubbed.insert(import.name())
        {
            continue;
        }
        let ExternType::Func(ty) = import.ty() else {
            continue;
        };
        let returns_errno =
            ty.results().len() == 1 && matches!(ty.results().next(), Some(ValType::I32));
        let fname = import.name().to_string();
        linker
            .func_new(WASI_MODULE, import.name(), ty, move |_, _, results| {
                if returns_errno {
                    results[0] = Val::I32(ERRNO_NOSYS);
                    Ok(())
                } else {
                    Err(wasmtime::Error::msg(format!(
                        "{WASI_MODULE}::{fname} is not supported"
                    )))
                }
            })
            .map_err(|e| err(WASI_MODULE, import.name(), e))?;
    }

    // --- uatu virtual network & choices/assert host imports ---
    linker
        .func_wrap(
            UATU_MODULE,
            "net_listen",
            |mut caller: Caller<'_, ProcStoreData>, addr_ptr: i32, addr_len: i32| -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let bytes = slice(mem, addr_ptr as u32, addr_len as u32 as usize)?;
                    let Ok(addr) = std::str::from_utf8(bytes) else {
                        return Some(crate::net::ERR_INVAL);
                    };
                    Some(store.shared.lock().unwrap().net.listen(&store.name, addr))
                })
            },
        )
        .map_err(|e| err(UATU_MODULE, "net_listen", e))?;

    linker
        .func_wrap(
            UATU_MODULE,
            "net_accept",
            |caller: Caller<'_, ProcStoreData>, lid: i32| -> i32 {
                let store = caller.data();
                store.shared.lock().unwrap().net.accept(&store.name, lid)
            },
        )
        .map_err(|e| err(UATU_MODULE, "net_accept", e))?;

    linker
        .func_wrap(
            UATU_MODULE,
            "net_connect",
            |mut caller: Caller<'_, ProcStoreData>, addr_ptr: i32, addr_len: i32| -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let bytes = slice(mem, addr_ptr as u32, addr_len as u32 as usize)?;
                    let Ok(addr) = std::str::from_utf8(bytes) else {
                        return Some(crate::net::ERR_INVAL);
                    };
                    Some(store.shared.lock().unwrap().net.connect(&store.name, addr))
                })
            },
        )
        .map_err(|e| err(UATU_MODULE, "net_connect", e))?;

    linker
        .func_wrap(
            UATU_MODULE,
            "net_read",
            |mut caller: Caller<'_, ProcStoreData>, cid: i32, buf_ptr: i32, buf_len: i32| -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let dst = slice_mut(mem, buf_ptr as u32, buf_len as u32 as usize)?;
                    let r = store.shared.lock().unwrap().net.read(&store.name, cid, dst);
                    let mut st = store.state.lock().unwrap();
                    st.net_reads += 1;
                    if r == crate::net::ERR_AGAIN {
                        st.net_read_again += 1;
                    }
                    Some(r)
                })
            },
        )
        .map_err(|e| err(UATU_MODULE, "net_read", e))?;

    linker
        .func_wrap(
            UATU_MODULE,
            "net_write",
            |mut caller: Caller<'_, ProcStoreData>, cid: i32, buf_ptr: i32, buf_len: i32| -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let src = slice(mem, buf_ptr as u32, buf_len as u32 as usize)?;
                    let r = store
                        .shared
                        .lock()
                        .unwrap()
                        .net
                        .write(&store.name, cid, src);
                    store.state.lock().unwrap().net_writes += 1;
                    Some(r)
                })
            },
        )
        .map_err(|e| err(UATU_MODULE, "net_write", e))?;

    linker
        .func_wrap(
            UATU_MODULE,
            "net_shutdown",
            |caller: Caller<'_, ProcStoreData>, cid: i32, how: i32| -> i32 {
                let store = caller.data();
                store
                    .shared
                    .lock()
                    .unwrap()
                    .net
                    .shutdown(&store.name, cid, how)
            },
        )
        .map_err(|e| err(UATU_MODULE, "net_shutdown", e))?;

    linker
        .func_wrap(
            UATU_MODULE,
            "net_close",
            |caller: Caller<'_, ProcStoreData>, handle: i32| -> i32 {
                let store = caller.data();
                store.shared.lock().unwrap().net.close(&store.name, handle)
            },
        )
        .map_err(|e| err(UATU_MODULE, "net_close", e))?;

    linker
        .func_wrap(
            UATU_MODULE,
            "net_local_addr",
            |mut caller: Caller<'_, ProcStoreData>,
             handle: i32,
             buf_ptr: i32,
             buf_len: i32|
             -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let shared = store.shared.lock().unwrap();
                    let Some(addr) = shared.net.local_addr(&store.name, handle) else {
                        return Some(crate::net::ERR_BADF);
                    };
                    let b = addr.as_bytes();
                    let n = b.len().min(buf_len as u32 as usize);
                    write_bytes(mem, buf_ptr as u32, &b[..n])?;
                    Some(n as i32)
                })
            },
        )
        .map_err(|e| err(UATU_MODULE, "net_local_addr", e))?;

    linker
        .func_wrap(
            UATU_MODULE,
            "net_peer_addr",
            |mut caller: Caller<'_, ProcStoreData>,
             handle: i32,
             buf_ptr: i32,
             buf_len: i32|
             -> i32 {
                with_mem(&mut caller, |mem, store| {
                    let shared = store.shared.lock().unwrap();
                    let Some(addr) = shared.net.peer_addr(&store.name, handle) else {
                        return Some(crate::net::ERR_BADF);
                    };
                    let b = addr.as_bytes();
                    let n = b.len().min(buf_len as u32 as usize);
                    write_bytes(mem, buf_ptr as u32, &b[..n])?;
                    Some(n as i32)
                })
            },
        )
        .map_err(|e| err(UATU_MODULE, "net_peer_addr", e))?;

    linker
        .func_wrap(
            UATU_MODULE,
            "draw",
            |caller: Caller<'_, ProcStoreData>, bound: i64| -> i64 {
                let mut sh = caller.data().shared.lock().unwrap();
                if bound <= 0 {
                    sh.choices.next_u64() as i64
                } else {
                    sh.choices.draw(bound as u64) as i64
                }
            },
        )
        .map_err(|e| err(UATU_MODULE, "draw", e))?;

    linker
        .func_wrap(
            UATU_MODULE,
            "assert",
            |mut caller: Caller<'_, ProcStoreData>,
             kind: i32,
             name_ptr: i32,
             name_len: i32,
             ok: i32,
             detail_ptr: i32,
             detail_len: i32| {
                let Some(mem) = memory(&mut caller) else {
                    return;
                };
                let (data, store) = mem.data_and_store_mut(&mut caller);
                let name = slice(data, name_ptr as u32, name_len as u32 as usize)
                    .map(|b| String::from_utf8_lossy(b).into_owned())
                    .unwrap_or_default();
                let detail = slice(data, detail_ptr as u32, detail_len as u32 as usize)
                    .map(|b| String::from_utf8_lossy(b).into_owned())
                    .unwrap_or_default();
                let k = if kind == 1 {
                    AssertKind::Sometimes
                } else {
                    AssertKind::Always
                };
                store
                    .shared
                    .lock()
                    .unwrap()
                    .assertions
                    .push(GuestAssertion {
                        kind: k,
                        name,
                        ok: ok != 0,
                        detail,
                    });
            },
        )
        .map_err(|e| err(UATU_MODULE, "assert", e))?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::net::{ERR_CONNRESET, ERR_HOSTUNREACH};

    fn compile_wat(engine: &Engine, src: &str) -> Module {
        let wasm = wat::parse_str(src).expect("parse wat");
        Module::new(engine, &wasm).expect("compile wat")
    }

    #[test]
    fn sched_yield_advances_virtual_clock() {
        let engine = Cluster::new_engine().unwrap();
        let module = compile_wat(
            &engine,
            r#"(module
                (import "wasi_snapshot_preview1" "sched_yield" (func $yield (result i32)))
                (memory (export "memory") 1)
                (func (export "_start")
                    (local $i i32)
                    (loop $l
                        (drop (call $yield))
                        (local.set $i (i32.add (local.get $i) (i32.const 1)))
                        (br_if $l (i32.lt_u (local.get $i) (i32.const 5)))
                    )
                )
            )"#,
        );
        let mut cluster = Cluster::new(engine, 1);
        let t0 = cluster.now_ns();
        cluster
            .spawn(ProcessSpec {
                name: "spinner".to_string(),
                module,
                args: vec!["spinner".to_string()],
                env: vec![],
                vfs: Vfs::new(),
            })
            .unwrap();
        cluster.run_until(100, |c| c.proc_exit("spinner").is_some());
        assert_eq!(cluster.proc_exit("spinner"), Some(0));
        assert_eq!(cluster.proc_trap("spinner"), None);
        // Each sched_yield charges 1ms (1_000_000 ns).
        assert_eq!(cluster.now_ns() - t0, 5_000_000);
        let st = cluster.proc_state("spinner").unwrap();
        assert_eq!(st.sched_yields, 5);
        assert!(st.counters_summary().contains("yield=5"));
    }

    #[test]
    fn restart_drops_listeners_resets_connections_and_restarts_process() {
        let engine = Cluster::new_engine().unwrap();
        // Server listens on 10.0.0.1:80, accepts one connection, then loops yielding.
        let srv_mod = compile_wat(
            &engine,
            r#"(module
                (import "wasi_snapshot_preview1" "sched_yield" (func $yield (result i32)))
                (import "uatu" "net_listen" (func $listen (param i32 i32) (result i32)))
                (import "uatu" "net_accept" (func $accept (param i32) (result i32)))
                (memory (export "memory") 1)
                (data (i32.const 0) "10.0.0.1:80")
                (func (export "_start")
                    (local $lid i32)
                    (local $cid i32)
                    (local.set $lid (call $listen (i32.const 0) (i32.const 11)))
                    ;; Trap if bind failed (e.g. EADDRINUSE after restart).
                    (if (i32.lt_s (local.get $lid) (i32.const 0)) (then unreachable))
                    (loop $wait
                        (local.set $cid (call $accept (local.get $lid)))
                        (if (i32.lt_s (local.get $cid) (i32.const 0))
                            (then
                                (drop (call $yield))
                                (br $wait)
                            )
                        )
                    )
                    (loop $idle
                        (drop (call $yield))
                        (br $idle)
                    )
                )
            )"#,
        );
        // Client connects to 10.0.0.1:80, reads until ERR_CONNRESET, then exits with
        // the negated errno (104) once reset is observed.
        let cli_mod = compile_wat(
            &engine,
            r#"(module
                (import "wasi_snapshot_preview1" "sched_yield" (func $yield (result i32)))
                (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
                (import "uatu" "net_connect" (func $connect (param i32 i32) (result i32)))
                (import "uatu" "net_read" (func $read (param i32 i32 i32) (result i32)))
                (memory (export "memory") 1)
                (data (i32.const 0) "10.0.0.1:80")
                (func (export "_start")
                    (local $cid i32)
                    (local $n i32)
                    (loop $dial
                        (local.set $cid (call $connect (i32.const 0) (i32.const 11)))
                        (if (i32.lt_s (local.get $cid) (i32.const 0))
                            (then
                                (drop (call $yield))
                                (br $dial)
                            )
                        )
                    )
                    (loop $rd
                        (local.set $n (call $read (local.get $cid) (i32.const 64) (i32.const 16)))
                        (if (i32.eq (local.get $n) (i32.const -11))
                            (then
                                (drop (call $yield))
                                (br $rd)
                            )
                        )
                        (call $exit (i32.sub (i32.const 0) (local.get $n)))
                    )
                )
            )"#,
        );

        let mut cluster = Cluster::new(engine, 7);
        cluster
            .spawn(ProcessSpec {
                name: "server".to_string(),
                module: srv_mod,
                args: vec!["server".to_string()],
                env: vec![],
                vfs: Vfs::new(),
            })
            .unwrap();
        cluster
            .spawn(ProcessSpec {
                name: "client".to_string(),
                module: cli_mod,
                args: vec!["client".to_string()],
                env: vec![],
                vfs: Vfs::new(),
            })
            .unwrap();

        // Let client connect and block reading while server idles.
        cluster.run_until(20, |c| {
            c.proc_exit("client").is_some() || c.proc_trap("server").is_some()
        });
        assert_eq!(cluster.proc_exit("client"), None);
        assert_eq!(cluster.proc_trap("server"), None);

        // Restarting server must drop its listener (so it can re-bind without
        // EADDRINUSE) and reset client's active connection with ERR_CONNRESET.
        cluster.restart("server", 1).unwrap();
        cluster.run_until(20, |c| {
            c.proc_exit("client").is_some() || c.proc_trap("server").is_some()
        });
        assert_eq!(cluster.proc_trap("server"), None);
        assert_eq!(cluster.proc_exit("client"), Some(-ERR_CONNRESET));
    }

    #[test]
    fn partition_and_heal_mid_connection() {
        let engine = Cluster::new_engine().unwrap();
        // Server listens on 10.0.0.2:80 and accepts connections forever.
        let srv_mod = compile_wat(
            &engine,
            r#"(module
                (import "wasi_snapshot_preview1" "sched_yield" (func $yield (result i32)))
                (import "uatu" "net_listen" (func $listen (param i32 i32) (result i32)))
                (import "uatu" "net_accept" (func $accept (param i32) (result i32)))
                (memory (export "memory") 1)
                (data (i32.const 0) "10.0.0.2:80")
                (func (export "_start")
                    (local $lid i32)
                    (local.set $lid (call $listen (i32.const 0) (i32.const 11)))
                    (if (i32.lt_s (local.get $lid) (i32.const 0)) (then unreachable))
                    (loop $l
                        (drop (call $accept (local.get $lid)))
                        (drop (call $yield))
                        (br $l)
                    )
                )
            )"#,
        );
        // Client:
        // 1. Connects to server and reads until ERR_CONNRESET (-104).
        // 2. Retries connect; asserts it sees ERR_HOSTUNREACH (-113) while partitioned.
        // 3. Keeps retrying until heal lets connect succeed, then exits 0.
        let cli_mod = compile_wat(
            &engine,
            r#"(module
                (import "wasi_snapshot_preview1" "sched_yield" (func $yield (result i32)))
                (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
                (import "uatu" "net_connect" (func $connect (param i32 i32) (result i32)))
                (import "uatu" "net_read" (func $read (param i32 i32 i32) (result i32)))
                (memory (export "memory") 1)
                (data (i32.const 0) "10.0.0.2:80")
                (func (export "_start")
                    (local $cid i32)
                    (local $n i32)
                    (local $saw_unreach i32)
                    (loop $dial1
                        (local.set $cid (call $connect (i32.const 0) (i32.const 11)))
                        (if (i32.lt_s (local.get $cid) (i32.const 0))
                            (then (drop (call $yield)) (br $dial1))
                        )
                    )
                    (loop $rd
                        (local.set $n (call $read (local.get $cid) (i32.const 64) (i32.const 16)))
                        (if (i32.eq (local.get $n) (i32.const -11))
                            (then (drop (call $yield)) (br $rd))
                        )
                    )
                    ;; Must have seen ERR_CONNRESET (-104).
                    (if (i32.ne (local.get $n) (i32.const -104)) (then (call $exit (i32.const 1))))
                    (loop $dial2
                        (local.set $cid (call $connect (i32.const 0) (i32.const 11)))
                        (if (i32.eq (local.get $cid) (i32.const -113))
                            (then
                                (local.set $saw_unreach (i32.const 1))
                                (drop (call $yield))
                                (br $dial2)
                            )
                        )
                        (if (i32.lt_s (local.get $cid) (i32.const 0))
                            (then (drop (call $yield)) (br $dial2))
                        )
                    )
                    (if (i32.eqz (local.get $saw_unreach)) (then (call $exit (i32.const 2))))
                    (call $exit (i32.const 0))
                )
            )"#,
        );

        let mut cluster = Cluster::new(engine, 11);
        cluster
            .spawn(ProcessSpec {
                name: "server".to_string(),
                module: srv_mod,
                args: vec!["server".to_string()],
                env: vec![],
                vfs: Vfs::new(),
            })
            .unwrap();
        cluster
            .spawn(ProcessSpec {
                name: "client".to_string(),
                module: cli_mod,
                args: vec!["client".to_string()],
                env: vec![],
                vfs: Vfs::new(),
            })
            .unwrap();

        // Establish initial connection.
        cluster.run_until(10, |c| c.proc_exit("client").is_some());
        assert_eq!(cluster.proc_exit("client"), None);

        // Partition: resets active connection and causes reconnects to see ERR_HOSTUNREACH.
        cluster
            .shared()
            .lock()
            .unwrap()
            .net
            .partition("client", "server");
        cluster.run_until(10, |c| c.proc_exit("client").is_some());
        assert_eq!(cluster.proc_exit("client"), None);

        // Heal: reconnect succeeds and client exits 0.
        cluster
            .shared()
            .lock()
            .unwrap()
            .net
            .heal("client", "server");
        cluster.run_until(20, |c| c.proc_exit("client").is_some());
        assert_eq!(cluster.proc_exit("client"), Some(0));
        assert_eq!(cluster.proc_trap("server"), None);
        assert_eq!(cluster.proc_trap("client"), None);
        let _ = ERR_HOSTUNREACH;
    }
}
