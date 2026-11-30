//! Deterministic WASI preview1 shim.
//!
//! Guests built for `wasm32-wasip1` link against this in place of a real
//! WASI runtime. Everything it returns comes from the VM's own state, so runs
//! replay exactly:
//!
//! - stdin is the operation's bytes, and stdout and stderr are captured.
//! - The clocks read the universe's virtual clock, plus however far the
//!   guest has slept.
//! - `random_get` draws from a per-VM generator saved in snapshots.
//! - The arguments are the engine's ([`crate::vm::DetEngine::with_args`]).
//!   There are no files, preopens, or environment variables.
//! - `poll_oneoff` on clocks alone moves the guest's clock to the earliest
//!   deadline and returns at once, so a sleep takes no real time. With any
//!   file descriptor subscribed, it reports every subscription ready.
//!
//! Any other `wasi_snapshot_preview1` import returns `ENOSYS`.

use crate::vm::VmStoreData;
use std::collections::BTreeSet;
use std::sync::Arc;
use wasmtime::{Caller, ExternType, Linker, Memory, Module, Val, ValType};

const MODULE: &str = "wasi_snapshot_preview1";

const ERRNO_SUCCESS: i32 = 0;
const ERRNO_BADF: i32 = 8;
const ERRNO_FAULT: i32 = 21;
const ERRNO_NOSYS: i32 = 52;
const ERRNO_SPIPE: i32 = 70;

const FILETYPE_CHARACTER_DEVICE: u8 = 2;

const EVENTTYPE_CLOCK: u8 = 0;
const SUBCLOCKFLAG_ABSTIME: u16 = 1;

/// Bytes kept of each of stdout and stderr. A warm instance runs many
/// operations, so the capture is bounded.
const MAX_CAPTURE: usize = 1 << 20;

const PROGRAM_NAME: &[u8] = b"guest\0";

/// The guest called `proc_exit`. Host functions return it as an error to
/// unwind the guest's stack.
#[derive(Debug)]
pub(crate) struct ProcExit(pub i32);

impl std::fmt::Display for ProcExit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "proc_exit({})", self.0)
    }
}

impl std::error::Error for ProcExit {}

/// WASI state of one guest VM.
#[derive(Debug, Clone, Default)]
pub(crate) struct WasiState {
    pub stdin: Vec<u8>,
    pub stdin_pos: usize,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    /// NUL-terminated arguments. Empty means the program name alone.
    pub args: Arc<[Vec<u8>]>,
    /// How far `poll_oneoff` has moved this guest's clocks past the
    /// universe's clock.
    slept_ns: u64,
    rng: u64,
}

impl WasiState {
    pub fn seed_random(&mut self, seed: u64) {
        self.rng = seed;
    }

    fn argv(&self) -> Vec<&[u8]> {
        if self.args.is_empty() {
            vec![PROGRAM_NAME]
        } else {
            self.args.iter().map(Vec::as_slice).collect()
        }
    }

    pub fn next_random(&mut self) -> u64 {
        self.rng = self.rng.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.rng;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

fn capture(buf: &mut Vec<u8>, bytes: &[u8]) {
    let room = MAX_CAPTURE.saturating_sub(buf.len());
    buf.extend_from_slice(&bytes[..bytes.len().min(room)]);
}

fn memory(caller: &mut Caller<'_, VmStoreData>) -> Option<Memory> {
    caller.get_export("memory").and_then(|e| e.into_memory())
}

fn slice(mem: &[u8], ptr: i32, len: usize) -> Option<&[u8]> {
    let start = ptr as u32 as usize;
    mem.get(start..start.checked_add(len)?)
}

fn slice_mut(mem: &mut [u8], ptr: i32, len: usize) -> Option<&mut [u8]> {
    let start = ptr as u32 as usize;
    mem.get_mut(start..start.checked_add(len)?)
}

fn read_u32(mem: &[u8], ptr: i32) -> Option<u32> {
    Some(u32::from_le_bytes(slice(mem, ptr, 4)?.try_into().ok()?))
}

fn write_bytes(mem: &mut [u8], ptr: i32, bytes: &[u8]) -> Option<()> {
    slice_mut(mem, ptr, bytes.len())?.copy_from_slice(bytes);
    Some(())
}

fn write_u32(mem: &mut [u8], ptr: i32, v: u32) -> Option<()> {
    write_bytes(mem, ptr, &v.to_le_bytes())
}

fn write_u64(mem: &mut [u8], ptr: i32, v: u64) -> Option<()> {
    write_bytes(mem, ptr, &v.to_le_bytes())
}

/// Runs `f` over the guest's memory and store data, and maps a memory
/// access out of bounds to `EFAULT`.
fn with_memory(
    caller: &mut Caller<'_, VmStoreData>,
    f: impl FnOnce(&mut [u8], &mut VmStoreData) -> Option<i32>,
) -> i32 {
    let Some(mem) = memory(caller) else {
        return ERRNO_FAULT;
    };
    let (data, store) = mem.data_and_store_mut(caller);
    f(data, store).unwrap_or(ERRNO_FAULT)
}

/// Reads an `iovec` array: `(buf, buf_len)` pairs of `u32`.
fn iovecs(mem: &[u8], iovs: i32, count: i32) -> Option<Vec<(i32, usize)>> {
    (0..count as u32)
        .map(|i| {
            let at = (iovs as u32).checked_add(i.checked_mul(8)?)? as i32;
            Some((read_u32(mem, at)? as i32, read_u32(mem, at + 4)? as usize))
        })
        .collect()
}

fn is_stdio(fd: i32) -> bool {
    (0..=2).contains(&fd)
}

fn virtual_ns(store: &VmStoreData) -> u64 {
    ((store.now_ms.max(0.0) * 1_000_000.0) as u64).saturating_add(store.wasi.slept_ns)
}

fn read_u64(mem: &[u8], ptr: i32) -> Option<u64> {
    Some(u64::from_le_bytes(slice(mem, ptr, 8)?.try_into().ok()?))
}

/// Defines the shim in `linker`, plus an `ENOSYS` stub for each other
/// `wasi_snapshot_preview1` function that `module` imports.
pub(crate) fn add_to_linker(
    linker: &mut Linker<VmStoreData>,
    module: &Module,
) -> Result<(), String> {
    let mut defined = BTreeSet::new();
    let mut def = |name: &'static str| {
        defined.insert(name);
        name
    };
    let err = |name: &str, e: wasmtime::Error| format!("link {MODULE}::{name}: {e}");

    let name = def("args_sizes_get");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, argc: i32, size: i32| -> i32 {
                with_memory(&mut caller, |mem, store| {
                    let argv = store.wasi.argv();
                    write_u32(mem, argc, argv.len() as u32)?;
                    write_u32(
                        mem,
                        size,
                        argv.iter().map(|a| a.len()).sum::<usize>() as u32,
                    )?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("args_get");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, argv: i32, buf: i32| -> i32 {
                with_memory(&mut caller, |mem, store| {
                    let mut at = buf as u32;
                    for (i, arg) in store.wasi.argv().into_iter().enumerate() {
                        write_u32(mem, (argv as u32).checked_add(4 * i as u32)? as i32, at)?;
                        write_bytes(mem, at as i32, arg)?;
                        at = at.checked_add(arg.len() as u32)?;
                    }
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("environ_sizes_get");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, count: i32, size: i32| -> i32 {
                with_memory(&mut caller, |mem, _| {
                    write_u32(mem, count, 0)?;
                    write_u32(mem, size, 0)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("environ_get");
    linker
        .func_wrap(MODULE, name, |_: i32, _: i32| -> i32 { ERRNO_SUCCESS })
        .map_err(|e| err(name, e))?;

    let name = def("clock_res_get");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, _id: i32, res: i32| -> i32 {
                with_memory(&mut caller, |mem, _| {
                    write_u64(mem, res, 1_000_000)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("clock_time_get");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, _id: i32, _precision: i64, out: i32| -> i32 {
                with_memory(&mut caller, |mem, store| {
                    write_u64(mem, out, virtual_ns(store))?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("random_get");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, buf: i32, len: i32| -> i32 {
                with_memory(&mut caller, |mem, store| {
                    let out = slice_mut(mem, buf, len as u32 as usize)?;
                    for chunk in out.chunks_mut(8) {
                        let r = store.wasi.next_random().to_le_bytes();
                        chunk.copy_from_slice(&r[..chunk.len()]);
                    }
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("fd_write");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>,
             fd: i32,
             iovs: i32,
             count: i32,
             nwritten: i32|
             -> i32 {
                if fd != 1 && fd != 2 {
                    return ERRNO_BADF;
                }
                with_memory(&mut caller, |mem, store| {
                    let mut total = 0usize;
                    for (buf, len) in iovecs(mem, iovs, count)? {
                        let bytes = slice(mem, buf, len)?;
                        let sink = if fd == 1 {
                            &mut store.wasi.stdout
                        } else {
                            &mut store.wasi.stderr
                        };
                        capture(sink, bytes);
                        total += len;
                    }
                    write_u32(mem, nwritten, total as u32)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("fd_read");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>,
             fd: i32,
             iovs: i32,
             count: i32,
             nread: i32|
             -> i32 {
                if fd != 0 {
                    return ERRNO_BADF;
                }
                with_memory(&mut caller, |mem, store| {
                    let mut total = 0usize;
                    for (buf, len) in iovecs(mem, iovs, count)? {
                        let wasi = &mut store.wasi;
                        let rest = &wasi.stdin[wasi.stdin_pos..];
                        let n = rest.len().min(len);
                        slice_mut(mem, buf, n)?.copy_from_slice(&rest[..n]);
                        wasi.stdin_pos += n;
                        total += n;
                        if n < len {
                            break;
                        }
                    }
                    write_u32(mem, nread, total as u32)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("fd_fdstat_get");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, fd: i32, out: i32| -> i32 {
                if !is_stdio(fd) {
                    return ERRNO_BADF;
                }
                with_memory(&mut caller, |mem, _| {
                    let mut stat = [0u8; 24];
                    stat[0] = FILETYPE_CHARACTER_DEVICE;
                    stat[8..16].copy_from_slice(&u64::MAX.to_le_bytes());
                    write_bytes(mem, out, &stat)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("fd_filestat_get");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, fd: i32, out: i32| -> i32 {
                if !is_stdio(fd) {
                    return ERRNO_BADF;
                }
                with_memory(&mut caller, |mem, _| {
                    let mut stat = [0u8; 64];
                    stat[16] = FILETYPE_CHARACTER_DEVICE;
                    write_bytes(mem, out, &stat)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("fd_prestat_get");
    linker
        .func_wrap(MODULE, name, |_: i32, _: i32| -> i32 { ERRNO_BADF })
        .map_err(|e| err(name, e))?;

    let name = def("fd_prestat_dir_name");
    linker
        .func_wrap(MODULE, name, |_: i32, _: i32, _: i32| -> i32 { ERRNO_BADF })
        .map_err(|e| err(name, e))?;

    let name = def("fd_close");
    linker
        .func_wrap(MODULE, name, |fd: i32| -> i32 {
            if is_stdio(fd) {
                ERRNO_SUCCESS
            } else {
                ERRNO_BADF
            }
        })
        .map_err(|e| err(name, e))?;

    let name = def("fd_seek");
    linker
        .func_wrap(MODULE, name, |fd: i32, _: i64, _: i32, _: i32| -> i32 {
            if is_stdio(fd) {
                ERRNO_SPIPE
            } else {
                ERRNO_BADF
            }
        })
        .map_err(|e| err(name, e))?;

    let name = def("poll_oneoff");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>,
             subs: i32,
             events: i32,
             count: i32,
             nevents: i32|
             -> i32 {
                with_memory(&mut caller, |mem, store| {
                    let now = virtual_ns(store);
                    // (userdata, tag, deadline for a clock)
                    let mut parsed = Vec::with_capacity(count as u32 as usize);
                    for i in 0..count as u32 {
                        let sub = (subs as u32).checked_add(i.checked_mul(48)?)? as i32;
                        let userdata = read_u64(mem, sub)?;
                        let tag = *slice(mem, sub + 8, 1)?.first()?;
                        let deadline = (tag == EVENTTYPE_CLOCK)
                            .then(|| {
                                let timeout = read_u64(mem, sub + 24)?;
                                let flags =
                                    u16::from_le_bytes(slice(mem, sub + 40, 2)?.try_into().ok()?);
                                Some(if flags & SUBCLOCKFLAG_ABSTIME != 0 {
                                    timeout
                                } else {
                                    now.saturating_add(timeout)
                                })
                            })
                            .flatten();
                        parsed.push((userdata, tag, deadline));
                    }
                    let only_clocks = parsed.iter().all(|&(_, tag, _)| tag == EVENTTYPE_CLOCK);
                    let wake = if only_clocks {
                        parsed.iter().filter_map(|&(_, _, d)| d).min()
                    } else {
                        None
                    };
                    if let Some(wake) = wake {
                        store.wasi.slept_ns += wake.saturating_sub(now);
                    }
                    let mut n = 0u32;
                    for (userdata, tag, deadline) in parsed {
                        if wake.is_some_and(|w| deadline.is_some_and(|d| d > w)) {
                            continue;
                        }
                        let mut event = [0u8; 32];
                        event[..8].copy_from_slice(&userdata.to_le_bytes());
                        event[10] = tag;
                        let at = (events as u32).checked_add(n.checked_mul(32)?)? as i32;
                        write_bytes(mem, at, &event)?;
                        n += 1;
                    }
                    write_u32(mem, nevents, n)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("sched_yield");
    linker
        .func_wrap(MODULE, name, || -> i32 { ERRNO_SUCCESS })
        .map_err(|e| err(name, e))?;

    let name = def("proc_exit");
    linker
        .func_wrap(MODULE, name, |code: i32| -> wasmtime::Result<()> {
            Err(wasmtime::Error::new(ProcExit(code)))
        })
        .map_err(|e| err(name, e))?;

    let mut stubbed = BTreeSet::new();
    for import in module.imports() {
        // A module can import one name more than once; Go's wasip1 binaries do.
        if import.module() != MODULE
            || defined.contains(import.name())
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
            .func_new(MODULE, import.name(), ty, move |_, _, results| {
                if returns_errno {
                    results[0] = Val::I32(ERRNO_NOSYS);
                    Ok(())
                } else {
                    Err(wasmtime::Error::msg(format!(
                        "{MODULE}::{fname} is not supported"
                    )))
                }
            })
            .map_err(|e| err(import.name(), e))?;
    }
    Ok(())
}
