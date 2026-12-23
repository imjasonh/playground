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
//!   There are no files or preopens. The environment is the engine's ([`crate::vm::DetEngine::with_env`]),
//!   empty by default.
//! - `poll_oneoff` on clocks alone moves the guest's clock to the earliest
//!   deadline and returns at once, so a sleep takes no real time. With any
//!   file descriptor subscribed, it reports every subscription ready, with
//!   `EBADF` for a descriptor other than stdin, stdout, or stderr.
//!
//! Any other `wasi_snapshot_preview1` import returns `ENOSYS`.

use crate::vfs::{self, Vfs, ROOT_PREOPEN_FD};
use crate::vm::VmStoreData;
use std::collections::BTreeSet;
use std::sync::Arc;
use wasmtime::{Caller, ExternType, Linker, Memory, Module, Val, ValType};

pub(crate) const MODULE: &str = "wasi_snapshot_preview1";

const ERRNO_SUCCESS: i32 = 0;
const ERRNO_BADF: i32 = 8;
const ERRNO_FAULT: i32 = 21;
const ERRNO_INVAL: i32 = 28;
const ERRNO_NOSYS: i32 = 52;
const ERRNO_SPIPE: i32 = 70;

const FILETYPE_CHARACTER_DEVICE: u8 = 2;

const EVENTTYPE_CLOCK: u8 = 0;
/// Bytes in a WASI `subscription` and an `event`.
const SUBSCRIPTION_SIZE: u32 = 48;
const EVENT_SIZE: u32 = 32;
/// The highest WASI clock ID, `thread_cputime_id`.
const MAX_CLOCK_ID: i32 = 3;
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
    /// NUL-terminated `KEY=VALUE\0` environment entries.
    pub env: Arc<[Vec<u8>]>,
    /// Deterministic in-memory virtual filesystem rooted at `/`.
    pub vfs: Vfs,
    /// How far `poll_oneoff` has moved this guest's clocks past the
    /// universe's clock.
    pub slept_ns: u64,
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

fn slice(mem: &[u8], ptr: u32, len: usize) -> Option<&[u8]> {
    let start = ptr as usize;
    mem.get(start..start.checked_add(len)?)
}

fn slice_mut(mem: &mut [u8], ptr: u32, len: usize) -> Option<&mut [u8]> {
    let start = ptr as usize;
    mem.get_mut(start..start.checked_add(len)?)
}

/// The address `n` elements of `size` bytes past `base`.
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
    // WASI filestat layout:
    // 0..8 dev, 8..16 ino, 16 filetype, 24..32 nlink, 32..40 size,
    // 40..48 atim, 48..56 mtim, 56..64 ctim.
    stat[16] = node.filetype();
    stat[24..32].copy_from_slice(&1u64.to_le_bytes());
    stat[32..40].copy_from_slice(&node.size().to_le_bytes());
    let m = node.mtime_ns().to_le_bytes();
    stat[40..48].copy_from_slice(&m);
    stat[48..56].copy_from_slice(&m);
    stat[56..64].copy_from_slice(&m);
}

fn virtual_ns(store: &VmStoreData) -> u64 {
    ((store.now_ms.max(0.0) * 1_000_000.0) as u64).saturating_add(store.wasi.slept_ns)
}

/// Reads the deadline of the clock subscription at `sub`, in the guest's
/// virtual nanoseconds.
fn clock_deadline(mem: &[u8], sub: u32, now: u64) -> Option<u64> {
    let timeout = read_u64(mem, sub + 24)?;
    let flags = read_u16(mem, sub + 40)?;
    Some(if flags & SUBCLOCKFLAG_ABSTIME != 0 {
        timeout
    } else {
        now.saturating_add(timeout)
    })
}

/// Defines the shim in `linker`, plus an `ENOSYS` stub for each other
/// `wasi_snapshot_preview1` function that `module` imports.
pub(crate) fn add_to_linker(
    linker: &mut Linker<VmStoreData>,
    module: &Module,
) -> Result<(), String> {
    let defined = define_shim(linker)?;
    let err = |name: &str, e: wasmtime::Error| format!("link {MODULE}::{name}: {e}");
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

/// Defines the `wasi_snapshot_preview1` functions the shim implements, and
/// returns their names.
pub(crate) fn define_shim(
    linker: &mut Linker<VmStoreData>,
) -> Result<BTreeSet<&'static str>, String> {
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
                    write_u32(mem, argc as u32, argv.len() as u32)?;
                    write_u32(
                        mem,
                        size as u32,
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
                        write_u32(mem, offset(argv as u32, i as u32, 4)?, at)?;
                        write_bytes(mem, at, arg)?;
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
                with_memory(&mut caller, |mem, store| {
                    let env = &store.wasi.env;
                    write_u32(mem, count as u32, env.len() as u32)?;
                    write_u32(
                        mem,
                        size as u32,
                        env.iter().map(|e| e.len()).sum::<usize>() as u32,
                    )?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("environ_get");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, environ: i32, buf: i32| -> i32 {
                with_memory(&mut caller, |mem, store| {
                    let mut at = buf as u32;
                    for (i, entry) in store.wasi.env.iter().enumerate() {
                        write_u32(mem, offset(environ as u32, i as u32, 4)?, at)?;
                        write_bytes(mem, at, entry)?;
                        at = at.checked_add(entry.len() as u32)?;
                    }
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("clock_res_get");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, id: i32, res: i32| -> i32 {
                if !(0..=MAX_CLOCK_ID).contains(&id) {
                    return ERRNO_INVAL;
                }
                with_memory(&mut caller, |mem, _| {
                    write_u64(mem, res as u32, 1_000_000)?;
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
            |mut caller: Caller<'_, VmStoreData>, id: i32, _precision: i64, out: i32| -> i32 {
                if !(0..=MAX_CLOCK_ID).contains(&id) {
                    return ERRNO_INVAL;
                }
                with_memory(&mut caller, |mem, store| {
                    write_u64(mem, out as u32, virtual_ns(store))?;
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
                    let out = slice_mut(mem, buf as u32, len as u32 as usize)?;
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
                with_memory(&mut caller, |mem, store| {
                    let vecs = iovecs(mem, iovs as u32, count as u32)?;
                    if fd == 1 || fd == 2 {
                        let mut total = 0usize;
                        for (buf, len) in vecs {
                            let bytes = slice(mem, buf, len)?;
                            let sink = if fd == 1 {
                                &mut store.wasi.stdout
                            } else {
                                &mut store.wasi.stderr
                            };
                            capture(sink, bytes);
                            total = total.saturating_add(len);
                        }
                        write_u32(
                            mem,
                            nwritten as u32,
                            u32::try_from(total).unwrap_or(u32::MAX),
                        )?;
                        return Some(ERRNO_SUCCESS);
                    }
                    let now = virtual_ns(store);
                    let Some(open) = store.wasi.vfs.get_fd(fd) else {
                        return Some(ERRNO_BADF);
                    };
                    let mut pos = if open.append {
                        store.wasi.vfs.stat_fd(fd).map(|n| n.size()).unwrap_or(0)
                    } else {
                        open.pos
                    };
                    let mut total = 0usize;
                    for (buf, len) in vecs {
                        let bytes = slice(mem, buf, len)?.to_vec();
                        match store.wasi.vfs.write_at(fd, pos, &bytes, now) {
                            Ok(n) => {
                                pos = pos.saturating_add(n as u64);
                                total = total.saturating_add(n);
                            }
                            Err(e) => return Some(e),
                        }
                    }
                    if let Some(open) = store.wasi.vfs.get_fd_mut(fd) {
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
        .map_err(|e| err(name, e))?;

    let name = def("fd_pwrite");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>,
             fd: i32,
             iovs: i32,
             count: i32,
             off: i64,
             nwritten: i32|
             -> i32 {
                if off < 0 {
                    return ERRNO_INVAL;
                }
                with_memory(&mut caller, |mem, store| {
                    let vecs = iovecs(mem, iovs as u32, count as u32)?;
                    let now = virtual_ns(store);
                    let mut pos = off as u64;
                    let mut total = 0usize;
                    for (buf, len) in vecs {
                        let bytes = slice(mem, buf, len)?.to_vec();
                        match store.wasi.vfs.write_at(fd, pos, &bytes, now) {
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
                with_memory(&mut caller, |mem, store| {
                    let vecs = iovecs(mem, iovs as u32, count as u32)?;
                    if fd == 0 {
                        let wasi = &mut store.wasi;
                        let mut pos = wasi.stdin_pos;
                        for (buf, len) in vecs {
                            let rest = &wasi.stdin[pos..];
                            let n = rest.len().min(len);
                            slice_mut(mem, buf, n)?.copy_from_slice(&rest[..n]);
                            pos += n;
                            if n < len {
                                break;
                            }
                        }
                        let total = pos - wasi.stdin_pos;
                        write_u32(mem, nread as u32, u32::try_from(total).ok()?)?;
                        wasi.stdin_pos = pos;
                        return Some(ERRNO_SUCCESS);
                    }
                    let Some(open) = store.wasi.vfs.get_fd(fd) else {
                        return Some(ERRNO_BADF);
                    };
                    let mut pos = open.pos;
                    let mut total = 0usize;
                    for (buf, len) in vecs {
                        let dst = slice_mut(mem, buf, len)?;
                        match store.wasi.vfs.read_at(fd, pos, dst) {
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
                    if let Some(open) = store.wasi.vfs.get_fd_mut(fd) {
                        open.pos = pos;
                    }
                    write_u32(mem, nread as u32, u32::try_from(total).ok()?)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("fd_pread");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>,
             fd: i32,
             iovs: i32,
             count: i32,
             off: i64,
             nread: i32|
             -> i32 {
                if off < 0 {
                    return ERRNO_INVAL;
                }
                with_memory(&mut caller, |mem, store| {
                    let vecs = iovecs(mem, iovs as u32, count as u32)?;
                    let mut pos = off as u64;
                    let mut total = 0usize;
                    for (buf, len) in vecs {
                        let dst = slice_mut(mem, buf, len)?;
                        match store.wasi.vfs.read_at(fd, pos, dst) {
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
        .map_err(|e| err(name, e))?;

    let name = def("fd_fdstat_get");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, fd: i32, out: i32| -> i32 {
                with_memory(&mut caller, |mem, store| {
                    let (ftype, flags): (u8, u16) = if is_stdio(fd) {
                        (FILETYPE_CHARACTER_DEVICE, 0)
                    } else if let Some(open) = store.wasi.vfs.get_fd(fd) {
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
        .map_err(|e| err(name, e))?;

    let name = def("fd_fdstat_set_flags");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, fd: i32, flags: i32| -> i32 {
                if is_stdio(fd) {
                    return ERRNO_SUCCESS;
                }
                let Some(open) = caller.data_mut().wasi.vfs.get_fd_mut(fd) else {
                    return ERRNO_BADF;
                };
                open.append = (flags as u32) & vfs::FDFLAGS_APPEND != 0;
                ERRNO_SUCCESS
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("fd_filestat_get");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, fd: i32, out: i32| -> i32 {
                with_memory(&mut caller, |mem, store| {
                    let mut stat = [0u8; 64];
                    if is_stdio(fd) {
                        stat[16] = FILETYPE_CHARACTER_DEVICE;
                    } else {
                        match store.wasi.vfs.stat_fd(fd) {
                            Ok(node) => encode_filestat(&mut stat, node),
                            Err(e) => return Some(e),
                        }
                    }
                    write_bytes(mem, out as u32, &stat)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("path_filestat_get");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>,
             dirfd: i32,
             _flags: i32,
             path_ptr: i32,
             path_len: i32,
             out: i32|
             -> i32 {
                with_memory(&mut caller, |mem, store| {
                    let path_bytes = slice(mem, path_ptr as u32, path_len as u32 as usize)?;
                    let Ok(path_str) = std::str::from_utf8(path_bytes) else {
                        return Some(ERRNO_INVAL);
                    };
                    let mut stat = [0u8; 64];
                    match store.wasi.vfs.stat_path(dirfd, path_str) {
                        Ok(node) => encode_filestat(&mut stat, node),
                        Err(e) => return Some(e),
                    }
                    write_bytes(mem, out as u32, &stat)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("fd_filestat_set_size");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, fd: i32, size: i64| -> i32 {
                if size < 0 {
                    return ERRNO_INVAL;
                }
                let now = virtual_ns(caller.data());
                caller.data_mut().wasi.vfs.set_size(fd, size as u64, now)
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("fd_filestat_set_times");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>,
             fd: i32,
             _atim: i64,
             mtim: i64,
             fst_flags: i32|
             -> i32 {
                let now = virtual_ns(caller.data());
                let mtime = if (fst_flags & 8) != 0 {
                    now
                } else if (fst_flags & 4) != 0 {
                    mtim as u64
                } else {
                    return ERRNO_SUCCESS;
                };
                caller.data_mut().wasi.vfs.set_mtime_fd(fd, mtime)
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("path_filestat_set_times");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>,
             dirfd: i32,
             _flags: i32,
             path_ptr: i32,
             path_len: i32,
             _atim: i64,
             mtim: i64,
             fst_flags: i32|
             -> i32 {
                with_memory(&mut caller, |mem, store| {
                    let path_bytes = slice(mem, path_ptr as u32, path_len as u32 as usize)?;
                    let Ok(path_str) = std::str::from_utf8(path_bytes) else {
                        return Some(ERRNO_INVAL);
                    };
                    let now = virtual_ns(store);
                    let mtime = if (fst_flags & 8) != 0 {
                        now
                    } else if (fst_flags & 4) != 0 {
                        mtim as u64
                    } else {
                        return Some(ERRNO_SUCCESS);
                    };
                    Some(store.wasi.vfs.set_mtime_path(dirfd, path_str, mtime))
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("fd_prestat_get");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, fd: i32, out: i32| -> i32 {
                if fd != ROOT_PREOPEN_FD {
                    return ERRNO_BADF;
                }
                with_memory(&mut caller, |mem, _| {
                    // tag = 0 (PREOPENTYPE_DIR), pr_name_len = 1 ("/")
                    let mut buf = [0u8; 8];
                    buf[4..8].copy_from_slice(&1u32.to_le_bytes());
                    write_bytes(mem, out as u32, &buf)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("fd_prestat_dir_name");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, fd: i32, path: i32, path_len: i32| -> i32 {
                if fd != ROOT_PREOPEN_FD {
                    return ERRNO_BADF;
                }
                if path_len < 1 {
                    return ERRNO_INVAL;
                }
                with_memory(&mut caller, |mem, _| {
                    write_bytes(mem, path as u32, b"/")?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("path_open");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>,
             dirfd: i32,
             _dirflags: i32,
             path_ptr: i32,
             path_len: i32,
             oflags: i32,
             _fs_rights_base: i64,
             _fs_rights_inheriting: i64,
             fdflags: i32,
             out_fd: i32|
             -> i32 {
                with_memory(&mut caller, |mem, store| {
                    let path_bytes = slice(mem, path_ptr as u32, path_len as u32 as usize)?;
                    let Ok(path_str) = std::str::from_utf8(path_bytes) else {
                        return Some(ERRNO_INVAL);
                    };
                    let now = virtual_ns(store);
                    match store
                        .wasi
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
        .map_err(|e| err(name, e))?;

    let name = def("fd_readdir");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>,
             fd: i32,
             buf_ptr: i32,
             buf_len: i32,
             cookie: i64,
             bufused: i32|
             -> i32 {
                with_memory(&mut caller, |mem, store| {
                    let entries = match store.wasi.vfs.list_dir(fd) {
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
        .map_err(|e| err(name, e))?;

    let name = def("path_create_directory");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>,
             dirfd: i32,
             path_ptr: i32,
             path_len: i32|
             -> i32 {
                with_memory(&mut caller, |mem, store| {
                    let path_bytes = slice(mem, path_ptr as u32, path_len as u32 as usize)?;
                    let Ok(path_str) = std::str::from_utf8(path_bytes) else {
                        return Some(ERRNO_INVAL);
                    };
                    let now = virtual_ns(store);
                    Some(store.wasi.vfs.mkdir(dirfd, path_str, now))
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("path_unlink_file");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>,
             dirfd: i32,
             path_ptr: i32,
             path_len: i32|
             -> i32 {
                with_memory(&mut caller, |mem, store| {
                    let path_bytes = slice(mem, path_ptr as u32, path_len as u32 as usize)?;
                    let Ok(path_str) = std::str::from_utf8(path_bytes) else {
                        return Some(ERRNO_INVAL);
                    };
                    Some(store.wasi.vfs.unlink_file(dirfd, path_str))
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("path_remove_directory");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>,
             dirfd: i32,
             path_ptr: i32,
             path_len: i32|
             -> i32 {
                with_memory(&mut caller, |mem, store| {
                    let path_bytes = slice(mem, path_ptr as u32, path_len as u32 as usize)?;
                    let Ok(path_str) = std::str::from_utf8(path_bytes) else {
                        return Some(ERRNO_INVAL);
                    };
                    Some(store.wasi.vfs.rmdir(dirfd, path_str))
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("path_rename");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>,
             old_fd: i32,
             old_ptr: i32,
             old_len: i32,
             new_fd: i32,
             new_ptr: i32,
             new_len: i32|
             -> i32 {
                with_memory(&mut caller, |mem, store| {
                    let old_bytes = slice(mem, old_ptr as u32, old_len as u32 as usize)?;
                    let new_bytes = slice(mem, new_ptr as u32, new_len as u32 as usize)?;
                    let (Ok(old_s), Ok(new_s)) = (
                        std::str::from_utf8(old_bytes),
                        std::str::from_utf8(new_bytes),
                    ) else {
                        return Some(ERRNO_INVAL);
                    };
                    Some(store.wasi.vfs.rename(old_fd, old_s, new_fd, new_s))
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("fd_close");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, fd: i32| -> i32 {
                if is_stdio(fd) {
                    ERRNO_SUCCESS
                } else {
                    caller.data_mut().wasi.vfs.close(fd)
                }
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("fd_seek");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>,
             fd: i32,
             delta: i64,
             whence: i32,
             newoffset: i32|
             -> i32 {
                if is_stdio(fd) {
                    return ERRNO_SPIPE;
                }
                with_memory(&mut caller, |mem, store| {
                    match store.wasi.vfs.seek(fd, delta, whence as u8) {
                        Ok(pos) => {
                            write_u64(mem, newoffset as u32, pos)?;
                            Some(ERRNO_SUCCESS)
                        }
                        Err(e) => Some(e),
                    }
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("fd_tell");
    linker
        .func_wrap(
            MODULE,
            name,
            |mut caller: Caller<'_, VmStoreData>, fd: i32, out: i32| -> i32 {
                if is_stdio(fd) {
                    return ERRNO_SPIPE;
                }
                with_memory(&mut caller, |mem, store| {
                    let Some(open) = store.wasi.vfs.get_fd(fd) else {
                        return Some(ERRNO_BADF);
                    };
                    write_u64(mem, out as u32, open.pos)?;
                    Some(ERRNO_SUCCESS)
                })
            },
        )
        .map_err(|e| err(name, e))?;

    let name = def("fd_sync");
    linker
        .func_wrap(MODULE, name, |_: i32| -> i32 { ERRNO_SUCCESS })
        .map_err(|e| err(name, e))?;

    let name = def("fd_datasync");
    linker
        .func_wrap(MODULE, name, |_: i32| -> i32 { ERRNO_SUCCESS })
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
                let (subs, events, count) = (subs as u32, events as u32, count as u32);
                if count == 0 {
                    return ERRNO_INVAL;
                }
                with_memory(&mut caller, |mem, store| {
                    slice(mem, subs, offset(0, count, SUBSCRIPTION_SIZE)? as usize)?;
                    slice(mem, events, offset(0, count, EVENT_SIZE)? as usize)?;
                    let now = virtual_ns(store);
                    // (userdata, tag, deadline for a clock, error for an fd)
                    let mut parsed = Vec::with_capacity(count as usize);
                    for i in 0..count {
                        let sub = offset(subs, i, SUBSCRIPTION_SIZE)?;
                        let userdata = read_u64(mem, sub)?;
                        let tag = *slice(mem, sub + 8, 1)?.first()?;
                        let (deadline, error) = if tag == EVENTTYPE_CLOCK {
                            (Some(clock_deadline(mem, sub, now)?), 0)
                        } else {
                            let fd = read_u32(mem, sub + 16)? as i32;
                            (None, if is_stdio(fd) { 0 } else { ERRNO_BADF as u16 })
                        };
                        parsed.push((userdata, tag, deadline, error));
                    }
                    let only_clocks = parsed.iter().all(|&(_, tag, _, _)| tag == EVENTTYPE_CLOCK);
                    let wake = if only_clocks {
                        parsed.iter().filter_map(|&(_, _, d, _)| d).min()
                    } else {
                        None
                    };
                    if let Some(wake) = wake {
                        store.wasi.slept_ns += wake.saturating_sub(now);
                    }
                    let mut n = 0u32;
                    for (userdata, tag, deadline, error) in parsed {
                        if wake.is_some_and(|w| deadline.is_some_and(|d| d > w)) {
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

    Ok(defined)
}
