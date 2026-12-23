//! `uatu check`: lists the imports of a guest that uatu doesn't implement,
//! so unsupported calls show up before a run instead of one at a time
//! during it.

use crate::vm::defined_imports;
use crate::wasi;
use std::collections::BTreeSet;
use std::fmt;
use wasmparser::{CompositeInnerType, Parser, Payload, TypeRef};

/// What a guest VM does with an import it doesn't implement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Gap {
    /// A `wasi_snapshot_preview1` function that returns an errno. It returns
    /// `ENOSYS`.
    Enosys,
    /// A function that traps when the guest calls it.
    Traps,
    /// A memory, table, global, or tag. The guest doesn't load.
    Missing,
}

impl fmt::Display for Gap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Gap::Enosys => "returns ENOSYS",
            Gap::Traps => "traps when called",
            Gap::Missing => "not provided; the guest won't load",
        })
    }
}

/// An import that uatu doesn't implement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnsupportedImport {
    pub module: String,
    pub name: String,
    pub gap: Gap,
}

/// Returns the imports of `wasm` that a guest VM doesn't implement, sorted
/// by module and name, and the number of distinct imports.
pub fn unsupported_imports(wasm: &[u8]) -> Result<(Vec<UnsupportedImport>, usize), String> {
    let defined = defined_imports()?;
    // For each function type: whether it returns a single i32, an errno.
    let mut returns_errno = Vec::new();
    let mut imports = BTreeSet::new();
    for payload in Parser::new(0).parse_all(wasm) {
        match payload.map_err(|e| format!("invalid wasm: {e}"))? {
            Payload::TypeSection(reader) => {
                for group in reader {
                    let group = group.map_err(|e| format!("invalid type section: {e}"))?;
                    for ty in group.into_types() {
                        returns_errno.push(match &ty.composite_type.inner {
                            CompositeInnerType::Func(f) => {
                                f.results() == [wasmparser::ValType::I32]
                            }
                            _ => false,
                        });
                    }
                }
            }
            Payload::ImportSection(reader) => {
                for import in reader {
                    let import = import.map_err(|e| format!("invalid import section: {e}"))?;
                    let errno = match import.ty {
                        TypeRef::Func(idx) => {
                            Some(returns_errno.get(idx as usize).copied().unwrap_or(false))
                        }
                        _ => None,
                    };
                    imports.insert((import.module.to_string(), import.name.to_string(), errno));
                }
            }
            _ => {}
        }
    }
    let total = imports
        .iter()
        .map(|(m, n, _)| (m, n))
        .collect::<BTreeSet<_>>()
        .len();
    let mut gaps = Vec::new();
    let mut seen = BTreeSet::new();
    for (module, name, errno) in imports {
        if defined.contains(&(module.as_str(), name.as_str()))
            || !seen.insert((module.clone(), name.clone()))
        {
            continue;
        }
        let gap = match errno {
            None => Gap::Missing,
            Some(true) if module == wasi::MODULE => Gap::Enosys,
            Some(_) => Gap::Traps,
        };
        gaps.push(UnsupportedImport { module, name, gap });
    }
    Ok((gaps, total))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(wat: &str) -> (Vec<UnsupportedImport>, usize) {
        unsupported_imports(&wat::parse_str(wat).unwrap()).unwrap()
    }

    #[test]
    fn supported_imports_report_nothing() {
        let (gaps, total) = check(
            r#"(module
  (import "wasi_snapshot_preview1" "fd_write" (func (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write" (func (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func (param i32)))
  (import "uatu" "draw" (func (param i64) (result i64)))
  (import "env" "host_now_ms" (func (result f64))))"#,
        );
        assert_eq!(gaps, vec![]);
        assert_eq!(total, 4);
    }

    #[test]
    fn lists_what_uatu_does_not_implement() {
        let (gaps, total) = check(
            r#"(module
  (import "wasi_snapshot_preview1" "sock_accept" (func (param i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_raise" (func (param i32) (result i32)))
  (import "wasi_snapshot_preview1" "odd" (func (param i32)))
  (import "uatu" "nope" (func))
  (import "env" "memory" (memory 1))
  (import "uatu" "assert" (func (param i32 i32 i32 i32 i32 i32))))"#,
        );
        let got: Vec<_> = gaps
            .iter()
            .map(|g| (g.module.as_str(), g.name.as_str(), g.gap))
            .collect();
        assert_eq!(
            got,
            vec![
                ("env", "memory", Gap::Missing),
                ("uatu", "nope", Gap::Traps),
                ("wasi_snapshot_preview1", "odd", Gap::Traps),
                ("wasi_snapshot_preview1", "proc_raise", Gap::Enosys),
                ("wasi_snapshot_preview1", "sock_accept", Gap::Enosys),
            ]
        );
        assert_eq!(total, 6);
    }

    #[test]
    fn defined_imports_match_the_shim() {
        let defined = defined_imports().unwrap();
        for want in [
            (wasi::MODULE, "fd_write"),
            (wasi::MODULE, "poll_oneoff"),
            (wasi::MODULE, "path_open"),
            ("uatu", "call"),
            ("uatu", "cov_hit"),
        ] {
            assert!(defined.contains(&want), "missing {want:?}");
        }
        assert!(!defined.contains(&(wasi::MODULE, "sock_accept")));
    }

    #[test]
    fn rejects_invalid_wasm() {
        assert!(unsupported_imports(b"not wasm").is_err());
    }
}
