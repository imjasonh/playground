//! `uatu check`: lists the imports of a guest that uatu doesn't implement,
//! so unsupported calls show up before a run instead of one at a time
//! during it.

use crate::vm::defined_imports;
use crate::wasi;
use std::collections::BTreeSet;
use std::fmt;
use wasmparser::{CompositeInnerType, FuncType, Parser, Payload, TypeRef, ValType};
use wasmtime::Engine;

/// What a guest VM does with an import it doesn't implement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Gap {
    /// A `wasi_snapshot_preview1` function that returns an errno. It returns
    /// `ENOSYS`.
    Enosys,
    /// A function that traps when the guest calls it.
    Traps,
    /// A function that uatu implements with another signature. The guest
    /// doesn't load.
    Signature,
    /// A memory, table, global, or tag. The guest doesn't load.
    Missing,
}

impl fmt::Display for Gap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Gap::Enosys => "returns ENOSYS",
            Gap::Traps => "traps when called",
            Gap::Signature => "has another signature in uatu; the guest won't load",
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

/// Reports whether a host function of type `host` satisfies an import of
/// type `guest`. Host functions use only numeric types.
fn same_signature(guest: &FuncType, host: &wasmtime::FuncType) -> bool {
    fn numeric(t: wasmtime::ValType) -> Option<ValType> {
        match t {
            wasmtime::ValType::I32 => Some(ValType::I32),
            wasmtime::ValType::I64 => Some(ValType::I64),
            wasmtime::ValType::F32 => Some(ValType::F32),
            wasmtime::ValType::F64 => Some(ValType::F64),
            wasmtime::ValType::V128 => Some(ValType::V128),
            wasmtime::ValType::Ref(_) => None,
        }
    }
    let same = |g: &[ValType], h: &mut dyn ExactSizeIterator<Item = wasmtime::ValType>| {
        g.len() == h.len() && g.iter().zip(h).all(|(g, h)| numeric(h) == Some(*g))
    };
    same(guest.params(), &mut host.params()) && same(guest.results(), &mut host.results())
}

/// Returns the imports of `wasm` that a guest VM doesn't implement, sorted
/// by module and name, and the number of distinct imports.
pub fn unsupported_imports(wasm: &[u8]) -> Result<(Vec<UnsupportedImport>, usize), String> {
    let defined = defined_imports(&Engine::default())?;
    let mut func_types: Vec<Option<FuncType>> = Vec::new();
    // (module, name, the function's type or None for another kind)
    let mut imports = Vec::new();
    for payload in Parser::new(0).parse_all(wasm) {
        match payload.map_err(|e| format!("invalid wasm: {e}"))? {
            Payload::TypeSection(reader) => {
                for group in reader {
                    let group = group.map_err(|e| format!("invalid type section: {e}"))?;
                    for ty in group.into_types() {
                        func_types.push(match ty.composite_type.inner {
                            CompositeInnerType::Func(f) => Some(f),
                            _ => None,
                        });
                    }
                }
            }
            Payload::ImportSection(reader) => {
                for import in reader {
                    let import = import.map_err(|e| format!("invalid import section: {e}"))?;
                    let ty = match import.ty {
                        TypeRef::Func(idx) => Some(
                            func_types
                                .get(idx as usize)
                                .cloned()
                                .flatten()
                                .ok_or_else(|| format!("import of missing type {idx}"))?,
                        ),
                        _ => None,
                    };
                    imports.push((import.module.to_string(), import.name.to_string(), ty));
                }
            }
            _ => {}
        }
    }
    imports.sort_by(|a, b| (&a.0, &a.1).cmp(&(&b.0, &b.1)));
    let total = imports
        .iter()
        .map(|(m, n, _)| (m, n))
        .collect::<BTreeSet<_>>()
        .len();
    let mut gaps = Vec::new();
    let mut seen = BTreeSet::new();
    for (module, name, ty) in imports {
        let gap = match (&ty, defined.get(&(module.as_str(), name.as_str()))) {
            (Some(g), Some(h)) if same_signature(g, h) => continue,
            (Some(_), Some(_)) => Gap::Signature,
            (None, _) => Gap::Missing,
            (Some(g), None) if module == wasi::MODULE && g.results() == [ValType::I32] => {
                Gap::Enosys
            }
            (Some(_), None) => Gap::Traps,
        };
        if seen.insert((module.clone(), name.clone())) {
            gaps.push(UnsupportedImport { module, name, gap });
        }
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
    fn reports_a_defined_import_with_another_signature() {
        let wat = r#"(module
  (import "uatu" "draw" (func (param i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write" (func (param i32) (result i32))))"#;
        let (gaps, total) = check(wat);
        let got: Vec<_> = gaps
            .iter()
            .map(|g| (g.module.as_str(), g.name.as_str(), g.gap))
            .collect();
        assert_eq!(
            got,
            vec![
                ("uatu", "draw", Gap::Signature),
                ("wasi_snapshot_preview1", "fd_write", Gap::Signature),
            ]
        );
        assert_eq!(total, 2);
    }

    #[test]
    fn defined_imports_match_the_shim() {
        let defined = defined_imports(&Engine::default()).unwrap();
        for want in [
            (wasi::MODULE, "fd_write"),
            (wasi::MODULE, "poll_oneoff"),
            (wasi::MODULE, "path_open"),
            ("uatu", "call"),
            ("uatu", "cov_hit"),
        ] {
            assert!(defined.contains_key(&want), "missing {want:?}");
        }
        assert!(!defined.contains_key(&(wasi::MODULE, "sock_accept")));
    }

    #[test]
    fn rejects_invalid_wasm() {
        assert!(unsupported_imports(b"not wasm").is_err());
    }
}
