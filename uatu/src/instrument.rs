//! Wasm bytecode edge-coverage instrumentation pass.
//!
//! Takes any compiled `wasm32-unknown-unknown` module and rewrites it to call
//! an imported host hook `("uatu", "cov_hit")(site_id: i32)` at every
//! function entry and control-flow branch (`if`, `else`, `loop`).
//!
//! The host uses these `site_id` callbacks to update an AFL-style edge bitmap
//! (`edge = (prev_loc ^ site_id) & MASK`), giving the multiverse explorer
//! real code-coverage feedback from inside the guest VM without modifying
//! guest linear memory.
//!
//! The output carries a [`COV_SECTION`] custom section that records the
//! coverage sites. A module that already has one passes through unchanged, so
//! a guest can be instrumented once with `uatu instrument` and then loaded
//! from any toolchain's build.

use serde::{Deserialize, Serialize};
use std::borrow::Cow;
use std::collections::HashMap;
use wasm_encoder::reencode::{self, Reencode};
use wasm_encoder::{
    CodeSection, CustomSection, EntityType, Function, FunctionSection, ImportSection, Instruction,
    Module, TypeSection, ValType,
};
use wasmparser::{
    BinaryReader, FuncType, Name, NameSectionReader, Operator, Parser, Payload, Validator,
};

/// Name of the custom section that marks a module as instrumented. It holds
/// the coverage sites as JSON.
pub const COV_SECTION: &str = "uatu.cov";

/// Coverage metadata for one defined Wasm function.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FuncCovInfo {
    /// Human-readable function name (demangled from the Wasm `name` section if present).
    pub name: String,
    /// First `site_id` belonging to this function (1-indexed, inclusive).
    pub start_site: u32,
    /// Number of instrumented coverage sites in this function (function entry + branches).
    pub num_sites: u32,
}

/// Result of instrumenting a Wasm module.
pub struct InstrumentedWasm {
    /// Rewritten `.wasm` bytes validated by `wasmparser::Validator`.
    pub bytes: Vec<u8>,
    /// Total number of instrumented coverage sites (function entries + branches).
    pub num_sites: u32,
    /// Per-function coverage site ranges (in Wasm defined-function order).
    pub funcs: Vec<FuncCovInfo>,
}

#[derive(Serialize, Deserialize)]
struct CovSection {
    num_sites: u32,
    funcs: Vec<FuncCovInfo>,
}

/// Instrument `raw_wasm` with edge-coverage calls to `uatu::cov_hit(i32)`.
///
/// A module that already has a [`COV_SECTION`] is validated and returned
/// as is, with the coverage sites that section records.
pub fn instrument_wasm(raw_wasm: &[u8]) -> Result<InstrumentedWasm, String> {
    if let Some(cov) = read_cov_section(raw_wasm)? {
        Validator::new()
            .validate_all(raw_wasm)
            .map_err(|e| format!("instrumented wasm failed validation: {e}"))?;
        return Ok(InstrumentedWasm {
            bytes: raw_wasm.to_vec(),
            num_sites: cov.num_sites,
            funcs: cov.funcs,
        });
    }
    instrument_fresh(raw_wasm)
}

/// Reports whether `raw_wasm` has a [`COV_SECTION`].
pub fn is_instrumented(raw_wasm: &[u8]) -> Result<bool, String> {
    Ok(read_cov_section(raw_wasm)?.is_some())
}

fn read_cov_section(raw_wasm: &[u8]) -> Result<Option<CovSection>, String> {
    for payload in Parser::new(0).parse_all(raw_wasm) {
        let payload = payload.map_err(|e| format!("wasm parse error: {e}"))?;
        if let Payload::CustomSection(c) = payload {
            if c.name() == COV_SECTION {
                let cov: CovSection = serde_json::from_slice(c.data())
                    .map_err(|e| format!("bad {COV_SECTION} section: {e}"))?;
                check_cov_section(&cov, raw_wasm.len())?;
                return Ok(Some(cov));
            }
        }
    }
    Ok(None)
}

/// Checks that `cov` numbers its sites from 1 with no gaps, as
/// [`instrument_fresh`] does, and has no more sites than the module has
/// bytes. The host sizes each VM's site table from `num_sites`, so a
/// corrupt count could ask for gigabytes.
fn check_cov_section(cov: &CovSection, module_len: usize) -> Result<(), String> {
    let mut next = 1u32;
    for f in &cov.funcs {
        if f.start_site != next {
            return Err(format!(
                "bad {COV_SECTION} section: {} starts at site {}, not {next}",
                f.name, f.start_site
            ));
        }
        next = next
            .checked_add(f.num_sites)
            .ok_or_else(|| format!("bad {COV_SECTION} section: too many sites"))?;
    }
    if cov.num_sites as usize > module_len {
        return Err(format!(
            "bad {COV_SECTION} section: {} sites in a {module_len}-byte module",
            cov.num_sites
        ));
    }
    if cov.num_sites != next - 1 {
        return Err(format!(
            "bad {COV_SECTION} section: {} sites, but its functions have {}",
            cov.num_sites,
            next - 1
        ));
    }
    Ok(())
}

fn instrument_fresh(raw_wasm: &[u8]) -> Result<InstrumentedWasm, String> {
    // First pass: count existing types and imported functions so we know the
    // exact index of our appended type and appended function import, and
    // extract function names from the optional `name` custom section.
    let mut num_types: u32 = 0;
    let mut num_imported_funcs: u32 = 0;
    let mut existing_i32_void_type: Option<u32> = None;
    let mut num_imported_globals: u32 = 0;
    let mut mutable_globals: Vec<u32> = Vec::new();
    let mut func_names: HashMap<u32, String> = HashMap::new();
    let mut has_import_section = false;
    let mut type_section_end: usize = 8; // right after 8-byte Wasm header

    for payload in Parser::new(0).parse_all(raw_wasm) {
        let payload = payload.map_err(|e| format!("wasm parse error: {e}"))?;
        match payload {
            Payload::TypeSection(reader) => {
                type_section_end = reader.range().end;
                for rec_group in reader {
                    let rec_group = rec_group.map_err(|e| format!("type section error: {e}"))?;
                    for sub_ty in rec_group.into_types() {
                        if let wasmparser::CompositeInnerType::Func(FuncType { .. }) =
                            &sub_ty.composite_type.inner
                        {
                            if let wasmparser::CompositeInnerType::Func(ft) =
                                &sub_ty.composite_type.inner
                            {
                                if ft.params() == [wasmparser::ValType::I32]
                                    && ft.results().is_empty()
                                    && existing_i32_void_type.is_none()
                                {
                                    existing_i32_void_type = Some(num_types);
                                }
                            }
                        }
                        num_types += 1;
                    }
                }
            }
            Payload::ImportSection(reader) => {
                has_import_section = true;
                for imp in reader {
                    let imp = imp.map_err(|e| format!("import section error: {e}"))?;
                    match imp.ty {
                        wasmparser::TypeRef::Func(_) => num_imported_funcs += 1,
                        wasmparser::TypeRef::Global(gt) => {
                            if gt.mutable {
                                mutable_globals.push(num_imported_globals);
                            }
                            num_imported_globals += 1;
                        }
                        _ => {}
                    }
                }
            }
            Payload::GlobalSection(reader) => {
                for (i, g) in reader.into_iter().enumerate() {
                    let g = g.map_err(|e| format!("global section error: {e}"))?;
                    if g.ty.mutable {
                        mutable_globals.push(num_imported_globals + i as u32);
                    }
                }
            }
            Payload::CustomSection(c) if c.name() == "name" => {
                let reader = NameSectionReader::new(BinaryReader::new(c.data(), c.data_offset()));
                for sub in reader.into_iter().flatten() {
                    if let Name::Function(map) = sub {
                        for naming in map.into_iter().flatten() {
                            func_names.insert(naming.index, demangle_rust_symbol(naming.name));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // If the input module has no ImportSection, splice an empty one right after
    // TypeSection so `CovReencoder::parse_import_section` injects `cov_hit`.
    let normalized_wasm;
    let input_wasm: &[u8] = if has_import_section {
        raw_wasm
    } else {
        let mut patched = Vec::with_capacity(raw_wasm.len() + 3);
        patched.extend_from_slice(&raw_wasm[..type_section_end]);
        patched.extend_from_slice(&[0x02, 0x01, 0x00]); // empty ImportSection
        patched.extend_from_slice(&raw_wasm[type_section_end..]);
        normalized_wasm = patched;
        &normalized_wasm
    };

    let cov_type_idx = existing_i32_void_type.unwrap_or(num_types);
    let add_cov_type = existing_i32_void_type.is_none();
    let cov_func_idx = num_imported_funcs;

    let mut reencoder = CovReencoder {
        cov_type_idx,
        add_cov_type,
        cov_func_idx,
        num_imported_funcs,
        defined_func_idx: 0,
        imported_funcs_seen: 0,
        next_site_id: 1,
        added_type: false,
        added_import: false,
        mutable_globals,
        exported_mutable_globals: false,
        func_names,
        funcs: Vec::new(),
    };

    let mut out = Module::new();
    reencoder
        .parse_core_module(&mut out, Parser::new(0), input_wasm)
        .map_err(|e| format!("wasm reencode error: {e}"))?;

    let num_sites = reencoder.next_site_id.saturating_sub(1);
    let cov = CovSection {
        num_sites,
        funcs: reencoder.funcs,
    };
    let cov_json = serde_json::to_vec(&cov).map_err(|e| format!("encode {COV_SECTION}: {e}"))?;
    out.section(&CustomSection {
        name: Cow::Borrowed(COV_SECTION),
        data: Cow::Owned(cov_json),
    });
    let bytes = out.finish();

    Validator::new()
        .validate_all(&bytes)
        .map_err(|e| format!("instrumented wasm failed validation: {e}"))?;

    Ok(InstrumentedWasm {
        bytes,
        num_sites,
        funcs: cov.funcs,
    })
}

/// Demangle Rust v0 (`_R...`) and legacy (`_ZN...E`) symbols from Wasm `name`
/// sections, stripping the trailing hash disambiguator via `{:#}`.
fn demangle_rust_symbol(raw: &str) -> String {
    format!("{:#}", rustc_demangle::demangle(raw))
}

struct CovReencoder {
    cov_type_idx: u32,
    add_cov_type: bool,
    cov_func_idx: u32,
    num_imported_funcs: u32,
    defined_func_idx: u32,
    imported_funcs_seen: u32,
    next_site_id: u32,
    added_type: bool,
    added_import: bool,
    mutable_globals: Vec<u32>,
    exported_mutable_globals: bool,
    func_names: HashMap<u32, String>,
    funcs: Vec<FuncCovInfo>,
}

impl CovReencoder {
    fn alloc_site(&mut self) -> i32 {
        let id = self.next_site_id;
        self.next_site_id = self.next_site_id.wrapping_add(1);
        id as i32
    }
}

impl Reencode for CovReencoder {
    type Error = std::convert::Infallible;

    fn function_index(&mut self, func: u32) -> u32 {
        if func >= self.cov_func_idx {
            func + 1
        } else {
            func
        }
    }

    fn parse_type_section(
        &mut self,
        types: &mut TypeSection,
        section: wasmparser::TypeSectionReader<'_>,
    ) -> Result<(), reencode::Error<Self::Error>> {
        reencode::utils::parse_type_section(self, types, section)?;
        if self.add_cov_type && !self.added_type {
            types.ty().function([ValType::I32], []);
            self.added_type = true;
        }
        Ok(())
    }

    fn parse_import_section(
        &mut self,
        imports: &mut ImportSection,
        section: wasmparser::ImportSectionReader<'_>,
    ) -> Result<(), reencode::Error<Self::Error>> {
        for imp in section {
            let imp = imp?;
            if matches!(imp.ty, wasmparser::TypeRef::Func(_)) {
                self.imported_funcs_seen += 1;
            }
            self.parse_import(imports, imp)?;
        }
        if !self.added_import {
            imports.import("uatu", "cov_hit", EntityType::Function(self.cov_type_idx));
            self.added_import = true;
        }
        Ok(())
    }

    fn parse_export_section(
        &mut self,
        exports: &mut wasm_encoder::ExportSection,
        section: wasmparser::ExportSectionReader<'_>,
    ) -> Result<(), reencode::Error<Self::Error>> {
        reencode::utils::parse_export_section(self, exports, section)?;
        if !self.exported_mutable_globals {
            for &idx in &self.mutable_globals {
                exports.export(
                    &format!("__omni_g_{idx}"),
                    wasm_encoder::ExportKind::Global,
                    idx,
                );
            }
            self.exported_mutable_globals = true;
        }
        Ok(())
    }

    fn parse_function_section(
        &mut self,
        functions: &mut FunctionSection,
        section: wasmparser::FunctionSectionReader<'_>,
    ) -> Result<(), reencode::Error<Self::Error>> {
        reencode::utils::parse_function_section(self, functions, section)
    }

    fn parse_function_body(
        &mut self,
        code: &mut CodeSection,
        func: wasmparser::FunctionBody<'_>,
    ) -> Result<(), reencode::Error<Self::Error>> {
        let orig_func_idx = self.num_imported_funcs + self.defined_func_idx;
        self.defined_func_idx += 1;
        let start_site = self.next_site_id;

        let mut locals = Vec::new();
        for local in func.get_locals_reader()? {
            let (count, val_type) = local?;
            locals.push((count, self.val_type(val_type)?));
        }

        let mut encoded = Function::new(locals);

        // Emit a coverage hit at function entry.
        let entry_site = self.alloc_site();
        encoded.instruction(&Instruction::I32Const(entry_site));
        encoded.instruction(&Instruction::Call(self.cov_func_idx));

        let ops = func.get_operators_reader()?;
        for op in ops {
            let op = op?;
            let inject_after = matches!(
                op,
                Operator::If { .. } | Operator::Else | Operator::Loop { .. }
            );
            let instr = self.instruction(op)?;
            encoded.instruction(&instr);
            if inject_after {
                let site = self.alloc_site();
                encoded.instruction(&Instruction::I32Const(site));
                encoded.instruction(&Instruction::Call(self.cov_func_idx));
            }
        }

        let num_sites = self.next_site_id.saturating_sub(start_site);
        let name = self
            .func_names
            .get(&orig_func_idx)
            .cloned()
            .unwrap_or_else(|| format!("func[{orig_func_idx}]"));
        self.funcs.push(FuncCovInfo {
            name,
            start_site,
            num_sites,
        });

        code.function(&encoded);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use wasm_encoder::{BlockType, FunctionSection, NameMap, NameSection, TypeSection};

    fn cov(num_sites: u32, funcs: &[(u32, u32)]) -> CovSection {
        CovSection {
            num_sites,
            funcs: funcs
                .iter()
                .map(|&(start_site, num_sites)| FuncCovInfo {
                    name: "f".into(),
                    start_site,
                    num_sites,
                })
                .collect(),
        }
    }

    #[test]
    fn a_cov_section_must_match_its_functions() {
        assert!(check_cov_section(&cov(5, &[(1, 3), (4, 2)]), 100).is_ok());
        assert!(check_cov_section(&cov(6, &[(1, 3), (4, 2)]), 100).is_err());
        assert!(check_cov_section(&cov(5, &[(1, 3), (5, 2)]), 100).is_err());
        assert!(check_cov_section(&cov(u32::MAX, &[(1, u32::MAX)]), 100).is_err());
        assert!(check_cov_section(&cov(5, &[(1, 3), (4, 2)]), 4).is_err());
    }

    #[test]
    fn parses_name_section_demangles_rust_symbols_and_counts_sites() {
        // Build a minimal valid Wasm module with 2 functions and a `name`
        // custom section containing one v0-mangled and one legacy-mangled name.
        let mut m = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([], []);
        m.section(&types);

        let mut funcs = FunctionSection::new();
        funcs.function(0);
        funcs.function(0);
        m.section(&funcs);

        let mut code = CodeSection::new();
        // func 0: entry + if + else => 3 sites
        let mut f0 = Function::new([]);
        f0.instruction(&Instruction::I32Const(1));
        f0.instruction(&Instruction::If(BlockType::Empty));
        f0.instruction(&Instruction::Nop);
        f0.instruction(&Instruction::Else);
        f0.instruction(&Instruction::Nop);
        f0.instruction(&Instruction::End);
        f0.instruction(&Instruction::End);
        code.function(&f0);

        // func 1: entry + loop => 2 sites
        let mut f1 = Function::new([]);
        f1.instruction(&Instruction::Loop(BlockType::Empty));
        f1.instruction(&Instruction::End);
        f1.instruction(&Instruction::End);
        code.function(&f1);
        m.section(&code);

        let mut func_names = NameMap::new();
        func_names.append(0, "_RNvNtCs1234_5myapp4http5route");
        func_names.append(1, "_ZN5myapp4pack7resolve17h0123456789abcdefE");
        let mut names = NameSection::new();
        names.functions(&func_names);
        m.section(&names);

        // Also include an unrelated custom section to ensure it's ignored cleanly.
        m.section(&CustomSection {
            name: std::borrow::Cow::Borrowed("producers"),
            data: std::borrow::Cow::Borrowed(&[]),
        });

        let raw = m.finish();
        let inst = instrument_wasm(&raw).expect("instrument_wasm");
        assert_eq!(inst.num_sites, 5);
        assert_eq!(inst.funcs.len(), 2);
        assert_eq!(inst.funcs[0].name, "myapp::http::route");
        assert_eq!(inst.funcs[0].start_site, 1);
        assert_eq!(inst.funcs[0].num_sites, 3);
        assert_eq!(inst.funcs[1].name, "myapp::pack::resolve");
        assert_eq!(inst.funcs[1].start_site, 4);
        assert_eq!(inst.funcs[1].num_sites, 2);

        assert!(!is_instrumented(&raw).unwrap());
        assert!(is_instrumented(&inst.bytes).unwrap());
        let again = instrument_wasm(&inst.bytes).expect("instrument twice");
        assert_eq!(
            again.bytes, inst.bytes,
            "an instrumented module passes through"
        );
        assert_eq!(again.num_sites, 5);
        assert_eq!(again.funcs[1].name, "myapp::pack::resolve");
    }
}
