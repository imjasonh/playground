//! Wasm bytecode edge-coverage instrumentation pass.
//!
//! Takes any compiled `wasm32-unknown-unknown` module and rewrites it to call
//! an imported host hook `("omniscience", "cov_hit")(site_id: i32)` at every
//! function entry and control-flow branch (`if`, `else`, `loop`).
//!
//! The host uses these `site_id` callbacks to update an AFL-style edge bitmap
//! (`edge = (prev_loc ^ site_id) & MASK`), giving the multiverse explorer
//! real code-coverage feedback from inside the guest VM without modifying
//! guest linear memory.

use wasm_encoder::reencode::{self, Reencode};
use wasm_encoder::{
    CodeSection, EntityType, Function, FunctionSection, ImportSection, Instruction, Module,
    TypeSection, ValType,
};
use wasmparser::{FuncType, Operator, Parser, Payload, Validator};

/// Result of instrumenting a Wasm module.
pub struct InstrumentedWasm {
    /// Rewritten `.wasm` bytes validated by `wasmparser::Validator`.
    pub bytes: Vec<u8>,
    /// Total number of instrumented coverage sites (function entries + branches).
    pub num_sites: u32,
}

/// Instrument `raw_wasm` with edge-coverage calls to `omniscience::cov_hit(i32)`.
pub fn instrument_wasm(raw_wasm: &[u8]) -> Result<InstrumentedWasm, String> {
    // First pass: count existing types and imported functions so we know the
    // exact index of our appended type and appended function import.
    let mut num_types: u32 = 0;
    let mut num_imported_funcs: u32 = 0;
    let mut existing_i32_void_type: Option<u32> = None;
    let mut num_imported_globals: u32 = 0;
    let mut mutable_globals: Vec<u32> = Vec::new();

    for payload in Parser::new(0).parse_all(raw_wasm) {
        let payload = payload.map_err(|e| format!("wasm parse error: {e}"))?;
        match payload {
            Payload::TypeSection(reader) => {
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
            _ => {}
        }
    }

    let cov_type_idx = existing_i32_void_type.unwrap_or(num_types);
    let add_cov_type = existing_i32_void_type.is_none();
    let cov_func_idx = num_imported_funcs;

    let mut reencoder = CovReencoder {
        cov_type_idx,
        add_cov_type,
        cov_func_idx,
        imported_funcs_seen: 0,
        next_site_id: 1,
        added_type: false,
        added_import: false,
        mutable_globals,
        exported_mutable_globals: false,
    };

    let mut out = Module::new();
    reencoder
        .parse_core_module(&mut out, Parser::new(0), raw_wasm)
        .map_err(|e| format!("wasm reencode error: {e}"))?;

    let bytes = out.finish();

    Validator::new()
        .validate_all(&bytes)
        .map_err(|e| format!("instrumented wasm failed validation: {e}"))?;

    Ok(InstrumentedWasm {
        bytes,
        num_sites: reencoder.next_site_id.saturating_sub(1),
    })
}

struct CovReencoder {
    cov_type_idx: u32,
    add_cov_type: bool,
    cov_func_idx: u32,
    imported_funcs_seen: u32,
    next_site_id: u32,
    added_type: bool,
    added_import: bool,
    mutable_globals: Vec<u32>,
    exported_mutable_globals: bool,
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
            imports.import(
                "omniscience",
                "cov_hit",
                EntityType::Function(self.cov_type_idx),
            );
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

        code.function(&encoded);
        Ok(())
    }
}
