// Fails when a wasm module imports anything other than wasm-bindgen's glue.
// An import from `env` is a C or Rust symbol that didn't link, which
// workerd reports only when the Worker starts.
//
// Usage: node scripts/check-wasm-imports.mjs path/to/module.wasm

import {readFileSync} from 'node:fs';

const path = process.argv[2];
if (!path) {
  console.error('usage: check-wasm-imports.mjs <module.wasm>');
  process.exit(2);
}
const module = new WebAssembly.Module(readFileSync(path));
const unresolved = WebAssembly.Module.imports(module).filter(
  (i) => !i.module.startsWith('__wbindgen'),
);
if (unresolved.length > 0) {
  for (const i of unresolved) {
    console.error(`unresolved import ${i.module}.${i.name} (${i.kind})`);
  }
  process.exit(1);
}
console.log(`${path}: every import is wasm-bindgen glue`);
