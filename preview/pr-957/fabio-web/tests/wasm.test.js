import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";
import { buildWasmModel, initFabioWasmFromBytes, MODEL_ID_MAP } from "../src/wasm.js";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const wasmPath = path.join(root, "vendor", "fabio_wasm.wasm");

test("fabio_wasm.wasm evaluates all 9 models into watertight single-shell meshes", async () => {
  const bytes = fs.readFileSync(wasmPath);
  const exports = await initFabioWasmFromBytes(bytes);
  assert.equal(exports.fabio_version(), 1);

  for (const [name, id] of Object.entries(MODEL_ID_MAP)) {
    const out = buildWasmModel(id, 1, exports);
    assert.ok(out, `${name} returned null`);
    assert.ok(out.verts.length >= 36, `${name} verts too small`);
    assert.ok(out.indices.length >= 36, `${name} indices too small`);
    assert.equal(out.meta.shells, 1, `${name} must be 1 watertight shell`);
    assert.ok(out.meta.volume_mm3 > 0, `${name} volume must be > 0`);
    assert.equal(out.meta.passed, true, `${name} checks failed: ${JSON.stringify(out.meta.checks)}`);
    assert.ok(out.meta.choice_label.length > 0, `${name} missing choice_label`);
  }
});
