import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";
import { buildWasmModel, initFabioWasmFromBytes, MODEL_ID_MAP } from "../src/wasm.js";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const wasmPath = path.join(root, "vendor", "fabio_wasm.wasm");

test("fabio_wasm.wasm evaluates all 11 models into watertight meshes", async () => {
  const bytes = fs.readFileSync(wasmPath);
  const exports = await initFabioWasmFromBytes(bytes);
  assert.equal(exports.fabio_version(), 2);

  for (const [name, id] of Object.entries(MODEL_ID_MAP)) {
    const out = buildWasmModel(id, 1, null, exports);
    assert.ok(out, `${name} returned null`);
    assert.ok(out.verts.length >= 36, `${name} verts too small`);
    assert.ok(out.indices.length >= 36, `${name} indices too small`);
    const validShells = name === "warhammer_terrain" ? out.meta.shells === 1 || out.meta.shells === 2 : out.meta.shells === 1;
    assert.ok(validShells, `${name} unexpected shells=${out.meta.shells}`);
    assert.ok(out.meta.volume_mm3 > 0, `${name} volume must be > 0`);
    assert.equal(out.meta.passed, true, `${name} checks failed: ${JSON.stringify(out.meta.checks)}`);
    assert.ok(out.meta.choice_label.length > 0, `${name} missing choice_label`);
  }
});

test("fabio_wasm.wasm evaluates live JSON parameter overrides directly in manifold-rust", async () => {
  const bytes = fs.readFileSync(wasmPath);
  const exports = await initFabioWasmFromBytes(bytes);

  const edited = buildWasmModel("drawer_handle", 1, { spacing: 160, standoff: 40 }, exports);
  assert.ok(edited);
  assert.equal(edited.meta.shells, 1);
  assert.ok(edited.meta.bounds[0] > 165, `expected width > 165mm, got ${edited.meta.bounds}`);
  assert.match(edited.meta.choice_label, /span=160mm/);

  const bigBin = buildWasmModel("gridfinity_bin", 1, { ux: 3, uy: 1, magnets: true }, exports);
  assert.ok(bigBin);
  assert.equal(bigBin.meta.shells, 1);
  assert.ok(bigBin.meta.bounds[0] > 120, `expected 3U bin width > 120mm, got ${bigBin.meta.bounds}`);

  const hexCase = buildWasmModel(
    "iphone_case",
    1,
    { phoneModel: 3, pattern: 1, pitch: 3.6, magsafe: true },
    exports
  );
  assert.ok(hexCase);
  assert.equal(hexCase.meta.shells, 1);
  assert.equal(hexCase.meta.passed, true);
  assert.match(hexCase.meta.choice_label, /16ProMax hex .*MagSafe/);
});
