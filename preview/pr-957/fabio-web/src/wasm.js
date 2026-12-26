// Thin WebAssembly loader for `vendor/fabio_wasm.wasm` (plain C-ABI exports
// over linear memory — zero wasm-bindgen glue required).

export const MODEL_ID_MAP = {
  drawer_handle: 0,
  gridfinity_bin: 1,
  cable_clip: 2,
  phone_stand: 3,
  wall_hook: 4,
  sd_card_holder: 5,
  herb_planter: 6,
  headphone_hook: 7,
  pen_cup: 8,
  iphone_case: 9,
  warhammer_terrain: 10,
};

let wasmExports = null;
let loadPromise = null;

/** Instantiates `vendor/fabio_wasm.wasm` in the browser and caches exports. */
export async function initFabioWasm(url = "./vendor/fabio_wasm.wasm") {
  if (wasmExports) {
    return wasmExports;
  }
  if (!loadPromise) {
    loadPromise = (async () => {
      const resp = await fetch(url);
      if (!resp.ok) {
        throw new Error(`failed to fetch ${url}: HTTP ${resp.status}`);
      }
      const bytes = await resp.arrayBuffer();
      const { instance } = await WebAssembly.instantiate(bytes, {});
      wasmExports = instance.exports;
      return wasmExports;
    })();
  }
  return loadPromise;
}

/** Instantiates `fabio_wasm.wasm` from raw bytes (used by Node tests). */
export async function initFabioWasmFromBytes(bytes) {
  const { instance } = await WebAssembly.instantiate(bytes, {});
  wasmExports = instance.exports;
  return wasmExports;
}

/**
 * Evaluates a model in `fabio-core` (`manifold-rust`) inside WebAssembly.
 * Optional `paramsOverride` object is serialized as UTF-8 JSON into linear
 * memory so live sidebar edits still run exact `manifold-rust` booleans.
 * Returns `{ verts: Float32Array, indices: Uint32Array, meta: Object }`.
 */
export function buildWasmModel(modelKey, seed, paramsOverride = null, exportsOverride = null) {
  const ex = exportsOverride || wasmExports;
  if (!ex) {
    return null;
  }
  const id = typeof modelKey === "number" ? modelKey : MODEL_ID_MAP[modelKey];
  if (id === undefined) {
    return null;
  }

  if (
    paramsOverride &&
    typeof ex.fabio_input_alloc === "function" &&
    typeof ex.fabio_build_model_with_params === "function"
  ) {
    const encoded = new TextEncoder().encode(JSON.stringify(paramsOverride));
    const ptr = ex.fabio_input_alloc(encoded.length);
    new Uint8Array(ex.memory.buffer, ptr, encoded.length).set(encoded);
    ex.fabio_build_model_with_params(id >>> 0, seed >>> 0, encoded.length);
  } else {
    ex.fabio_build_model(id >>> 0, seed >>> 0);
  }
  const mem = ex.memory.buffer;

  const vertsPtr = ex.fabio_verts_ptr();
  const vertsLen = ex.fabio_verts_len();
  const verts = new Float32Array(mem, vertsPtr, vertsLen).slice();

  const idxPtr = ex.fabio_indices_ptr();
  const idxLen = ex.fabio_indices_len();
  const indices = new Uint32Array(mem, idxPtr, idxLen).slice();

  const metaPtr = ex.fabio_meta_ptr();
  const metaLen = ex.fabio_meta_len();
  const metaBytes = new Uint8Array(mem, metaPtr, metaLen);
  const meta = JSON.parse(new TextDecoder("utf-8").decode(metaBytes));

  return { verts, indices, meta };
}
