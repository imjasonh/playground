// Dedicated Web Worker for real browser DiLoCo training & checkpoint inference.
//
// Uses the vendored Rust Wasm bundle (`../vendor/diloco_wasm/diloco_server.js`)
// and OPFS-cached `base_<version>.bin` + `delta_t.bin` patches. Fails loudly
// if the Wasm module cannot be loaded.

import { OpfsCheckpointStore } from "./opfs.mjs";

const opfs = new OpfsCheckpointStore();
let webgpuInfo = "checking...";
let wasmModule = null;
let wasmInitPromise = null;
let wasmTrainer = null;
let wasmLoadedVersion = null;

async function ensureWasm() {
  if (wasmModule) {
    return wasmModule;
  }
  if (!wasmInitPromise) {
    wasmInitPromise = (async () => {
      const mod = await import("../vendor/diloco_wasm/diloco_server.js");
      await mod.default();
      wasmModule = mod;
      return mod;
    })();
  }
  return wasmInitPromise;
}

async function detectCapabilities() {
  if (typeof navigator !== "undefined" && navigator.gpu) {
    try {
      const adapter = await navigator.gpu.requestAdapter();
      webgpuInfo = adapter
        ? `WebGPU ready (${adapter.info?.architecture || adapter.info?.vendor || "adapter"})`
        : "WebGPU unavailable (Rust Wasm CPU)";
    } catch {
      webgpuInfo = "WebGPU unavailable (Rust Wasm CPU)";
    }
  } else {
    webgpuInfo = "WebGPU unavailable (Rust Wasm CPU)";
  }

  try {
    await ensureWasm();
    self.postMessage({
      type: "capabilities",
      webgpuInfo,
      wasmLoaded: true,
    });
  } catch (err) {
    self.postMessage({
      type: "capabilities",
      webgpuInfo,
      wasmLoaded: false,
      wasmError: String(err),
    });
  }
}

async function ensureTrainerWithBase(version, baseBytes) {
  const mod = await ensureWasm();
  const baseRes = await opfs.loadOrFetchBase(version, async () => {
    if (!baseBytes || baseBytes.byteLength === 0) {
      throw new Error(`base_${version}.bin missing from OPFS and not supplied`);
    }
    return new Uint8Array(baseBytes);
  });

  const preset = version.startsWith("tiny") ? "tiny_demo" : "production_65m";
  if (!wasmTrainer || wasmLoadedVersion !== version) {
    wasmTrainer = new mod.BrowserTrainer(preset, 42n);
    const rawBase = await opfs.getBytes(`base_${version}.bin`);
    if (rawBase) {
      wasmTrainer.load_base_checkpoint(rawBase);
    }
    wasmLoadedVersion = version;
  }
  return { trainer: wasmTrainer, cacheHit: baseRes.cacheHit };
}

self.onmessage = async (event) => {
  const msg = event.data;
  if (msg.type === "init") {
    await detectCapabilities();
    return;
  }

  if (msg.type === "has_base") {
    const cached = await opfs.getBytes(`base_${msg.version}.bin`);
    self.postMessage({ type: "has_base_result", version: msg.version, cached: Boolean(cached) });
    return;
  }

  if (msg.type === "run_round") {
    try {
      const { version, baseBytes, patchBytes, shardBytes, valBytes, recipe, baseStep } = msg;
      const { trainer, cacheHit } = await ensureTrainerWithBase(version, baseBytes);

      const patchU8 = patchBytes && patchBytes.byteLength > 0 ? new Uint8Array(patchBytes) : null;
      if (patchU8) {
        trainer.apply_patch(patchU8);
      } else {
        trainer.restore_base_weights_warm();
      }

      const shardU8 = new Uint8Array(shardBytes);
      const trainTokens = new Uint16Array(
        shardU8.buffer,
        shardU8.byteOffset,
        Math.floor(shardU8.byteLength / 2)
      );
      const valU8 = valBytes && valBytes.byteLength > 0 ? new Uint8Array(valBytes) : shardU8;
      const valTokens = new Uint16Array(
        valU8.buffer,
        valU8.byteOffset,
        Math.floor(valU8.byteLength / 2)
      );

      // Honor leased recipe hyperparameters directly (cap only extreme values on tiny models).
      const effectiveSteps = version.startsWith("tiny")
        ? Math.min(recipe.inner_steps || 16, 48)
        : recipe.inner_steps || 64;
      const runRecipe = { ...recipe, inner_steps: effectiveSteps };
      const bpt = version.startsWith("tiny") ? 1.0 : 3.8;
      const seqLen = version.startsWith("tiny") ? 48 : 512;

      const valBpbBefore = trainer.evaluate_val_bpb(valTokens, bpt);
      const deltaBytes = new Uint8Array(
        trainer.run_round(baseStep, trainTokens, valTokens, JSON.stringify(runRecipe), bpt)
      );
      const valBpbAfter = trainer.evaluate_val_bpb(valTokens, bpt);

      self.postMessage(
        {
          type: "round_complete",
          cacheHit,
          usingOpfs: opfs.usingOpfs,
          stepsExecuted: effectiveSteps,
          tokensProcessed: effectiveSteps * seqLen,
          innerStepCount: trainer.inner_step_count(),
          streamingFragments: trainer.streaming_fragments(),
          valBpbBefore,
          valBpbAfter,
          deltaBytes,
        },
        [deltaBytes.buffer]
      );
    } catch (err) {
      self.postMessage({ type: "error", message: String(err) });
    }
    return;
  }

  if (msg.type === "generate") {
    try {
      const { requestId, version, baseBytes, patchBytes, prompt, maxNewTokens, temperature, seed } =
        msg;
      const { trainer } = await ensureTrainerWithBase(version, baseBytes);
      if (patchBytes && patchBytes.byteLength > 0) {
        trainer.apply_patch(new Uint8Array(patchBytes));
      } else {
        trainer.restore_base_weights_warm();
      }
      const text = trainer.generate_text(
        prompt,
        maxNewTokens || 80,
        temperature ?? 0.7,
        BigInt(seed || 42)
      );
      self.postMessage({ type: "generate_complete", requestId, text });
    } catch (err) {
      self.postMessage({ type: "generate_error", requestId: msg.requestId, message: String(err) });
    }
  }
};
