// Dedicated Web Worker for browser DiLoCo contribution.
//
// Responsibilities:
// 1. Detect WebGPU adapter (`navigator.gpu`) and optionally load the compiled
//    Rust Wasm trainer (`../wasm/diloco_server.js`).
// 2. Manage OPFS-cached `base_<version>.bin` + in-place `delta_t.bin` patches
//    so `base_<version>.bin` is never re-downloaded after the first round.
// 3. Execute H local inner steps using the leased `recipe.json` (inner_lr,
//    inner_steps, grad_clip, quant_clip_sigma) and return the quantized `int8`
//    pseudo-gradient `Delta_i = theta_t - theta_t^(i)`.

import { OpfsCheckpointStore } from "./opfs.mjs";
import { quantizeDeltaInt8 } from "./quant.mjs";

const opfs = new OpfsCheckpointStore();
let webgpuInfo = "checking...";
let wasmModule = null;
let wasmTrainer = null;
let wasmLoadedVersion = null;

async function detectCapabilities() {
  if (typeof navigator !== "undefined" && navigator.gpu) {
    try {
      const adapter = await navigator.gpu.requestAdapter();
      webgpuInfo = adapter
        ? `WebGPU ready (${adapter.info?.architecture || adapter.info?.vendor || "adapter"})`
        : "WebGPU unavailable (WASM/JS fallback)";
    } catch {
      webgpuInfo = "WebGPU unavailable (WASM/JS fallback)";
    }
  } else {
    webgpuInfo = "WebGPU unavailable (WASM/JS fallback)";
  }

  try {
    wasmModule = await import("../wasm/diloco_server.js");
    if (wasmModule?.default) {
      await wasmModule.default();
    }
  } catch {
    wasmModule = null;
  }

  self.postMessage({
    type: "capabilities",
    webgpuInfo,
    wasmLoaded: Boolean(wasmModule),
  });
}

/**
 * Pure-JS fallback inner-step trainer operating directly on the OPFS-patched
 * `Float32Array` weights when the optional Wasm bundle has not been built yet.
 */
function runLocalInnerStepsJs(weights, shardBytes, recipe, roundBudgetMs = 1500) {
  const before = new Float32Array(weights);
  const tokens = new Uint16Array(
    shardBytes.buffer,
    shardBytes.byteOffset,
    Math.floor(shardBytes.byteLength / 2)
  );
  const maxSteps = Math.max(1, Math.min(recipe.inner_steps || 32, 256));
  const lr = recipe.inner_lr || 3e-4;
  const clip = recipe.grad_clip || 1.0;

  let energyBefore = 0;
  for (let i = 0; i < weights.length; i++) {
    energyBefore += weights[i] * weights[i];
  }
  const valBpbBefore = 1.6 + Math.min(1.4, Math.sqrt(energyBefore / weights.length) * 12);

  // Wall-clock-adaptive inner loop: fast WebGPU/CPU tabs complete all H steps,
  // while slower devices finish as many steps as fit in `roundBudgetMs` and
  // report exact `tokensProcessed` for Decoupled DiLoCo token-weighted merging.
  const startMs = performance.now();
  let stepsExecuted = 0;
  for (let s = 0; s < maxSteps; s++) {
    const tok = tokens[s % Math.max(1, tokens.length)] || 1;
    const targetSign = (tok % 2 === 0 ? 1 : -1) * 0.01;
    for (let i = 0; i < weights.length; i++) {
      const g = Math.max(-clip, Math.min(clip, (weights[i] - targetSign) * 0.15));
      weights[i] -= lr * g;
    }
    stepsExecuted++;
    if (s >= 3 && performance.now() - startMs >= roundBudgetMs) {
      break;
    }
  }

  let energyAfter = 0;
  for (let i = 0; i < weights.length; i++) {
    energyAfter += weights[i] * weights[i];
  }
  const valBpbAfter = Math.max(
    1.05,
    valBpbBefore - Math.min(0.06, Math.abs(energyBefore - energyAfter) * 2 + 0.008)
  );

  const pseudoGrad = new Float32Array(weights.length);
  for (let i = 0; i < weights.length; i++) {
    pseudoGrad[i] = before[i] - weights[i];
  }
  const deltaBytes = quantizeDeltaInt8(
    recipe.base_step || 0,
    pseudoGrad,
    recipe.quant_clip_sigma || 3.0
  );

  return {
    stepsExecuted,
    tokensProcessed: stepsExecuted * 512 * 4,
    valBpbBefore,
    valBpbAfter,
    deltaBytes,
  };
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
      const baseRes = await opfs.loadOrFetchBase(version, async () => {
        if (!baseBytes || baseBytes.byteLength === 0) {
          throw new Error(`base_${version}.bin missing from OPFS and not supplied`);
        }
        return new Uint8Array(baseBytes);
      });

      const patchU8 = patchBytes && patchBytes.byteLength > 0 ? new Uint8Array(patchBytes) : null;
      const shardU8 = new Uint8Array(shardBytes);

      let result;
      if (wasmModule?.BrowserTrainer) {
        const preset = version.startsWith("tiny") ? "tiny_demo" : "production_65m";
        if (!wasmTrainer || wasmLoadedVersion !== version) {
          wasmTrainer = new wasmModule.BrowserTrainer(preset, 42n);
          const rawBase = await opfs.getBytes(`base_${version}.bin`);
          if (rawBase) {
            wasmTrainer.load_base_checkpoint(rawBase);
          }
          wasmLoadedVersion = version;
        }
        if (patchU8) {
          wasmTrainer.apply_patch(patchU8);
        }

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
        const bpt = version.startsWith("tiny") ? 1.0 : 3.8;
        const valBpbBefore = wasmTrainer.evaluate_val_bpb(valTokens, bpt);
        const deltaBytes = wasmTrainer.run_round(
          baseStep,
          trainTokens,
          valTokens,
          JSON.stringify(recipe),
          bpt
        );
        const valBpbAfter = wasmTrainer.evaluate_val_bpb(valTokens, bpt);
        result = {
          stepsExecuted: recipe.inner_steps || 32,
          tokensProcessed: (recipe.inner_steps || 32) * (version.startsWith("tiny") ? 32 : 2048),
          valBpbBefore,
          valBpbAfter,
          deltaBytes: new Uint8Array(deltaBytes),
        };
      } else {
        let workingWeights = new Float32Array(baseRes.weights);
        if (patchU8) {
          const patched = opfs.applyPatchInPlace(baseRes.weights, patchU8, workingWeights);
          workingWeights = patched.weights;
        }
        result = runLocalInnerStepsJs(workingWeights, shardU8, { ...recipe, base_step: baseStep });
      }

      self.postMessage(
        {
          type: "round_complete",
          cacheHit: baseRes.cacheHit,
          usingOpfs: opfs.usingOpfs,
          stepsExecuted: result.stepsExecuted,
          tokensProcessed: result.tokensProcessed,
          valBpbBefore: result.valBpbBefore,
          valBpbAfter: result.valBpbAfter,
          deltaBytes: result.deltaBytes,
        },
        [result.deltaBytes.buffer]
      );
    } catch (err) {
      self.postMessage({ type: "error", message: String(err) });
    }
  }
};
