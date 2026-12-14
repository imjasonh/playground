import test from "node:test";
import assert from "node:assert/strict";

import {
  encodeFp16Blob,
  decodeFp16Blob,
  quantizeDeltaInt8,
  dequantizeDeltaInt8,
  MAGIC_BASE,
  MAGIC_PATCH,
} from "../src/quant.mjs";
import { OpfsCheckpointStore } from "../src/opfs.mjs";
import { LiveCoordinatorClient } from "../src/client.mjs";

test("fp16 base and int8 delta wire formats round-trip cleanly", () => {
  const weights = new Float32Array(130);
  for (let i = 0; i < weights.length; i++) {
    weights[i] = (i - 65) * 0.004;
  }

  const baseBlob = encodeFp16Blob(MAGIC_BASE, 0, weights);
  const { header, weights: decoded } = decodeFp16Blob(baseBlob, MAGIC_BASE);
  assert.equal(header.step, 0);
  assert.equal(decoded.length, weights.length);
  for (let i = 0; i < weights.length; i++) {
    assert.ok(Math.abs(decoded[i] - weights[i]) < 0.005);
  }

  const deltaBlob = quantizeDeltaInt8(4, weights, 4.0);
  const { header: dHdr, delta } = dequantizeDeltaInt8(deltaBlob);
  assert.equal(dHdr.step, 4);
  assert.equal(delta.length, weights.length);
  for (let i = 0; i < weights.length; i++) {
    assert.ok(Math.abs(delta[i] - weights[i]) < 0.01);
  }
});

test("OPFS checkpoint store caches base_v1.bin and applies delta_t.bin in-place", async () => {
  const store = new OpfsCheckpointStore();
  const base = new Float32Array([0.1, -0.2, 0.3, -0.4]);
  const patch = new Float32Array([0.05, 0.05, -0.05, 0.1]);

  let fetches = 0;
  const first = await store.loadOrFetchBase("v1", async () => {
    fetches++;
    return encodeFp16Blob(MAGIC_BASE, 0, base);
  });
  assert.equal(first.cacheHit, false);
  assert.equal(fetches, 1);

  const second = await store.loadOrFetchBase("v1", async () => {
    fetches++;
    return encodeFp16Blob(MAGIC_BASE, 0, base);
  });
  assert.equal(second.cacheHit, true);
  assert.equal(fetches, 1);

  const patchBlob = encodeFp16Blob(MAGIC_PATCH, 3, patch);
  const patched = store.applyPatchInPlace(second.weights, patchBlob);
  assert.equal(patched.step, 3);
  assert.ok(Math.abs(patched.weights[0] - 0.15) < 0.005);
  assert.ok(Math.abs(patched.weights[3] - -0.3) < 0.005);
});

test("LiveCoordinatorClient sends worker_id and fails loudly on HTTP 500", async () => {
  const origFetch = globalThis.fetch;
  const calls = [];
  globalThis.fetch = async (url, init) => {
    calls.push({ url, method: init?.method || "GET" });
    if (String(url).includes("/v1/metrics")) {
      return new Response(JSON.stringify({ main_step: 2, me: { worker_id: "node-abc123", rank: 1, share_pct: 100 } }), {
        status: 200,
        headers: { "Content-Type": "application/json" },
      });
    }
    return new Response("boom", { status: 500 });
  };

  try {
    const client = new LiveCoordinatorClient("https://diloco.imjasonh.workers.dev");
    const m = await client.getMetrics("node-abc123");
    assert.equal(m.main_step, 2);
    assert.equal(calls[0].url, "https://diloco.imjasonh.workers.dev/v1/metrics?worker_id=node-abc123");

    await assert.rejects(
      () => client.requestLease("node-abc123"),
      /POST \/v1\/lease failed \(500\): boom/
    );
  } finally {
    globalThis.fetch = origFetch;
  }
});
