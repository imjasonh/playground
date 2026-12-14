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
import { LocalSimulatorClient } from "../src/client.mjs";

test("fp16 base and int8 delta wire formats round-trip cleanly", () => {
  const weights = new Float32Array(130);
  for (let i = 0; i < weights.length; i++) weights[i] = (i - 65) * 0.004;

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

test("LocalSimulatorClient completes lease, delta upload, commit, and canary ratchet", async () => {
  const sim = new LocalSimulatorClient();
  const m0 = await sim.getMetrics();
  assert.equal(m0.param_count, 65_069_760);

  const lease = await sim.requestLease("test-worker");
  assert.ok(lease.lease_id.startsWith("sim-lease-"));

  const delta = sim.buildLocalDelta(lease.base_step, sim.baseWeights, sim.baseWeights, 3.0);
  const up = await sim.uploadDelta(lease.delta_upload_url, delta);
  assert.equal(up.uploaded, true);

  const commit = await sim.commitDelta({
    lease_id: lease.lease_id,
    track: lease.track,
    tokens_processed: 131_072,
    val_bpb_before: 1.94,
    val_bpb_after: 1.91,
  });
  assert.equal(commit.accepted, true);
  assert.equal(commit.contributor.worker_id, "test-worker");
  assert.equal(commit.contributor.rounds_committed, 1);
  assert.ok(commit.contributor.share_pct > 0);

  const resolved = await sim.resolveCanary();
  assert.equal(resolved.outcome, "promoted");
  const m1 = await sim.getMetrics("test-worker");
  assert.equal(m1.main_step, m0.main_step + 1);
  assert.equal(m1.me.worker_id, "test-worker");
  assert.ok(m1.leaderboard.length >= 4);
});
