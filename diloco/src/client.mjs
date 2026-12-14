// Coordinator API client + built-in local DiLoCo simulator so the dashboard
// works both live against the Cloudflare Worker (`diloco-server`) and locally
// on GitHub Pages without requiring a backend to explore the UI.

import { encodeFp16Blob, MAGIC_BASE, MAGIC_PATCH, quantizeDeltaInt8 } from "./quant.mjs";

export const DEFAULT_RECIPE = {
  recipe_id: "recipe-v1-baseline",
  inner_optimizer: "adam_w",
  inner_lr: 3e-4,
  weight_decay: 0.01,
  inner_steps: 64,
  grad_clip: 1.0,
  quant_clip_sigma: 3.0,
  outer_lr: 0.7,
  outer_momentum: 0.9,
  shard_difficulty_mix: 0.5,
};

export class LiveCoordinatorClient {
  constructor(baseUrl) {
    this.baseUrl = baseUrl.replace(/\/$/, "");
  }

  async getMetrics() {
    const res = await fetch(`${this.baseUrl}/v1/metrics`);
    if (!res.ok) {
      throw new Error(`GET /v1/metrics failed: ${res.status}`);
    }
    return res.json();
  }

  async requestLease(workerId) {
    const res = await fetch(`${this.baseUrl}/v1/lease`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ worker_id: workerId }),
    });
    if (!res.ok) {
      throw new Error(`POST /v1/lease failed: ${res.status}`);
    }
    return res.json();
  }

  async uploadDelta(uploadPath, deltaBytes) {
    const url = uploadPath.startsWith("http")
      ? uploadPath
      : `${this.baseUrl}${uploadPath}`;
    const res = await fetch(url, {
      method: "PUT",
      headers: { "Content-Type": "application/octet-stream" },
      body: deltaBytes,
    });
    if (!res.ok) {
      throw new Error(`PUT delta failed: ${res.status}`);
    }
    return res.json();
  }

  async commitDelta(payload) {
    const res = await fetch(`${this.baseUrl}/v1/commit`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(payload),
    });
    if (!res.ok) {
      throw new Error(`POST /v1/commit failed: ${res.status}`);
    }
    return res.json();
  }

  async fetchArtifact(path) {
    const url = path.startsWith("http") ? path : `${this.baseUrl}${path}`;
    const res = await fetch(url);
    if (!res.ok) {
      throw new Error(`GET ${path} failed: ${res.status}`);
    }
    return new Uint8Array(await res.arrayBuffer());
  }

  async startCanary(recipe, mutationSummary) {
    const res = await fetch(`${this.baseUrl}/v1/canary/start`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ recipe, mutation_summary: mutationSummary }),
    });
    if (!res.ok) {
      throw new Error(`POST /v1/canary/start failed: ${res.status}`);
    }
    return res.json();
  }

  async resolveCanary(force = true) {
    const res = await fetch(`${this.baseUrl}/v1/canary/resolve`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ force }),
    });
    if (!res.ok) {
      throw new Error(`POST /v1/canary/resolve failed: ${res.status}`);
    }
    return res.json();
  }

  async triggerCron(forceResolve = false) {
    const res = await fetch(`${this.baseUrl}/v1/cron`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ force_resolve: forceResolve }),
    });
    if (!res.ok) {
      throw new Error(`POST /v1/cron failed: ${res.status}`);
    }
    return res.json();
  }
}

/**
 * Self-contained local simulator mirroring `diloco-server`'s RunCoordinatorDo,
 * R2 checkpoints, and Tier 2 online `autoresearch` canary ratchet so anyone
 * visiting the Pages app can contribute rounds and inspect live telemetry.
 */
export class LocalSimulatorClient {
  constructor() {
    this.paramCount = 2048;
    this.baseWeights = new Float32Array(this.paramCount);
    for (let i = 0; i < this.paramCount; i++) {
      this.baseWeights[i] = Math.sin(i * 0.13) * 0.05;
    }
    this.patchWeights = new Float32Array(this.paramCount);
    this.mainStep = 12;
    this.mainTokens = 148_500_000;
    this.mainValBpb = 1.94;
    this.mainRecipe = { ...DEFAULT_RECIPE, inner_lr: 3.75e-4, inner_steps: 96 };
    this.activeNodes = 18;
    this.leaseSeq = 1;
    this.expSeq = 15;
    this.pendingMain = 0;
    this.pendingCanary = 0;
    this.canary = {
      experiment_id: "exp_#14",
      mutation_summary: "inner_steps=96, inner_lr=4.0e-4",
      main_tokens_window: 14_200_000,
      canary_tokens_window: 11_800_000,
      main_efficiency: 0.0041,
      canary_efficiency: 0.0056,
      ready_to_resolve: false,
      recipe: { ...this.mainRecipe, recipe_id: "recipe-exp-14", inner_lr: 4e-4 },
    };
    this.telemetry = [
      { timestamp_ms: Date.now() - 3600_000 * 6, track: "main", step: 0, total_tokens: 0, val_bpb: 2.85 },
      { timestamp_ms: Date.now() - 3600_000 * 5, track: "main", step: 2, total_tokens: 24_000_000, val_bpb: 2.52 },
      { timestamp_ms: Date.now() - 3600_000 * 4, track: "main", step: 4, total_tokens: 49_000_000, val_bpb: 2.31 },
      { timestamp_ms: Date.now() - 3600_000 * 3, track: "main", step: 6, total_tokens: 74_000_000, val_bpb: 2.18 },
      { timestamp_ms: Date.now() - 3600_000 * 2, track: "main", step: 8, total_tokens: 99_000_000, val_bpb: 2.08 },
      { timestamp_ms: Date.now() - 3600_000, track: "main", step: 10, total_tokens: 124_000_000, val_bpb: 2.01 },
      { timestamp_ms: Date.now(), track: "main", step: 12, total_tokens: 148_500_000, val_bpb: 1.94 },
    ];
    this.recipeLog = [
      {
        experiment_id: "exp_#13",
        resolved_at_ms: Date.now() - 5400_000,
        outcome: "promoted",
        mutation_summary: "inner_steps=96 (+50%)",
        main_efficiency: 0.0034,
        canary_efficiency: 0.0046,
        recipe: { ...this.mainRecipe },
      },
      {
        experiment_id: "exp_#12",
        resolved_at_ms: Date.now() - 10_800_000,
        outcome: "reverted",
        mutation_summary: "outer_lr=1.15 (+64%)",
        main_efficiency: 0.0035,
        canary_efficiency: 0.0021,
        recipe: { ...DEFAULT_RECIPE, outer_lr: 1.15 },
      },
    ];
    this.milestones = [
      { tag: "v1.0", step: 0, total_tokens: 0, val_bpb: 2.85, patch_r2_key: "models/main/delta_0.bin" },
      { tag: "v1.1", step: 6, total_tokens: 74_000_000, val_bpb: 2.18, patch_r2_key: "models/main/delta_6.bin" },
      { tag: "v1.2", step: 12, total_tokens: 148_500_000, val_bpb: 1.94, patch_r2_key: "models/main/delta_12.bin" },
    ];
  }

  async getMetrics() {
    return {
      model_version: "v1",
      param_count: 65_069_760,
      main_step: this.mainStep,
      main_tokens: this.mainTokens,
      main_val_bpb: this.mainValBpb,
      main_pending_deltas: this.pendingMain % 16,
      main_min_quorum: 4,
      main_k_quorum: 16,
      main_grace_window_ms: 15_000,
      main_recipe: { ...this.mainRecipe },
      active_nodes: this.activeNodes,
      canary: this.canary ? { ...this.canary } : null,
      telemetry: [...this.telemetry],
      recipe_log: [...this.recipeLog],
      milestones: [...this.milestones],
    };
  }

  async requestLease(workerId) {
    const seq = this.leaseSeq++;
    const isCanary = this.canary && seq % 10 === 0;
    const track = isCanary ? "canary" : "main";
    const shardId = isCanary ? seq * 2 + 1 : seq * 2;
    return {
      lease_id: `sim-lease-${String(seq).padStart(6, "0")}`,
      worker_id: workerId,
      track,
      base_step: this.mainStep,
      shard_id: shardId,
      base_url: "/sim/models/base_v1.bin",
      patch_url: `/sim/models/${track}/delta_${this.mainStep}.bin`,
      shard_url: `/sim/shards/fw_${String(shardId).padStart(5, "0")}.bin`,
      val_url: "/sim/shards/val.bin",
      delta_upload_url: `/sim/deltas/${seq}`,
      recipe: isCanary ? { ...this.canary.recipe } : { ...this.mainRecipe },
      expires_at_ms: Date.now() + 300_000,
    };
  }

  async fetchArtifact(path) {
    if (path.includes("base_")) {
      return encodeFp16Blob(MAGIC_BASE, 0, this.baseWeights);
    }
    if (path.includes("delta_")) {
      return encodeFp16Blob(MAGIC_PATCH, this.mainStep, this.patchWeights);
    }
    // Synthetic uint16 shard
    const tokens = new Uint16Array(256);
    for (let i = 0; i < tokens.length; i++) tokens[i] = (i * 17 + 31) % 256;
    return new Uint8Array(tokens.buffer);
  }

  async uploadDelta(_path, deltaBytes) {
    return { uploaded: true, bytes: deltaBytes.byteLength };
  }

  async commitDelta(payload) {
    const tokens = payload.tokens_processed || 131_072;
    const gain = Math.max(0.002, (payload.val_bpb_before - payload.val_bpb_after) * 0.25);
    if (this.canary && payload.track === "canary") {
      this.pendingCanary++;
      this.canary.canary_tokens_window += tokens * 40;
      this.canary.canary_efficiency = +(this.canary.canary_efficiency + 0.0003).toFixed(4);
      if (this.canary.canary_tokens_window >= 20_000_000) {
        this.canary.ready_to_resolve = true;
      }
      return { accepted: true, track: "canary", pending_count: this.pendingCanary, k_quorum: 4 };
    }
    this.pendingMain++;
    this.mainTokens += tokens * 16;
    this.mainStep += 1;
    this.mainValBpb = Math.max(1.15, +(this.mainValBpb - gain).toFixed(4));
    for (let i = 0; i < this.patchWeights.length; i++) {
      this.patchWeights[i] -= 0.0005 * Math.cos(i + this.mainStep);
    }
    this.telemetry.push({
      timestamp_ms: Date.now(),
      track: "main",
      step: this.mainStep,
      total_tokens: this.mainTokens,
      val_bpb: this.mainValBpb,
    });
    if (this.canary) {
      this.canary.main_tokens_window += tokens * 16;
    }
    return { accepted: true, track: "main", pending_count: this.pendingMain, k_quorum: 16 };
  }

  async resolveCanary() {
    if (!this.canary) {
      return null;
    }
    const promoted = this.canary.canary_efficiency > this.canary.main_efficiency + 0.0005;
    if (promoted) {
      this.mainRecipe = { ...this.canary.recipe };
    }
    const entry = {
      experiment_id: this.canary.experiment_id,
      resolved_at_ms: Date.now(),
      outcome: promoted ? "promoted" : "reverted",
      mutation_summary: this.canary.mutation_summary,
      main_efficiency: this.canary.main_efficiency,
      canary_efficiency: this.canary.canary_efficiency,
      recipe: { ...this.canary.recipe },
    };
    this.recipeLog.unshift(entry);
    const nextNum = this.expSeq++;
    const nextLr = +(this.mainRecipe.inner_lr * (nextNum % 2 === 0 ? 1.15 : 0.85)).toExponential(2);
    this.canary = {
      experiment_id: `exp_#${nextNum}`,
      mutation_summary: `inner_lr=${nextLr}, outer_momentum=0.92`,
      main_tokens_window: 0,
      canary_tokens_window: 0,
      main_efficiency: 0.0042,
      canary_efficiency: 0.0048,
      ready_to_resolve: false,
      recipe: { ...this.mainRecipe, recipe_id: `recipe-exp-${nextNum}`, inner_lr: Number(nextLr) },
    };
    return entry;
  }

  async triggerCron(forceResolve = true) {
    const entry = await this.resolveCanary(forceResolve);
    return { ResolvedCanary: entry };
  }

  /** Helper used by local round runner to produce a real int8 quantized delta. */
  buildLocalDelta(step, beforeWeights, afterWeights, clipSigma) {
    const diff = new Float32Array(beforeWeights.length);
    for (let i = 0; i < diff.length; i++) {
      diff[i] = beforeWeights[i] - afterWeights[i];
    }
    return quantizeDeltaInt8(step, diff, clipSigma);
  }
}
