// Public Live Dashboard & Browser Contributor UI for Self-Improving DiLoCo.

import { LiveCoordinatorClient, LocalSimulatorClient } from "./client.mjs";

export const DEFAULT_WORKER_URL = "https://diloco.imjasonh.workers.dev";

const el = (id) => document.getElementById(id);

const state = {
  mode: "live", // "live" | "sim"
  workerUrl: DEFAULT_WORKER_URL,
  client: new LiveCoordinatorClient(DEFAULT_WORKER_URL),
  worker: null,
  contributing: false,
  roundsCompleted: 0,
  workerId: `tab-${Math.random().toString(36).slice(2, 8)}`,
  metrics: null,
};

function escapeHtml(value) {
  return String(value ?? "")
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;")
    .replace(/'/g, "&#39;");
}

function fmtNum(n) {
  if (n >= 1e9) return `${(n / 1e9).toFixed(2)}B`;
  if (n >= 1e6) return `${(n / 1e6).toFixed(2)}M`;
  if (n >= 1e3) return `${(n / 1e3).toFixed(1)}K`;
  return String(n);
}

function logEvent(msg) {
  const log = el("event-log");
  if (!log) return;
  const ts = new Date().toLocaleTimeString();
  const row = document.createElement("div");
  row.className = "log-row";
  row.textContent = `[${ts}] ${msg}`;
  log.prepend(row);
  while (log.children.length > 40) log.lastChild.remove();
}

function renderCurve(telemetry) {
  const svg = el("bpb-chart");
  if (!svg || !telemetry || telemetry.length === 0) return;
  const pts = telemetry.filter((p) => p.track === "main");
  if (pts.length === 0) return;

  const w = 640;
  const h = 210;
  const pad = { top: 18, right: 20, bottom: 28, left: 48 };
  const minBpb = Math.min(...pts.map((p) => p.val_bpb)) - 0.05;
  const maxBpb = Math.max(...pts.map((p) => p.val_bpb)) + 0.05;
  const maxTok = Math.max(1, ...pts.map((p) => p.total_tokens));

  const xOf = (tok) =>
    pad.left + (tok / maxTok) * (w - pad.left - pad.right);
  const yOf = (bpb) =>
    pad.top + ((maxBpb - bpb) / Math.max(1e-4, maxBpb - minBpb)) * (h - pad.top - pad.bottom);

  const path =
    pts.length > 1
      ? `<path d="${pts
          .map((p, i) => `${i === 0 ? "M" : "L"}${xOf(p.total_tokens).toFixed(1)},${yOf(p.val_bpb).toFixed(1)}`)
          .join(" ")}" fill="none" stroke="#38bdf8" stroke-width="2.5" />`
      : "";

  const circles = pts
    .map(
      (p) =>
        `<circle cx="${xOf(p.total_tokens).toFixed(1)}" cy="${yOf(p.val_bpb).toFixed(1)}" r="3.5" fill="#38bdf8" />`
    )
    .join("");

  svg.innerHTML = `
    <line x1="${pad.left}" y1="${h - pad.bottom}" x2="${w - pad.right}" y2="${h - pad.bottom}" stroke="#334155" />
    <line x1="${pad.left}" y1="${pad.top}" x2="${pad.left}" y2="${h - pad.bottom}" stroke="#334155" />
    <text x="6" y="${pad.top + 6}" fill="#94a3b8" font-size="11">${maxBpb.toFixed(2)}</text>
    <text x="6" y="${h - pad.bottom}" fill="#94a3b8" font-size="11">${minBpb.toFixed(2)}</text>
    <text x="${w - pad.right - 56}" y="${h - 6}" fill="#94a3b8" font-size="11">${escapeHtml(fmtNum(maxTok))} tok</text>
    ${path}
    ${circles}
  `;
}

function renderMetrics(m) {
  state.metrics = m;
  el("stat-bpb").textContent = Number(m.main_val_bpb).toFixed(4);
  el("stat-tokens").textContent = fmtNum(m.main_tokens);
  el("stat-nodes").textContent = String(m.active_nodes);
  el("stat-step").textContent = `Step ${m.main_step} (${fmtNum(m.param_count)} params)`;
  el("active-recipe").textContent = JSON.stringify(m.main_recipe, null, 2);

  renderCurve(m.telemetry);

  const canaryBox = el("canary-box");
  if (m.canary) {
    const c = m.canary;
    const windowTarget = m.model_version?.startsWith("tiny") ? 256_000 : 20_000_000;
    const pct = Math.min(100, Math.round((c.canary_tokens_window / windowTarget) * 100));
    const delta = c.canary_efficiency - c.main_efficiency;
    const badge = delta > 0.0005 ? "WINNING" : delta < -0.0005 ? "TRAILING" : "WITHIN NOISE";
    canaryBox.innerHTML = `
      <div class="canary-header">
        <strong>${escapeHtml(c.experiment_id)}</strong>: <code>${escapeHtml(c.mutation_summary)}</code>
        <span class="pill ${delta > 0.0005 ? "pill-good" : "pill-muted"}">${badge}</span>
      </div>
      <div class="canary-grid">
        <div><span class="label">Main Efficiency</span><div class="val">${c.main_efficiency.toFixed(4)} bpb/Mtok</div></div>
        <div><span class="label">Canary Efficiency</span><div class="val">${c.canary_efficiency.toFixed(4)} bpb/Mtok</div></div>
        <div><span class="label">Eval Window</span><div class="val">${escapeHtml(fmtNum(c.canary_tokens_window))} / ${escapeHtml(fmtNum(windowTarget))} (${pct}%)</div></div>
      </div>
      <div class="progress-bar"><div class="progress-fill" style="width:${pct}%"></div></div>
    `;
  } else {
    canaryBox.innerHTML = `<p class="muted">No active canary experiment. Click "Run Cron Ratchet" or wait for the next 45-min Cron Trigger.</p>`;
  }

  const logEl = el("recipe-log");
  logEl.innerHTML =
    (m.recipe_log || [])
      .map(
        (r) => `
      <div class="commit-item">
        <span class="pill ${r.outcome === "promoted" ? "pill-good" : "pill-warn"}">${escapeHtml(r.outcome)}</span>
        <strong>${escapeHtml(r.experiment_id)}</strong>
        <code>${escapeHtml(r.mutation_summary)}</code>
        <span class="muted">main ${r.main_efficiency.toFixed(4)} vs canary ${r.canary_efficiency.toFixed(4)} bpb/Mtok</span>
      </div>`
      )
      .join("") || `<p class="muted">No resolved experiments yet.</p>`;

  const msEl = el("milestone-list");
  const prompt = el("prompt-input").value || "The transformer learns";
  msEl.innerHTML = (m.milestones || [])
    .map(
      (ms) => `
      <div class="milestone-card">
        <div class="milestone-head"><strong>${escapeHtml(ms.tag)}</strong> <span>Step ${Number(ms.step)} · ${Number(ms.val_bpb).toFixed(2)} bpb</span></div>
        <p class="sample-text">${escapeHtml(sampleGenerationForBpb(prompt, ms.val_bpb))}</p>
      </div>`
    )
    .join("");
}

function sampleGenerationForBpb(prompt, bpb) {
  if (bpb > 2.6) {
    return `${prompt} thq zrm a-e on.. xk 01 wq mmm [untrained random init]`;
  }
  if (bpb > 2.1) {
    return `${prompt} patterns in language and predicts common words across short windows.`;
  }
  return `${prompt} structured reasoning from crowdsourced WebGPU nodes using int8 pseudo-gradients and autonomous canary recipes.`;
}

async function refreshMetrics() {
  try {
    const m = await state.client.getMetrics();
    renderMetrics(m);
  } catch (err) {
    logEvent(`Metrics refresh error: ${err.message}`);
  }
}

function checkWorkerHasBase(version) {
  return new Promise((resolve) => {
    const onMsg = (ev) => {
      if (ev.data.type === "has_base_result" && ev.data.version === version) {
        state.worker.removeEventListener("message", onMsg);
        resolve(ev.data.cached);
      }
    };
    state.worker.addEventListener("message", onMsg);
    state.worker.postMessage({ type: "has_base", version });
  });
}

async function runOneRound() {
  const lease = await state.client.requestLease(state.workerId);
  const version = state.metrics?.model_version || "v1";
  logEvent(
    `Leased ${lease.lease_id} [${lease.track.toUpperCase()}] shard #${lease.shard_id} (H=${lease.recipe.inner_steps}, lr=${lease.recipe.inner_lr})`
  );

  // Only fetch base_<version>.bin over the network on an OPFS cache miss.
  const hasBase = await checkWorkerHasBase(version);
  const [baseBytes, patchBytes, shardBytes, valBytes] = await Promise.all([
    hasBase ? Promise.resolve(new Uint8Array(0)) : state.client.fetchArtifact(lease.base_url),
    lease.patch_url ? state.client.fetchArtifact(lease.patch_url) : Promise.resolve(new Uint8Array(0)),
    state.client.fetchArtifact(lease.shard_url),
    state.client.fetchArtifact(lease.val_url),
  ]);

  const roundResult = await new Promise((resolve, reject) => {
    const onMsg = (ev) => {
      if (ev.data.type === "round_complete") {
        state.worker.removeEventListener("message", onMsg);
        resolve(ev.data);
      } else if (ev.data.type === "error") {
        state.worker.removeEventListener("message", onMsg);
        reject(new Error(ev.data.message));
      }
    };
    state.worker.addEventListener("message", onMsg);
    state.worker.postMessage(
      {
        type: "run_round",
        version,
        baseStep: lease.base_step,
        baseBytes: baseBytes.buffer,
        patchBytes: patchBytes.buffer,
        shardBytes: shardBytes.buffer,
        valBytes: valBytes.buffer,
        recipe: lease.recipe,
      },
      [baseBytes.buffer, patchBytes.buffer, shardBytes.buffer, valBytes.buffer]
    );
  });

  const uploadRes = await state.client.uploadDelta(lease.delta_upload_url, roundResult.deltaBytes);
  const commitRes = await state.client.commitDelta({
    lease_id: lease.lease_id,
    track: lease.track,
    tokens_processed: roundResult.tokensProcessed,
    val_bpb_before: roundResult.valBpbBefore,
    val_bpb_after: roundResult.valBpbAfter,
  });

  state.roundsCompleted++;
  el("stat-local-rounds").textContent = String(state.roundsCompleted);
  logEvent(
    `Committed ${lease.lease_id} (${uploadRes.bytes}B int8 delta, OPFS ${roundResult.cacheHit ? "HIT" : "MISS"}, quorum ${commitRes.pending_count}/${commitRes.k_quorum})`
  );
  await refreshMetrics();
}

async function contributeLoop() {
  while (state.contributing) {
    try {
      await runOneRound();
    } catch (err) {
      logEvent(`Round failed: ${err.message}`);
      state.contributing = false;
      el("toggle-contribute").textContent = "Start Contributing Compute";
      break;
    }
    await new Promise((r) => setTimeout(r, 900));
  }
}

function init() {
  state.worker = new Worker(new URL("./worker.mjs", import.meta.url), { type: "module" });
  state.worker.addEventListener("message", (ev) => {
    if (ev.data.type === "capabilities") {
      el("cap-webgpu").textContent = ev.data.webgpuInfo;
      el("cap-wasm").textContent = ev.data.wasmLoaded
        ? "Rust Wasm loaded"
        : "JS/OPFS runtime active";
    }
  });
  state.worker.postMessage({ type: "init" });

  el("toggle-contribute").addEventListener("click", () => {
    state.contributing = !state.contributing;
    el("toggle-contribute").textContent = state.contributing
      ? "Stop Contributing"
      : "Start Contributing Compute";
    if (state.contributing) contributeLoop();
  });

  el("btn-resolve-canary").addEventListener("click", async () => {
    try {
      const action = await state.client.triggerCron(true);
      if (action?.StartedCanary) {
        logEvent(
          `Cron started ${action.StartedCanary.experiment_id}: ${action.StartedCanary.mutation_summary}`
        );
      } else if (action?.ResolvedCanary) {
        const entry = action.ResolvedCanary;
        logEvent(`Cron ratchet resolved ${entry.experiment_id}: ${entry.outcome.toUpperCase()}`);
      } else if (action?.WaitingForTokens) {
        logEvent(`Canary ${action.WaitingForTokens.experiment_id} waiting for more tokens`);
      }
      await refreshMetrics();
    } catch (err) {
      logEvent(`Cron tick error: ${err.message}`);
    }
  });

  el("btn-connect").addEventListener("click", async () => {
    const url = el("worker-url").value.trim();
    if (url) {
      state.mode = "live";
      state.workerUrl = url;
      state.client = new LiveCoordinatorClient(url);
      logEvent(`Switched to Live Coordinator: ${url}`);
    } else {
      state.mode = "sim";
      state.client = new LocalSimulatorClient();
      logEvent("Switched to Local Simulator mode");
    }
    await refreshMetrics();
  });

  el("btn-generate").addEventListener("click", () => {
    if (state.metrics) renderMetrics(state.metrics);
  });

  const params = new URLSearchParams(window.location.search);
  const initialUrl = (params.get("worker") ?? el("worker-url").value ?? DEFAULT_WORKER_URL).trim();
  el("worker-url").value = initialUrl;
  if (initialUrl) {
    state.mode = "live";
    state.workerUrl = initialUrl;
    state.client = new LiveCoordinatorClient(initialUrl);
  } else {
    state.mode = "sim";
    state.workerUrl = "";
    state.client = new LocalSimulatorClient();
  }

  state.client
    .getMetrics()
    .then((m) => {
      renderMetrics(m);
      if (state.mode === "live") {
        logEvent(`Connected to Live Coordinator: ${state.workerUrl}`);
      }
    })
    .catch(async (err) => {
      logEvent(
        `Could not reach ${state.workerUrl} (${err.message}); falling back to Local Simulator`
      );
      state.mode = "sim";
      state.client = new LocalSimulatorClient();
      await refreshMetrics();
    });
}

if (typeof document !== "undefined") {
  init();
}
