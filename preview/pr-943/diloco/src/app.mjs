// Public Live Dashboard & Browser Contributor UI for Self-Improving DiLoCo.
// Connects directly to the Cloudflare Worker (`diloco-server`) and runs real
// Rust Wasm training + real autoregressive inference from R2 checkpoints.
// Fails loudly whenever the backend or Wasm runtime encounters an error.

import { LiveCoordinatorClient } from "./client.mjs";

export const DEFAULT_WORKER_URL = "https://diloco.imjasonh.workers.dev";

const SVG_NS = "http://www.w3.org/2000/svg";
const el = (id) => document.getElementById(id);

function loadOrCreateWorkerId() {
  const key = "diloco_worker_id";
  try {
    const existing = window.localStorage.getItem(key);
    if (existing && /^node-[a-z0-9]{6,}$/i.test(existing)) {
      return existing;
    }
    const fresh = `node-${Math.random().toString(36).slice(2, 8)}`;
    window.localStorage.setItem(key, fresh);
    return fresh;
  } catch {
    return `node-${Math.random().toString(36).slice(2, 8)}`;
  }
}

const state = {
  workerUrl: DEFAULT_WORKER_URL,
  client: new LiveCoordinatorClient(DEFAULT_WORKER_URL),
  worker: null,
  contributing: false,
  loopRunning: false,
  cancelRetryWait: null,
  inFlightUpload: null,
  genSeq: 1,
  milestoneOutputs: new Map(),
  workerId: typeof window !== "undefined" ? loadOrCreateWorkerId() : "node-local0",
  metrics: null,
};

function fmtNum(n) {
  if (n >= 1e9) {
    return `${(n / 1e9).toFixed(2)}B`;
  }
  if (n >= 1e6) {
    return `${(n / 1e6).toFixed(2)}M`;
  }
  if (n >= 1e3) {
    return `${(n / 1e3).toFixed(1)}K`;
  }
  return String(n);
}

function makeEl(tag, className, text) {
  const node = document.createElement(tag);
  if (className) {
    node.className = className;
  }
  if (text !== undefined) {
    node.textContent = text;
  }
  return node;
}

function makeSvgEl(tag, attrs, text) {
  const node = document.createElementNS(SVG_NS, tag);
  for (const [k, v] of Object.entries(attrs)) {
    node.setAttribute(k, String(v));
  }
  if (text !== undefined) {
    node.textContent = text;
  }
  return node;
}

function logEvent(msg) {
  const log = el("event-log");
  if (!log) {
    return;
  }
  const ts = new Date().toLocaleTimeString();
  const row = makeEl("div", "log-row", `[${ts}] ${msg}`);
  log.prepend(row);
  while (log.children.length > 40) {
    log.lastChild.remove();
  }
}

function setConnectionStatus(ok, errorMessage = "") {
  const pill = el("mode-pill");
  const banner = el("error-banner");
  const detail = el("error-banner-detail");
  if (pill) {
    if (ok) {
      pill.className = "pill pill-good";
      pill.textContent = "LIVE WORKER";
    } else {
      pill.className = "pill pill-err";
      pill.textContent = "BACKEND ERROR";
    }
  }
  if (banner) {
    banner.hidden = ok;
  }
  if (detail && !ok) {
    detail.textContent = errorMessage || `Could not reach ${state.workerUrl}`;
  }
}

function renderCurve(telemetry) {
  const svg = el("bpb-chart");
  if (!svg || !telemetry || telemetry.length === 0) {
    return;
  }
  const pts = telemetry.filter((p) => p.track === "main");
  if (pts.length === 0) {
    return;
  }

  const w = 640;
  const h = 210;
  const pad = { top: 18, right: 20, bottom: 28, left: 48 };
  const plotW = w - pad.left - pad.right;
  const plotH = h - pad.top - pad.bottom;

  const rawMinBpb = Math.min(...pts.map((p) => p.val_bpb));
  const rawMaxBpb = Math.max(...pts.map((p) => p.val_bpb));
  const bpbPad = Math.max(0.05, (rawMaxBpb - rawMinBpb) * 0.08);
  const minBpb = Math.max(0, rawMinBpb - bpbPad);
  const maxBpb = rawMaxBpb + bpbPad;
  const midBpb = (minBpb + maxBpb) / 2;

  const minTok = Math.min(...pts.map((p) => p.total_tokens));
  const maxTok = Math.max(...pts.map((p) => p.total_tokens));
  const tokSpan = maxTok - minTok;

  const xOf = (p, idx) => {
    if (tokSpan > 0) {
      return pad.left + ((p.total_tokens - minTok) / tokSpan) * plotW;
    }
    if (pts.length > 1) {
      return pad.left + (idx / (pts.length - 1)) * plotW;
    }
    return pad.left + plotW / 2;
  };
  const yOf = (bpb) =>
    pad.top + ((maxBpb - bpb) / Math.max(1e-4, maxBpb - minBpb)) * plotH;

  const midY = pad.top + plotH / 2;
  const firstStep = pts[0].step;
  const lastStep = pts[pts.length - 1].step;
  const stepRangeLabel =
    firstStep === lastStep ? `Step ${lastStep}` : `Steps ${firstStep}–${lastStep}`;

  const nodes = [
    makeSvgEl("line", {
      x1: pad.left,
      y1: pad.top,
      x2: w - pad.right,
      y2: pad.top,
      stroke: "#1e293b",
      "stroke-dasharray": "3 3",
    }),
    makeSvgEl("line", {
      x1: pad.left,
      y1: midY,
      x2: w - pad.right,
      y2: midY,
      stroke: "#1e293b",
      "stroke-dasharray": "3 3",
    }),
    makeSvgEl("line", {
      x1: pad.left,
      y1: h - pad.bottom,
      x2: w - pad.right,
      y2: h - pad.bottom,
      stroke: "#334155",
    }),
    makeSvgEl("line", {
      x1: pad.left,
      y1: pad.top,
      x2: pad.left,
      y2: h - pad.bottom,
      stroke: "#334155",
    }),
    makeSvgEl("text", { x: 6, y: pad.top + 4, fill: "#94a3b8", "font-size": 11 }, maxBpb.toFixed(2)),
    makeSvgEl("text", { x: 6, y: midY + 4, fill: "#64748b", "font-size": 11 }, midBpb.toFixed(2)),
    makeSvgEl("text", { x: 6, y: h - pad.bottom, fill: "#94a3b8", "font-size": 11 }, minBpb.toFixed(2)),
    makeSvgEl(
      "text",
      { x: pad.left, y: h - 6, fill: "#94a3b8", "font-size": 11 },
      `${fmtNum(minTok)} tok`
    ),
    makeSvgEl(
      "text",
      {
        x: pad.left + plotW / 2,
        y: h - 6,
        fill: "#64748b",
        "font-size": 11,
        "text-anchor": "middle",
      },
      stepRangeLabel
    ),
    makeSvgEl(
      "text",
      {
        x: w - pad.right,
        y: h - 6,
        fill: "#94a3b8",
        "font-size": 11,
        "text-anchor": "end",
      },
      `${fmtNum(maxTok)} tok`
    ),
  ];

  if (pts.length > 1) {
    const d = pts
      .map(
        (p, i) =>
          `${i === 0 ? "M" : "L"}${xOf(p, i).toFixed(1)},${yOf(p.val_bpb).toFixed(1)}`
      )
      .join(" ");
    nodes.push(
      makeSvgEl("path", {
        d,
        fill: "none",
        stroke: "#38bdf8",
        "stroke-width": 2.2,
        "stroke-linejoin": "round",
      })
    );
  }

  if (pts.length <= 40) {
    for (let i = 0; i < pts.length; i++) {
      const p = pts[i];
      nodes.push(
        makeSvgEl("circle", {
          cx: xOf(p, i).toFixed(1),
          cy: yOf(p.val_bpb).toFixed(1),
          r: 3,
          fill: "#38bdf8",
        })
      );
    }
  } else {
    const lastIdx = pts.length - 1;
    const last = pts[lastIdx];
    nodes.push(
      makeSvgEl("circle", {
        cx: xOf(last, lastIdx).toFixed(1),
        cy: yOf(last.val_bpb).toFixed(1),
        r: 4,
        fill: "#38bdf8",
      })
    );
  }

  svg.replaceChildren(...nodes);
}

function renderLeaderboard(m) {
  const box = el("leaderboard-box");
  const summary = el("leaderboard-summary");
  if (!box) {
    return;
  }
  const entries = m.leaderboard || [];
  if (summary) {
    summary.textContent = `${m.total_contributors ?? entries.length} anonymous contributors`;
  }

  const shareEl = el("stat-share");
  const rankEl = el("stat-rank");
  if (shareEl && rankEl) {
    if (m.me) {
      shareEl.textContent = `${m.me.share_pct.toFixed(2)}%`;
      rankEl.textContent = `Rank #${m.me.rank} · ${fmtNum(m.me.tokens_processed)} tok · ${m.me.rounds_committed} rounds (${state.workerId})`;
    } else {
      shareEl.textContent = "0.00%";
      rankEl.textContent = `ID ${state.workerId} · contribute a round to rank`;
    }
  }

  if (entries.length === 0) {
    box.replaceChildren(
      makeEl("p", "muted", "No committed rounds yet. Start contributing to claim Rank #1.")
    );
    return;
  }

  const table = makeEl("table", "leaderboard-table");
  const thead = document.createElement("thead");
  const headRow = document.createElement("tr");
  for (const label of ["Rank", "Anonymous Node", "Share", "Tokens", "Rounds"]) {
    headRow.append(makeEl("th", "", label));
  }
  thead.append(headRow);

  const tbody = document.createElement("tbody");
  for (const entry of entries) {
    const isMe = entry.worker_id === state.workerId;
    const row = makeEl("tr", isMe ? "leaderboard-row-me" : "");
    row.append(makeEl("td", "", `#${entry.rank}`));

    const idCell = document.createElement("td");
    idCell.append(makeEl("code", "", entry.worker_id));
    if (isMe) {
      idCell.append(document.createTextNode(" "), makeEl("span", "pill pill-good", "YOU"));
    }
    row.append(
      idCell,
      makeEl("td", "", `${entry.share_pct.toFixed(2)}%`),
      makeEl("td", "", fmtNum(entry.tokens_processed)),
      makeEl("td", "", String(entry.rounds_committed))
    );
    tbody.append(row);
  }
  table.append(thead, tbody);
  box.replaceChildren(table);
}

function displayedMilestones(m) {
  const list = [...(m?.milestones || [])];
  if (m?.main_patch_r2_key) {
    const alreadyListed = list.some((ms) => ms.patch_r2_key === m.main_patch_r2_key);
    if (!alreadyListed) {
      list.push({
        tag: "Latest",
        step: m.main_step,
        total_tokens: m.main_tokens,
        val_bpb: m.main_val_bpb,
        patch_r2_key: m.main_patch_r2_key,
      });
    }
  }
  return list;
}

function renderMilestoneCards(milestones, outputsByTag = state.milestoneOutputs) {
  const msEl = el("milestone-list");
  if (!msEl) {
    return;
  }
  if (!milestones || milestones.length === 0) {
    msEl.replaceChildren(makeEl("p", "muted", "No saved milestone checkpoints yet."));
    return;
  }
  const cards = milestones.map((ms) => {
    const card = makeEl("div", "milestone-card");
    const head = makeEl("div", "milestone-head");
    head.append(
      makeEl("strong", "", ms.tag),
      makeEl("span", "", `Step ${Number(ms.step)} · ${Number(ms.val_bpb).toFixed(2)} bpb`)
    );
    const outputText =
      outputsByTag?.get(ms.tag) ??
      'Click "Compare Milestones" to run real Wasm inference on this R2 checkpoint.';
    card.append(head, makeEl("p", "sample-text", outputText));
    return card;
  });
  msEl.replaceChildren(...cards);
}

function renderMetrics(m) {
  state.metrics = m;
  el("stat-bpb").textContent = Number(m.main_val_bpb).toFixed(4);
  el("stat-tokens").textContent = fmtNum(m.main_tokens);
  el("stat-nodes").textContent = String(m.active_nodes);
  const graceSec = Math.round((m.main_grace_window_ms ?? 15_000) / 1000);
  const quorumText =
    m.main_min_quorum !== undefined
      ? ` · Q ${m.main_pending_deltas ?? 0}/${m.main_min_quorum}–${m.main_k_quorum ?? 4} (${graceSec}s grace)`
      : "";
  el("stat-step").textContent =
    `Step ${m.main_step} (${fmtNum(m.param_count)} params)${quorumText}`;
  el("active-recipe").textContent = JSON.stringify(m.main_recipe, null, 2);

  renderCurve(m.telemetry);
  renderLeaderboard(m);

  const canaryBox = el("canary-box");
  const ratchetBtn = el("btn-resolve-canary");
  const nowUtcMin = new Date().getUTCMinutes();
  const nextCronMin = nowUtcMin < 45 ? 45 - nowUtcMin : 60 - nowUtcMin;
  const cronEta = nextCronMin <= 1 ? "< 1 min" : `~${nextCronMin} min`;

  if (m.canary) {
    const c = m.canary;
    const windowTarget = m.model_version?.startsWith("tiny") ? 256_000 : 20_000_000;
    const pct = Math.min(100, Math.round((c.canary_tokens_window / windowTarget) * 100));
    const delta = c.canary_efficiency - c.main_efficiency;
    const winning = delta > 0.0005;
    let badge = "WITHIN NOISE";
    if (winning) {
      badge = "WINNING";
    } else if (delta < -0.0005) {
      badge = "TRAILING";
    }

    const header = makeEl("div", "canary-header");
    header.append(
      makeEl("strong", "", c.experiment_id),
      document.createTextNode(": "),
      makeEl("code", "", c.mutation_summary),
      document.createTextNode(" "),
      makeEl("span", `pill ${winning ? "pill-good" : "pill-muted"}`, badge)
    );

    const grid = makeEl("div", "canary-grid");
    const cells = [
      ["Main Efficiency", `${c.main_efficiency.toFixed(4)} bpb/Mtok`],
      ["Canary Efficiency", `${c.canary_efficiency.toFixed(4)} bpb/Mtok`],
      ["Eval Window", `${fmtNum(c.canary_tokens_window)} / ${fmtNum(windowTarget)} (${pct}%)`],
    ];
    for (const [label, value] of cells) {
      const cell = makeEl("div");
      cell.append(makeEl("span", "label", label), makeEl("div", "val", value));
      grid.append(cell);
    }

    const bar = makeEl("div", "progress-bar");
    const fill = makeEl("div", "progress-fill");
    fill.style.width = `${pct}%`;
    bar.append(fill);

    const ready = Boolean(c.ready_to_resolve) || pct >= 100;
    const note = makeEl("p", ready ? "canary-note canary-note-ready" : "canary-note muted");
    if (ready && winning) {
      note.textContent = `Eval complete — auto-promotes to main on the next Cron Trigger in ${cronEta}, or click "Promote Canary Now" to apply immediately.`;
      if (ratchetBtn) {
        ratchetBtn.textContent = "Promote Canary Now";
        ratchetBtn.className = "primary";
      }
    } else if (ready) {
      note.textContent = `Eval complete — auto-reverts on the next Cron Trigger in ${cronEta}, or click "Revert Canary Now" to discard and move on immediately.`;
      if (ratchetBtn) {
        ratchetBtn.textContent = "Revert Canary Now";
        ratchetBtn.className = "";
      }
    } else {
      note.textContent = `Collecting canary tokens (${pct}% of window). No action needed — auto-evaluates on the Cron Trigger (${cronEta}) once full, or click "Resolve Early" to decide now.`;
      if (ratchetBtn) {
        ratchetBtn.textContent = "Resolve Early";
        ratchetBtn.className = "";
      }
    }

    canaryBox.replaceChildren(header, grid, bar, note);
  } else {
    if (ratchetBtn) {
      ratchetBtn.textContent = "Start Experiment Now";
      ratchetBtn.className = "";
    }
    canaryBox.replaceChildren(
      makeEl(
        "p",
        "muted",
        `No active canary experiment. Next experiment starts automatically on the Cron Trigger in ${cronEta}, or click "Start Experiment Now".`
      )
    );
  }

  const logEl = el("recipe-log");
  const logEntries = m.recipe_log || [];
  if (logEntries.length === 0) {
    logEl.replaceChildren(makeEl("p", "muted", "No resolved experiments yet."));
  } else {
    const items = logEntries.map((r) => {
      const item = makeEl("div", "commit-item");
      item.append(
        makeEl("span", `pill ${r.outcome === "promoted" ? "pill-good" : "pill-warn"}`, r.outcome),
        makeEl("strong", "", r.experiment_id),
        makeEl("code", "", r.mutation_summary),
        makeEl(
          "span",
          "muted",
          `main ${r.main_efficiency.toFixed(4)} vs canary ${r.canary_efficiency.toFixed(4)} bpb/Mtok`
        )
      );
      return item;
    });
    logEl.replaceChildren(...items);
  }

  renderMilestoneCards(displayedMilestones(m), state.milestoneOutputs);
}

async function refreshMetrics() {
  try {
    const m = await state.client.getMetrics(state.workerId);
    setConnectionStatus(true);
    renderMetrics(m);
  } catch (err) {
    setConnectionStatus(false, err.message);
    logEvent(`Backend error: ${err.message}`);
    throw err;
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

async function generateFromCheckpoint(version, patchKey, isBase, prompt, temperature) {
  const hasBase = await checkWorkerHasBase(version);
  const baseUrl = `/v1/artifacts/models/base_${version}.bin`;
  const [baseBytes, patchBytes] = await Promise.all([
    hasBase ? Promise.resolve(new Uint8Array(0)) : state.client.fetchArtifact(baseUrl),
    !isBase && patchKey
      ? state.client.fetchArtifact(`/v1/artifacts/${patchKey}`)
      : Promise.resolve(new Uint8Array(0)),
  ]);

  const requestId = state.genSeq++;
  return new Promise((resolve, reject) => {
    const onMsg = (ev) => {
      if (ev.data.type === "generate_complete" && ev.data.requestId === requestId) {
        state.worker.removeEventListener("message", onMsg);
        resolve(ev.data.text);
      } else if (ev.data.type === "generate_error" && ev.data.requestId === requestId) {
        state.worker.removeEventListener("message", onMsg);
        reject(new Error(ev.data.message));
      }
    };
    state.worker.addEventListener("message", onMsg);
    state.worker.postMessage(
      {
        type: "generate",
        requestId,
        version,
        baseBytes: baseBytes.buffer,
        patchBytes: patchBytes.buffer,
        prompt,
        maxNewTokens: 80,
        temperature,
        seed: 42,
      },
      [baseBytes.buffer, patchBytes.buffer]
    );
  });
}

async function runMilestoneInference() {
  const milestones = displayedMilestones(state.metrics);
  if (milestones.length === 0) {
    logEvent("No milestones loaded yet — connect to the live Worker first.");
    return;
  }
  const prompt = el("prompt-input").value || "Distributed training lets ";
  const tempRaw = Number.parseFloat(el("temp-select")?.value ?? "0.4");
  const temperature = Number.isFinite(tempRaw) ? tempRaw : 0.4;
  const version = state.metrics.model_version || "tiny-v2";
  for (const ms of milestones) {
    state.milestoneOutputs.set(ms.tag, "Running real Wasm inference on R2 checkpoint…");
  }
  renderMilestoneCards(milestones, state.milestoneOutputs);

  for (const ms of milestones) {
    try {
      const isBase = ms.step === 0 || ms.patch_r2_key.includes("base_");
      const text = await generateFromCheckpoint(
        version,
        ms.patch_r2_key,
        isBase,
        prompt,
        temperature
      );
      state.milestoneOutputs.set(ms.tag, text);
    } catch (err) {
      state.milestoneOutputs.set(ms.tag, `Inference failed: ${err.message}`);
      logEvent(`Milestone ${ms.tag} inference failed: ${err.message}`);
    }
    renderMilestoneCards(displayedMilestones(state.metrics), state.milestoneOutputs);
  }
}

async function runOneRound() {
  const lease = await state.client.requestLease(state.workerId);
  const version = state.metrics?.model_version || "tiny-v2";
  logEvent(
    `Leased ${lease.lease_id} [${lease.track.toUpperCase()}] shard #${lease.shard_id} (H=${lease.recipe.inner_steps}, lr=${lease.recipe.inner_lr})`
  );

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

  // Decoupled DiLoCo: overlap delta upload/commit with the next compute round.
  const uploadTask = (async () => {
    try {
      const uploadRes = await state.client.uploadDelta(
        lease.delta_upload_url,
        roundResult.deltaBytes
      );
      const commitRes = await state.client.commitDelta({
        lease_id: lease.lease_id,
        track: lease.track,
        tokens_processed: roundResult.tokensProcessed,
        val_bpb_before: roundResult.valBpbBefore,
        val_bpb_after: roundResult.valBpbAfter,
      });
      const minQ = commitRes.min_quorum ?? 1;
      const shareMsg = commitRes.contributor
        ? `, share ${commitRes.contributor.share_pct.toFixed(2)}% (#${commitRes.contributor.rank})`
        : "";
      const warmMsg = roundResult.innerStepCount
        ? `, warm AdamW #${roundResult.innerStepCount}`
        : "";
      logEvent(
        `Committed ${lease.lease_id} (${uploadRes.bytes}B int8, ${roundResult.stepsExecuted} steps / ${fmtNum(roundResult.tokensProcessed)} tok, val_bpb ${roundResult.valBpbBefore.toFixed(3)}→${roundResult.valBpbAfter.toFixed(3)}, OPFS ${roundResult.cacheHit ? "HIT" : "MISS"}, Q ${commitRes.pending_count}/${minQ}–${commitRes.k_quorum}${warmMsg}${shareMsg})`
      );
      await refreshMetrics();
    } catch (err) {
      setConnectionStatus(false, err.message);
      logEvent(`Background upload/commit failed (continuing): ${err.message}`);
    }
  })();

  if (state.inFlightUpload) {
    await state.inFlightUpload;
  }
  state.inFlightUpload = uploadTask;
}

function waitForRetry(delayMs) {
  return new Promise((resolve) => {
    let settled = false;
    const finish = () => {
      if (settled) {
        return;
      }
      settled = true;
      clearTimeout(timer);
      if (typeof window !== "undefined") {
        window.removeEventListener("online", onOnline);
      }
      state.cancelRetryWait = null;
      resolve();
    };
    const onOnline = () => {
      logEvent("Network back online — resuming contribution immediately.");
      finish();
    };
    const timer = setTimeout(finish, delayMs);
    if (typeof window !== "undefined") {
      window.addEventListener("online", onOnline, { once: true });
    }
    state.cancelRetryWait = finish;
  });
}

async function contributeLoop() {
  if (state.loopRunning) {
    return;
  }
  state.loopRunning = true;
  let consecutiveFailures = 0;

  try {
    while (state.contributing) {
      try {
        await runOneRound();
        if (consecutiveFailures > 0) {
          consecutiveFailures = 0;
          setConnectionStatus(true);
          logEvent("Connection recovered — contributing normally.");
        }
        await waitForRetry(400);
      } catch (err) {
        consecutiveFailures += 1;
        const backoffMs = Math.min(30_000, 1000 * 2 ** (consecutiveFailures - 1));
        const backoffSec = (backoffMs / 1000).toFixed(0);
        setConnectionStatus(
          false,
          `${err.message} — retrying in ${backoffSec}s (attempt #${consecutiveFailures})`
        );
        logEvent(`Round failed (retrying in ${backoffSec}s): ${err.message}`);
        await waitForRetry(backoffMs);
      }
    }
    if (state.inFlightUpload) {
      await state.inFlightUpload;
      state.inFlightUpload = null;
    }
  } finally {
    state.loopRunning = false;
  }
}

function init() {
  state.worker = new Worker(new URL("./worker.mjs", import.meta.url), { type: "module" });
  state.worker.addEventListener("message", (ev) => {
    if (ev.data.type === "capabilities") {
      el("cap-webgpu").textContent = ev.data.webgpuInfo;
      const capWasm = el("cap-wasm");
      if (capWasm) {
        capWasm.textContent = ev.data.wasmLoaded
          ? "Rust Wasm loaded"
          : `Wasm load failed: ${ev.data.wasmError || "unknown"}`;
      }
      if (!ev.data.wasmLoaded) {
        logEvent(`Wasm initialization failed: ${ev.data.wasmError || "unknown"}`);
      }
    }
  });
  state.worker.postMessage({ type: "init" });

  el("toggle-contribute").addEventListener("click", () => {
    state.contributing = !state.contributing;
    el("toggle-contribute").textContent = state.contributing
      ? "Stop Contributing"
      : "Start Contributing Compute";
    if (state.contributing) {
      contributeLoop();
    } else if (state.cancelRetryWait) {
      state.cancelRetryWait();
    }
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
      setConnectionStatus(false, err.message);
      logEvent(`Cron tick error: ${err.message}`);
    }
  });

  async function connectToUrl(url) {
    const trimmed = url.trim();
    if (!trimmed) {
      setConnectionStatus(false, "Worker URL is required.");
      logEvent("Connect failed: Worker URL cannot be empty.");
      return;
    }
    state.workerUrl = trimmed;
    state.client = new LiveCoordinatorClient(trimmed);
    try {
      await refreshMetrics();
      logEvent(`Connected to Live Coordinator: ${state.workerUrl}`);
    } catch {
      // refreshMetrics already surfaced the error loudly in the banner and log.
    }
  }

  el("btn-connect").addEventListener("click", async () => {
    await connectToUrl(el("worker-url").value);
  });

  const retryBtn = el("btn-retry-live");
  if (retryBtn) {
    retryBtn.addEventListener("click", async () => {
      const target = el("worker-url").value.trim() || DEFAULT_WORKER_URL;
      el("worker-url").value = target;
      await connectToUrl(target);
    });
  }

  el("btn-generate").addEventListener("click", () => {
    runMilestoneInference();
  });

  const params = new URLSearchParams(window.location.search);
  const initialUrl = (params.get("worker") ?? el("worker-url").value ?? DEFAULT_WORKER_URL).trim();
  el("worker-url").value = initialUrl;
  connectToUrl(initialUrl);
}

if (typeof document !== "undefined") {
  init();
}
