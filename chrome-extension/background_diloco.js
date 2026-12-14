// Background DiLoCo compute contributor for the Chrome extension service worker.
//
// Runs real Rust Wasm training rounds against the live Cloudflare Worker on a
// 1-minute chrome.alarms cadence whenever the user enables background compute
// in the side panel. Keeps all state in chrome.storage.local under "diloco"
// and survives transient network errors without disabling itself.

import initWasm, { BrowserTrainer } from "./vendor/diloco_wasm/diloco_server.js";

export const DILOCO_ALARM = "diloco-compute";
export const DILOCO_STORAGE_KEY = "diloco";
export const DILOCO_WORKER_URL = "https://diloco.imjasonh.workers.dev";
export const DILOCO_UI_URL = "https://imjasonh.github.io/playground/diloco/";

const PERIOD_MINUTES = 1;
const MAX_ROUNDS_PER_WAKE = 3;
const MAX_WAKE_MS = 20_000;
const REQUEST_TIMEOUT_MS = 25_000;

function errorText(error) {
  if (error && typeof error.message === "string") {
    return error.message;
  }
  return String(error);
}

function makeWorkerId() {
  const bytes = new Uint8Array(4);
  if (globalThis.crypto && typeof globalThis.crypto.getRandomValues === "function") {
    globalThis.crypto.getRandomValues(bytes);
  } else {
    for (let i = 0; i < bytes.length; i += 1) {
      bytes[i] = Math.floor(Math.random() * 256);
    }
  }
  const hex = Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("");
  return `node-ext-${hex}`;
}

export function defaultDilocoState(existing = null) {
  const prev = existing && typeof existing === "object" ? existing : {};
  return {
    enabled: prev.enabled === true,
    workerId:
      typeof prev.workerId === "string" && /^node-[a-z0-9-]+$/i.test(prev.workerId)
        ? prev.workerId
        : makeWorkerId(),
    workerUrl:
      typeof prev.workerUrl === "string" && prev.workerUrl.startsWith("http")
        ? prev.workerUrl
        : DILOCO_WORKER_URL,
    rounds: typeof prev.rounds === "number" ? prev.rounds : 0,
    tokens: typeof prev.tokens === "number" ? prev.tokens : 0,
    lastValBpb: typeof prev.lastValBpb === "number" ? prev.lastValBpb : null,
    rank: typeof prev.rank === "number" ? prev.rank : null,
    sharePct: typeof prev.sharePct === "number" ? prev.sharePct : null,
    lastRunAt: typeof prev.lastRunAt === "number" ? prev.lastRunAt : null,
    lastError: typeof prev.lastError === "string" ? prev.lastError : "",
    running: false,
  };
}

async function fetchWithTimeout(fetchImpl, url, options = {}) {
  const init = { ...options };
  if (
    !init.signal &&
    typeof AbortSignal !== "undefined" &&
    typeof AbortSignal.timeout === "function"
  ) {
    init.signal = AbortSignal.timeout(REQUEST_TIMEOUT_MS);
  }
  return fetchImpl(url, init);
}

async function defaultLoadWasm(api) {
  const wasmUrl =
    api && api.runtime && typeof api.runtime.getURL === "function"
      ? api.runtime.getURL("vendor/diloco_wasm/diloco_server_bg.wasm")
      : undefined;
  await initWasm(wasmUrl);
  return { BrowserTrainer };
}

export function startDiloco(api, deps = {}) {
  const fetchImpl = deps.fetch || globalThis.fetch.bind(globalThis);
  const loadWasm = deps.loadWasm || (() => defaultLoadWasm(api));
  const now = deps.now || (() => Date.now());
  const maxRounds = deps.maxRoundsPerWake || MAX_ROUNDS_PER_WAKE;
  const maxWakeMs = deps.maxWakeMs || MAX_WAKE_MS;

  let runningPromise = null;
  let wasmModPromise = null;
  let trainer = null;
  let loadedVersion = null;

  async function readState() {
    const stored = await api.storage.local.get(DILOCO_STORAGE_KEY);
    return defaultDilocoState(stored[DILOCO_STORAGE_KEY]);
  }

  async function writeState(state) {
    await api.storage.local.set({ [DILOCO_STORAGE_KEY]: state });
    return state;
  }

  async function ensureTrainer(baseUrl, version, basePath) {
    if (!wasmModPromise) {
      wasmModPromise = loadWasm().catch((error) => {
        wasmModPromise = null;
        throw error;
      });
    }
    const mod = await wasmModPromise;
    if (!trainer || loadedVersion !== version) {
      const preset = version.startsWith("tiny") ? "tiny_demo" : "production_65m";
      trainer = new mod.BrowserTrainer(preset, 42n);
      const baseRes = await fetchWithTimeout(fetchImpl, `${baseUrl}${basePath}`);
      if (!baseRes.ok) {
        throw new Error(`GET ${basePath} failed (${baseRes.status})`);
      }
      const baseBytes = new Uint8Array(await baseRes.arrayBuffer());
      trainer.load_base_checkpoint(baseBytes);
      loadedVersion = version;
    }
    return trainer;
  }

  async function fetchBytes(baseUrl, path) {
    const url = path.startsWith("http") ? path : `${baseUrl}${path}`;
    const res = await fetchWithTimeout(fetchImpl, url);
    if (!res.ok) {
      throw new Error(`GET ${path} failed (${res.status})`);
    }
    return new Uint8Array(await res.arrayBuffer());
  }

  async function runSingleRound(state) {
    const baseUrl = state.workerUrl.replace(/\/$/, "");
    const leaseRes = await fetchWithTimeout(fetchImpl, `${baseUrl}/v1/lease`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ worker_id: state.workerId }),
    });
    if (!leaseRes.ok) {
      throw new Error(`POST /v1/lease failed (${leaseRes.status})`);
    }
    const lease = await leaseRes.json();
    const versionMatch =
      typeof lease.base_url === "string"
        ? lease.base_url.match(/base_([^/]+)\.bin$/)
        : null;
    const version = versionMatch ? versionMatch[1] : "tiny-v2";

    const activeTrainer = await ensureTrainer(baseUrl, version, lease.base_url);
    const [patchBytes, shardBytes, valBytes] = await Promise.all([
      lease.patch_url ? fetchBytes(baseUrl, lease.patch_url) : Promise.resolve(null),
      fetchBytes(baseUrl, lease.shard_url),
      fetchBytes(baseUrl, lease.val_url),
    ]);

    if (patchBytes && patchBytes.byteLength > 0) {
      activeTrainer.apply_patch(patchBytes);
    }

    const trainTokens = new Uint16Array(
      shardBytes.buffer,
      shardBytes.byteOffset,
      Math.floor(shardBytes.byteLength / 2),
    );
    const valTokens = new Uint16Array(
      valBytes.buffer,
      valBytes.byteOffset,
      Math.floor(valBytes.byteLength / 2),
    );

    const recipe = lease.recipe || {};
    const effectiveSteps = version.startsWith("tiny")
      ? Math.min(recipe.inner_steps || 16, 48)
      : recipe.inner_steps || 64;
    const runRecipe = { ...recipe, inner_steps: effectiveSteps };
    const bpt = version.startsWith("tiny") ? 1.0 : 3.8;
    const seqLen = version.startsWith("tiny") ? 48 : 512;

    const valBpbBefore = activeTrainer.evaluate_val_bpb(valTokens, bpt);
    const deltaBytes = new Uint8Array(
      activeTrainer.run_round(
        lease.base_step,
        trainTokens,
        valTokens,
        JSON.stringify(runRecipe),
        bpt,
      ),
    );
    const valBpbAfter = activeTrainer.evaluate_val_bpb(valTokens, bpt);

    const uploadUrl = lease.delta_upload_url.startsWith("http")
      ? lease.delta_upload_url
      : `${baseUrl}${lease.delta_upload_url}`;
    const putRes = await fetchWithTimeout(fetchImpl, uploadUrl, {
      method: "PUT",
      headers: { "Content-Type": "application/octet-stream" },
      body: deltaBytes,
    });
    if (!putRes.ok) {
      throw new Error(`PUT ${lease.delta_upload_url} failed (${putRes.status})`);
    }

    const tokensProcessed = effectiveSteps * seqLen;
    const commitRes = await fetchWithTimeout(fetchImpl, `${baseUrl}/v1/commit`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({
        lease_id: lease.lease_id,
        track: lease.track,
        tokens_processed: tokensProcessed,
        val_bpb_before: valBpbBefore,
        val_bpb_after: valBpbAfter,
      }),
    });
    if (!commitRes.ok) {
      throw new Error(`POST /v1/commit failed (${commitRes.status})`);
    }
    const commit = await commitRes.json();

    return {
      tokensProcessed,
      valBpbAfter,
      contributor: commit.contributor || null,
    };
  }

  async function runBurst() {
    let state = await readState();
    if (!state.enabled) {
      return state;
    }
    state = await writeState({ ...state, running: true });
    const startedAt = now();

    try {
      for (let i = 0; i < maxRounds; i += 1) {
        const latest = await readState();
        if (!latest.enabled) {
          state = latest;
          break;
        }
        const result = await runSingleRound(latest);
        state = await writeState({
          ...latest,
          running: true,
          rounds: latest.rounds + 1,
          tokens: latest.tokens + result.tokensProcessed,
          lastValBpb: result.valBpbAfter,
          rank: result.contributor ? result.contributor.rank : latest.rank,
          sharePct: result.contributor ? result.contributor.share_pct : latest.sharePct,
          lastRunAt: now(),
          lastError: "",
        });
        if (now() - startedAt >= maxWakeMs) {
          break;
        }
      }
    } catch (error) {
      const latest = await readState();
      state = await writeState({
        ...latest,
        running: false,
        lastRunAt: now(),
        lastError: errorText(error),
      });
      return state;
    }

    const finalState = await readState();
    return writeState({ ...finalState, running: false });
  }

  function run() {
    if (!runningPromise) {
      runningPromise = runBurst()
        .catch((error) => {
          console.error(error);
        })
        .finally(() => {
          runningPromise = null;
        });
    }
    return runningPromise;
  }

  async function syncAlarm(enabled) {
    if (!api.alarms) {
      return;
    }
    if (enabled) {
      const existing = await api.alarms.get(DILOCO_ALARM);
      if (!existing) {
        await api.alarms.create(DILOCO_ALARM, {
          delayInMinutes: PERIOD_MINUTES,
          periodInMinutes: PERIOD_MINUTES,
        });
      }
    } else {
      await api.alarms.clear(DILOCO_ALARM);
    }
  }

  async function setEnabled(enabled) {
    const current = await readState();
    const next = await writeState({
      ...current,
      enabled: enabled === true,
      lastError: enabled === true ? "" : current.lastError,
    });
    await syncAlarm(next.enabled);
    if (next.enabled) {
      run();
    }
    return next;
  }

  if (api.alarms && api.alarms.onAlarm) {
    api.alarms.onAlarm.addListener((alarm) => {
      if (alarm && alarm.name === DILOCO_ALARM) {
        return run();
      }
      return Promise.resolve();
    });
  }

  if (api.runtime && api.runtime.onMessage) {
    api.runtime.onMessage.addListener((message, _sender, sendResponse) => {
      if (!message || message.target !== "diloco") {
        return;
      }
      if (message.type === "set-enabled") {
        setEnabled(message.enabled === true)
          .then((state) => sendResponse({ ok: true, state }))
          .catch((error) => sendResponse({ ok: false, error: errorText(error) }));
        return true;
      }
      if (message.type === "run-now") {
        run()
          .then((state) => sendResponse({ ok: true, state }))
          .catch((error) => sendResponse({ ok: false, error: errorText(error) }));
        return true;
      }
      return undefined;
    });
  }

  const ready = readState().then(async (state) => {
    await writeState({ ...state, running: false });
    await syncAlarm(state.enabled);
    if (state.enabled) {
      run();
    }
  });

  return { run, setEnabled, ready };
}
