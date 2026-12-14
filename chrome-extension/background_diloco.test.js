import assert from "node:assert/strict";
import test from "node:test";

import {
  DILOCO_ALARM,
  DILOCO_STORAGE_KEY,
  startDiloco,
} from "./background_diloco.js";

function makeFakeChrome(initialStorage = {}) {
  const store = { ...initialStorage };
  const alarms = new Map();
  const alarmListeners = [];
  const messageListeners = [];

  return {
    store,
    alarmsMap: alarms,
    api: {
      runtime: {
        getURL: (p) => `chrome-extension://test/${p}`,
        onMessage: {
          addListener: (fn) => messageListeners.push(fn),
        },
      },
      storage: {
        local: {
          async get(key) {
            if (typeof key === "string") {
              return { [key]: store[key] };
            }
            return { ...store };
          },
          async set(obj) {
            Object.assign(store, obj);
          },
        },
      },
      alarms: {
        async get(name) {
          return alarms.get(name);
        },
        async create(name, info) {
          alarms.set(name, { name, ...info });
        },
        async clear(name) {
          return alarms.delete(name);
        },
        onAlarm: {
          addListener: (fn) => alarmListeners.push(fn),
        },
      },
    },
    async fireAlarm(name) {
      for (const fn of alarmListeners) {
        await fn({ name });
      }
    },
    sendMessage(message) {
      return new Promise((resolve) => {
        for (const fn of messageListeners) {
          const handled = fn(message, {}, resolve);
          if (handled) {
            return;
          }
        }
        resolve(undefined);
      });
    },
  };
}

function makeFakeWasm() {
  let loads = 0;
  let patches = 0;
  let rounds = 0;

  class BrowserTrainer {
    constructor() {}
    load_base_checkpoint() {
      loads += 1;
      return 0;
    }
    apply_patch() {
      patches += 1;
      return 1;
    }
    evaluate_val_bpb() {
      return 4.1 - rounds * 0.1;
    }
    run_round() {
      rounds += 1;
      return new Uint8Array([1, 2, 3, 4]);
    }
  }

  return {
    stats: () => ({ loads, patches, rounds }),
    loadWasm: async () => ({ BrowserTrainer }),
  };
}

test("diloco worker stays idle when disabled and runs real rounds when enabled", async () => {
  const fake = makeFakeChrome();
  const wasm = makeFakeWasm();
  let commits = 0;

  const fakeFetch = async (url, init = {}) => {
    if (url.endsWith("/v1/lease")) {
      return {
        ok: true,
        status: 200,
        async json() {
          return {
            lease_id: "lease-0001",
            track: "main",
            base_step: 1,
            base_url: "/v1/artifacts/models/base_tiny-v2.bin",
            patch_url: "/v1/artifacts/models/main/tiny-v2/delta_1.bin",
            shard_url: "/v1/artifacts/shards/tiny-v2/fw_00000.bin",
            val_url: "/v1/artifacts/shards/tiny-v2/val.bin",
            delta_upload_url: "/v1/deltas/lease-0001",
            recipe: { inner_steps: 8, inner_lr: 0.006 },
          };
        },
      };
    }
    if (init.method === "PUT") {
      return { ok: true, status: 200, async json() { return { uploaded: true }; } };
    }
    if (url.endsWith("/v1/commit")) {
      commits += 1;
      return {
        ok: true,
        status: 200,
        async json() {
          return {
            accepted: true,
            contributor: { rank: 1, share_pct: 42.5 },
          };
        },
      };
    }
    return {
      ok: true,
      status: 200,
      async arrayBuffer() {
        return new Uint8Array(64).buffer;
      },
    };
  };

  const diloco = startDiloco(fake.api, {
    fetch: fakeFetch,
    loadWasm: wasm.loadWasm,
    maxRoundsPerWake: 2,
  });
  await diloco.ready;

  assert.equal(fake.alarmsMap.has(DILOCO_ALARM), false);
  assert.equal(commits, 0);

  const resp = await fake.sendMessage({
    target: "diloco",
    type: "set-enabled",
    enabled: true,
  });
  assert.equal(resp.ok, true);
  assert.equal(fake.alarmsMap.has(DILOCO_ALARM), true);

  await diloco.run();
  const state = fake.store[DILOCO_STORAGE_KEY];
  assert.equal(state.enabled, true);
  assert.equal(state.running, false);
  assert.equal(state.rounds, 2);
  assert.equal(state.tokens, 2 * 8 * 48);
  assert.equal(state.rank, 1);
  assert.equal(state.sharePct, 42.5);
  assert.equal(state.lastError, "");
  assert.equal(wasm.stats().loads, 1);
  assert.equal(wasm.stats().patches, 2);
  assert.equal(wasm.stats().rounds, 2);
});

test("diloco worker records transient network error without disabling itself", async () => {
  const fake = makeFakeChrome({
    [DILOCO_STORAGE_KEY]: { enabled: true, workerId: "node-ext-test01", rounds: 0, tokens: 0 },
  });
  const wasm = makeFakeWasm();

  const diloco = startDiloco(fake.api, {
    fetch: async () => {
      throw new Error("net::ERR_NETWORK_CHANGED");
    },
    loadWasm: wasm.loadWasm,
    maxRoundsPerWake: 1,
  });
  await diloco.ready;
  await diloco.run();

  const state = fake.store[DILOCO_STORAGE_KEY];
  assert.equal(state.enabled, true);
  assert.equal(state.running, false);
  assert.match(state.lastError, /ERR_NETWORK_CHANGED/);
  assert.equal(fake.alarmsMap.has(DILOCO_ALARM), true);
});
