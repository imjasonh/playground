import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");

test("browser app ships index.html, ES modules, and vendored wasm engine", () => {
  assert.ok(fs.existsSync(path.join(root, "index.html")), "index.html missing");
  assert.ok(fs.existsSync(path.join(root, "styles.css")), "styles.css missing");
  assert.ok(fs.existsSync(path.join(root, "src/main.js")), "src/main.js missing");
  assert.ok(fs.existsSync(path.join(root, "src/renderer.js")), "src/renderer.js missing");
  assert.ok(fs.existsSync(path.join(root, "src/net.js")), "src/net.js missing");
  assert.ok(
    fs.existsSync(path.join(root, "vendor/rails_engine/rails_server.js")),
    "vendored wasm JS glue missing"
  );
  assert.ok(
    fs.existsSync(path.join(root, "vendor/rails_engine/rails_server_bg.wasm")),
    "vendored wasm binary missing"
  );
});

test("vendored wasm engine initializes and simulates a local North America game in Node", async () => {
  const wasmJsPath = path.join(root, "vendor/rails_engine/rails_server.js");
  const wasmBinPath = path.join(root, "vendor/rails_engine/rails_server_bg.wasm");
  const mod = await import(wasmJsPath);
  const bytes = fs.readFileSync(wasmBinPath);
  await mod.default({ module_or_path: bytes });

  const engine = new mod.WasmEngine();
  const map = JSON.parse(engine.get_map_json());
  assert.equal(map.id, "united_states");
  assert.ok(map.mileposts.length > 1500);
  assert.equal(map.cities.length, 51);
  assert.equal(map.cities.filter((c) => c.size === "major").length, 6);

  const state = JSON.parse(
    engine.start_local_game(
      JSON.stringify({
        mode: "fast",
        events_enabled: true,
        players: [
          { name: "Alice", is_bot: true },
          { name: "Bob", is_bot: true },
        ],
        seed: 12345,
      })
    )
  );
  assert.equal(state.phase, "initial_build");
  assert.equal(state.players.length, 2);
  assert.equal(state.players[0].cash, 60);
  assert.equal(state.players[0].hand.length, 5);

  const afterBot = JSON.parse(engine.step_local_ai());
  assert.notEqual(afterBot.current_player, state.current_player);
  assert.ok(afterBot.tracks.length > 0, "bot should build initial track");
});

test("wasm preview_build enforces major-city exit cap and post-upgrade build lock", async () => {
  const wasmJsPath = path.join(root, "vendor/rails_engine/rails_server.js");
  const wasmBinPath = path.join(root, "vendor/rails_engine/rails_server_bg.wasm");
  const mod = await import(wasmJsPath);
  const bytes = fs.readFileSync(wasmBinPath);
  await mod.default({ module_or_path: bytes });

  const engine = new mod.WasmEngine();
  const map = JSON.parse(engine.get_map_json());
  const mpById = new Map(map.mileposts.map((m) => [m.id, m]));
  const majorMps = new Set(
    map.cities.filter((c) => c.size === "major").flatMap((c) => c.mileposts)
  );

  let state = JSON.parse(
    engine.start_local_game(
      JSON.stringify({
        mode: "standard",
        events_enabled: false,
        players: [
          { name: "Alice", is_bot: false },
          { name: "Bob", is_bot: true },
        ],
        seed: 77,
      })
    )
  );
  const pid = state.current_player;
  assert.equal(engine.effective_move_limit_for(pid), 9);

  // Collect 3 distinct clear-terrain mileposts directly adjacent to Major Cities ($1M each).
  const exits = [];
  for (const e of map.edges) {
    if (e.kind !== "normal") { continue; }
    const aMaj = majorMps.has(e.a);
    const bMaj = majorMps.has(e.b);
    if (aMaj === bMaj) { continue; }
    const from = aMaj ? e.a : e.b;
    const to = aMaj ? e.b : e.a;
    if (mpById.get(to)?.terrain === "clear" && !exits.some((x) => x.to === to)) {
      exits.push({ from, to });
    }
    if (exits.length >= 4) { break; }
  }
  assert.ok(exits.length >= 3, "expected at least 3 major city exits");

  // Build 2 exits out of major cities.
  for (let i = 0; i < 2; i++) {
    state = JSON.parse(
      engine.apply_local_action(
        pid,
        JSON.stringify({ type: "build_track", edges: [[exits[i].from, exits[i].to]] })
      )
    );
  }
  assert.equal(state.turn_tracker.major_city_exits, 2);

  // Previewing a 3rd major city exit must report affordable=false with clear error!
  const thirdPreview = JSON.parse(engine.preview_build(pid, exits[2].to));
  assert.equal(thirdPreview.affordable, false);
  assert.match(thirdPreview.error, /more than 2 track segments out of Major Cities/i);

  // Undo and upgrade train: preview_build must report affordable=false with upgrade error!
  state = JSON.parse(engine.apply_local_action(pid, JSON.stringify({ type: "undo" })));
  state = JSON.parse(
    engine.apply_local_action(
      pid,
      JSON.stringify({ type: "upgrade_train", target_tier: "fast_freight" })
    )
  );
  assert.equal(engine.effective_move_limit_for(pid), 12);
  const afterUpg = JSON.parse(engine.preview_build(pid, exits[0].to));
  assert.equal(afterUpg.affordable, false);
  assert.match(afterUpg.error, /upgraded your train/i);
});

