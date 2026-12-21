import * as THREE from "../vendor/three.module.min.js";
import { OrbitControls } from "../vendor/OrbitControls.js";
import {
  analyzeCode,
  completePrefix,
  highlightRust,
  lookupSymbol,
  parseCodeOverrides,
} from "./dsl.js";
import { buildThreeGroup, buildThreeGroupFromWasm, groupToStl } from "./geometry.js";
import { MODEL_LIST, MODELS } from "./models.js";
import { buildWasmModel, initFabioWasm } from "./wasm.js";

const el = {
  modelSelect: document.getElementById("model-select"),
  modelStates: document.getElementById("model-states"),
  statusBadge: document.getElementById("status-badge"),
  fileLabel: document.getElementById("file-label"),
  btnResetCode: document.getElementById("btn-reset-code"),
  diagCount: document.getElementById("diag-count"),
  gutter: document.getElementById("gutter"),
  codeStage: document.getElementById("code-stage"),
  codeHighlight: document.getElementById("code-highlight"),
  codeInput: document.getElementById("code-input"),
  autocomplete: document.getElementById("autocomplete"),
  hoverTip: document.getElementById("hover-tip"),
  diagPanel: document.getElementById("diag-panel"),
  seedInput: document.getElementById("seed-input"),
  btnPrev: document.getElementById("btn-prev"),
  btnNext: document.getElementById("btn-next"),
  btnRand: document.getElementById("btn-rand"),
  btnBatch: document.getElementById("btn-batch"),
  choicePill: document.getElementById("choice-pill"),
  modeSingle: document.getElementById("mode-single"),
  modeGrid: document.getElementById("mode-grid"),
  modeSheet: document.getElementById("mode-sheet"),
  batchCount: document.getElementById("batch-count"),
  glHost: document.getElementById("gl-host"),
  contactSheet: document.getElementById("contact-sheet"),
  hudDims: document.getElementById("hud-dims"),
  hudVol: document.getElementById("hud-vol"),
  hudMode: document.getElementById("hud-mode"),
  btnResetCam: document.getElementById("btn-reset-cam"),
  btnDownloadStl: document.getElementById("btn-download-stl"),
  btnDownloadSheet: document.getElementById("btn-download-sheet"),
  checksBar: document.getElementById("checks-bar"),
};

const state = {
  modelId: "drawer_handle",
  seed: 1,
  batchStart: 1,
  batchN: 9,
  viewMode: "single", // "single" | "grid" | "sheet"
  diagnostics: [],
  currentGroup: null,
  acItems: [],
  acIndex: 0,
  wasmReady: false,
  codeDirty: false,
  overrides: null,
};

function evaluateVariant(model, seed, options = {}) {
  // When the user edits code in the sidebar, evaluate live overrides immediately
  // so every change updates geometry, bounds, volume, and checks right away.
  if (!state.codeDirty && state.wasmReady) {
    const out = buildWasmModel(model.id, seed);
    if (out) {
      const m = out.meta;
      const report = {
        bounds: m.bounds,
        volume: m.volume_mm3,
        shells: m.shells,
        checks: m.checks,
        passed: m.passed,
      };
      const group = buildThreeGroupFromWasm(out.verts, out.indices, {
        ...options,
        failed: !m.passed || options.failed,
      });
      return {
        group,
        report,
        choiceLabel: m.choice_label,
        params: model.sample(seed),
        engineLabel: "WASM · manifold-rust",
      };
    }
  }
  const params = model.sample(seed, state.codeDirty ? state.overrides : null);
  const report = model.validate(params);
  const group = buildThreeGroup(model.id, params, {
    ...options,
    failed: !report.passed || options.failed,
  });
  return {
    group,
    report,
    choiceLabel: model.formatChoice(params),
    params,
    engineLabel: state.codeDirty ? "LIVE EDIT" : "JS preview",
  };
}

// --- three.js viewport setup ---
const renderer = new THREE.WebGLRenderer({ antialias: true, preserveDrawingBuffer: true });
renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
renderer.setClearColor(0x0f151e, 1);
el.glHost.appendChild(renderer.domElement);

const scene = new THREE.Scene();
const camera = new THREE.PerspectiveCamera(36, 1, 0.5, 4000);
camera.position.set(120, 95, 130);

const controls = new OrbitControls(camera, renderer.domElement);
controls.enableDamping = true;
controls.dampingFactor = 0.08;

const hemi = new THREE.HemisphereLight(0xf2f6ff, 0x243040, 1.05);
scene.add(hemi);
const key = new THREE.DirectionalLight(0xffffff, 0.85);
key.position.set(140, 220, 160);
scene.add(key);
const rim = new THREE.DirectionalLight(0x88b4ff, 0.35);
rim.position.set(-140, 80, -140);
scene.add(rim);

let bedGrid = new THREE.GridHelper(250, 25, 0x2d3b4e, 0x1d2633);
scene.add(bedGrid);
const axes = new THREE.AxesHelper(30);
axes.position.set(0, 0.15, 0);
scene.add(axes);

const contentRoot = new THREE.Group();
scene.add(contentRoot);

function resizeViewport() {
  const rect = el.glHost.getBoundingClientRect();
  if (rect.width < 10 || rect.height < 10) return;
  renderer.setSize(rect.width, rect.height, false);
  renderer.domElement.style.width = `${rect.width}px`;
  renderer.domElement.style.height = `${rect.height}px`;
  camera.aspect = rect.width / rect.height;
  camera.updateProjectionMatrix();
}

function frameContent() {
  const box = new THREE.Box3().setFromObject(contentRoot);
  if (box.isEmpty()) return;
  const size = new THREE.Vector3();
  const center = new THREE.Vector3();
  box.getSize(size);
  box.getCenter(center);
  const maxDim = Math.max(size.x, size.y, size.z, 20);
  const dist = maxDim * 1.9;
  controls.target.copy(center);
  camera.position.set(center.x + dist * 0.72, center.y + dist * 0.56, center.z + dist * 0.82);
  controls.update();
}

function animate() {
  requestAnimationFrame(animate);
  controls.update();
  renderer.render(scene, camera);
}
window.addEventListener("resize", resizeViewport);
resizeViewport();
animate();

// --- Populate model selector ---
for (const m of MODEL_LIST) {
  const opt = document.createElement("option");
  opt.value = m.id;
  opt.textContent = `${m.title} (${m.states} states)`;
  el.modelSelect.appendChild(opt);
}

// --- Editor rendering & live diagnostics ---
function updateEditor() {
  const code = el.codeInput.value;
  el.codeHighlight.innerHTML = highlightRust(code) + "\n";

  const { diagnostics } = analyzeCode(code);
  state.diagnostics = diagnostics;

  const lineCount = code.split("\n").length;
  const lineSeverity = new Map();
  for (const d of diagnostics) {
    const prev = lineSeverity.get(d.line);
    if (d.severity === "error" || !prev) lineSeverity.set(d.line, d.severity);
  }
  let gutterHtml = "";
  for (let i = 1; i <= lineCount; i++) {
    const sev = lineSeverity.get(i);
    gutterHtml += `<div class="gline ${sev === "error" ? "err" : sev === "warning" ? "warn" : ""}">${i}</div>`;
  }
  el.gutter.innerHTML = gutterHtml;

  const errs = diagnostics.filter((d) => d.severity === "error").length;
  const warns = diagnostics.length - errs;
  el.diagCount.textContent = `${errs} error(s), ${warns} warning(s)`;
  el.diagCount.style.color = errs > 0 ? "var(--bad)" : warns > 0 ? "var(--warn)" : "var(--good)";

  if (diagnostics.length === 0) {
    el.diagPanel.innerHTML = `<div class="diag-ok">✓ No syntax or fabio DSL diagnostics</div>`;
  } else {
    el.diagPanel.innerHTML = diagnostics
      .map(
        (d) => `<div class="diag-item" data-line="${d.line}">
          <span class="diag-sev ${d.severity}">${d.code}</span>
          <span>L${d.line}:${d.col} ${d.message}</span>
        </div>`
      )
      .join("");
    for (const row of el.diagPanel.querySelectorAll(".diag-item")) {
      row.addEventListener("click", () => {
        const line = Number(row.dataset.line);
        const lines = el.codeInput.value.split("\n");
        let pos = 0;
        for (let i = 0; i < line - 1 && i < lines.length; i++) pos += lines[i].length + 1;
        el.codeInput.focus();
        el.codeInput.setSelectionRange(pos, pos);
      });
    }
  }
  const model = MODELS[state.modelId];
  state.codeDirty = code.trim() !== model.code.trim();
  state.overrides = state.codeDirty ? parseCodeOverrides(code) : null;
  el.btnResetCode.style.display = state.codeDirty ? "inline-block" : "none";

  updateHoverTip();
  updateStatusBadge();
}

function updateHoverTip() {
  const pos = el.codeInput.selectionStart || 0;
  const text = el.codeInput.value;
  let start = pos;
  let end = pos;
  while (start > 0 && /[A-Za-z0-9_:]/.test(text[start - 1])) start--;
  while (end < text.length && /[A-Za-z0-9_!]/.test(text[end])) end++;
  const word = text.slice(start, end);
  const sym = lookupSymbol(word);
  if (sym) {
    el.hoverTip.innerHTML = `<code>${sym.sig}</code> — ${sym.doc}`;
  }
}

function openAutocomplete() {
  const pos = el.codeInput.selectionStart || 0;
  const text = el.codeInput.value;
  let start = pos;
  while (start > 0 && /[A-Za-z0-9_:]/.test(text[start - 1])) start--;
  const prefix = text.slice(start, pos);
  const items = completePrefix(prefix);
  if (!items.length) {
    el.autocomplete.style.display = "none";
    return;
  }
  state.acItems = items;
  state.acIndex = 0;
  el.autocomplete.innerHTML = items
    .map(
      (s, i) => `<div class="ac-item ${i === 0 ? "selected" : ""}" data-idx="${i}">
        <code>${s.name}</code> <span style="color:var(--muted);font-size:10.5px">${s.kind}</span>
        <div class="ac-doc">${s.doc}</div>
      </div>`
    )
    .join("");
  el.autocomplete.style.left = "56px";
  el.autocomplete.style.top = "40px";
  el.autocomplete.style.display = "block";
  for (const node of el.autocomplete.querySelectorAll(".ac-item")) {
    node.addEventListener("mousedown", (e) => {
      e.preventDefault();
      applyAutocomplete(items[Number(node.dataset.idx)], start, pos);
    });
  }
}

function applyAutocomplete(sym, start, pos) {
  const val = el.codeInput.value;
  el.codeInput.value = val.slice(0, start) + sym.name + val.slice(pos);
  const next = start + sym.name.length;
  el.codeInput.setSelectionRange(next, next);
  el.autocomplete.style.display = "none";
  updateEditor();
  refreshView();
}

function updateStatusBadge() {
  const model = MODELS[state.modelId];
  const params = model.sample(state.seed, state.codeDirty ? state.overrides : null);
  const report = model.validate(params);
  const hasCodeErrors = state.diagnostics.some((d) => d.severity === "error");
  const ok = report.passed && !hasCodeErrors;
  el.statusBadge.textContent = ok ? "PASS" : hasCodeErrors ? "CODE ERROR" : "CHECK FAIL";
  el.statusBadge.className = `badge ${ok ? "pass" : "fail"}`;
}

// --- Render 3D scene or contact sheet ---
function clearGroup(g) {
  while (g.children.length) g.remove(g.children[0]);
}

function renderSingle() {
  const model = MODELS[state.modelId];
  const hasErr = state.diagnostics.some((d) => d.severity === "error");
  const { group, report, choiceLabel, engineLabel } = evaluateVariant(model, state.seed, {
    failed: hasErr,
  });

  clearGroup(contentRoot);
  contentRoot.add(group);
  state.currentGroup = group;

  bedGrid.visible = true;
  el.glHost.style.display = "block";
  el.contactSheet.style.display = "none";
  el.btnDownloadSheet.style.display = "none";
  el.btnDownloadStl.style.display = "inline-block";
  el.hudMode.textContent = `${engineLabel} · Drag: orbit · Wheel: zoom`;
  updateHudAndChecks(choiceLabel, report);
  frameContent();
}

function renderSideBySideGrid() {
  const model = MODELS[state.modelId];
  const n = state.batchN;
  const cols = Math.ceil(Math.sqrt(n));
  const rows = Math.ceil(n / cols);

  clearGroup(contentRoot);
  bedGrid.visible = false;
  el.glHost.style.display = "block";
  el.contactSheet.style.display = "none";
  el.btnDownloadSheet.style.display = "none";
  el.btnDownloadStl.style.display = "inline-block";
  el.hudMode.textContent = `${state.wasmReady ? "WASM · " : ""}Parallel ${n}-up 3D · One camera rotates/zooms all`;

  // Compute uniform spacing from largest variant.
  let cell = 75;
  const entries = [];
  for (let i = 0; i < n; i++) {
    const s = state.batchStart + i;
    const v = evaluateVariant(model, s, { selected: s === state.seed });
    cell = Math.max(cell, Math.max(v.report.bounds[0], v.report.bounds[1], v.report.bounds[2]) * 1.35);
    entries.push({ seed: s, ...v });
  }

  for (let i = 0; i < entries.length; i++) {
    const { seed, group } = entries[i];
    const col = i % cols;
    const row = Math.floor(i / cols);
    const x = (col - (cols - 1) * 0.5) * cell;
    const z = (row - (rows - 1) * 0.5) * cell;

    const tile = new THREE.Group();
    tile.position.set(x, 0, z);
    const pad = new THREE.GridHelper(cell * 0.88, 6, seed === state.seed ? 0x4ea1ff : 0x2c394b, 0x1a222e);
    tile.add(pad);
    tile.add(group);
    contentRoot.add(tile);
    if (seed === state.seed) state.currentGroup = group;
  }

  const active = evaluateVariant(model, state.seed);
  updateHudAndChecks(active.choiceLabel, active.report);
  frameContent();
}

function renderContactSheet() {
  const model = MODELS[state.modelId];
  const n = state.batchN;
  const cols = Math.ceil(Math.sqrt(n));
  const rows = Math.ceil(n / cols);
  const tileSize = 260;

  const canvas = el.contactSheet;
  canvas.width = cols * tileSize;
  canvas.height = rows * tileSize;
  const ctx = canvas.getContext("2d");
  ctx.fillStyle = "#0e131b";
  ctx.fillRect(0, 0, canvas.width, canvas.height);

  // Use a dedicated offscreen WebGL snapshot renderer for crisp isometric tiles.
  const snapSize = tileSize - 16;
  const offRenderer = new THREE.WebGLRenderer({ antialias: true, preserveDrawingBuffer: true });
  offRenderer.setSize(snapSize, snapSize, false);
  offRenderer.setClearColor(0x161d28, 1);

  const offCam = new THREE.PerspectiveCamera(34, 1, 0.5, 2000);
  for (let i = 0; i < n; i++) {
    const s = state.batchStart + i;
    const { group: mesh, report: r, choiceLabel } = evaluateVariant(model, s, { selected: s === state.seed });

    const offScene = new THREE.Scene();
    offScene.add(new THREE.HemisphereLight(0xf2f6ff, 0x243040, 1.1));
    const dl = new THREE.DirectionalLight(0xffffff, 0.85);
    dl.position.set(120, 180, 140);
    offScene.add(dl);
    offScene.add(mesh);

    const box = new THREE.Box3().setFromObject(mesh);
    const size = new THREE.Vector3();
    const center = new THREE.Vector3();
    box.getSize(size);
    box.getCenter(center);
    const dist = Math.max(size.x, size.y, size.z, 18) * 2.15;
    offCam.position.set(center.x + dist * 0.72, center.y + dist * 0.55, center.z + dist * 0.82);
    offCam.lookAt(center);
    offRenderer.render(offScene, offCam);

    const ox = (i % cols) * tileSize;
    const oy = Math.floor(i / cols) * tileSize;
    ctx.drawImage(offRenderer.domElement, ox + 8, oy + 8);
    ctx.strokeStyle = s === state.seed ? "#4ea1ff" : "#293344";
    ctx.lineWidth = s === state.seed ? 2 : 1;
    ctx.strokeRect(ox + 8, oy + 8, snapSize, snapSize);

    ctx.font = "bold 12px ui-monospace, monospace";
    ctx.fillStyle = r.passed ? "#3fb950" : "#e6194b";
    ctx.fillText(`#${s} ${r.passed ? "PASS" : "FAIL"}`, ox + 16, oy + 26);

    ctx.font = "11px ui-monospace, monospace";
    ctx.fillStyle = "#c8d4e3";
    ctx.fillText(choiceLabel, ox + 16, oy + tileSize - 16);
  }
  offRenderer.dispose();

  el.glHost.style.display = "none";
  el.contactSheet.style.display = "block";
  el.btnDownloadSheet.style.display = "inline-block";
  el.btnDownloadStl.style.display = "none";
  el.hudMode.textContent = `${state.wasmReady ? "WASM · " : ""}Contact Sheet (${n} variants)`;
  const active = evaluateVariant(model, state.seed);
  updateHudAndChecks(active.choiceLabel, active.report);
}

function updateHudAndChecks(choiceLabel, report) {
  el.choicePill.textContent = choiceLabel;
  el.hudDims.textContent = `${report.bounds[0].toFixed(1)}×${report.bounds[1].toFixed(1)}×${report.bounds[2].toFixed(1)} mm`;
  el.hudVol.textContent = `${(report.volume / 1000).toFixed(1)} cm³ · ${report.shells} shell`;
  el.checksBar.innerHTML = report.checks
    .map(
      (c) => `<div class="check-chip ${c.pass ? "pass" : "fail"}">
        <strong>${c.name}</strong>
        <span>${c.margin >= 0 ? "+" : ""}${Number(c.margin).toFixed(2)} ${c.unit}</span>
      </div>`
    )
    .join("");
  updateStatusBadge();
}

function refreshView() {
  if (state.viewMode === "single") renderSingle();
  else if (state.viewMode === "grid") renderSideBySideGrid();
  else renderContactSheet();
}

function loadModel(id) {
  state.modelId = id;
  const m = MODELS[id];
  el.fileLabel.textContent = `examples/${m.id}.rs`;
  el.modelStates.textContent = `${m.states} states`;
  el.codeInput.value = m.code;
  updateEditor();
  refreshView();
}

function setMode(mode) {
  state.viewMode = mode;
  el.modeSingle.classList.toggle("active", mode === "single");
  el.modeGrid.classList.toggle("active", mode === "grid");
  el.modeSheet.classList.toggle("active", mode === "sheet");
  refreshView();
}

// --- Event wiring ---
el.modelSelect.addEventListener("change", () => loadModel(el.modelSelect.value));
el.modeSingle.addEventListener("click", () => setMode("single"));
el.modeGrid.addEventListener("click", () => setMode("grid"));
el.modeSheet.addEventListener("click", () => setMode("sheet"));
el.batchCount.addEventListener("change", () => {
  state.batchN = Number(el.batchCount.value);
  refreshView();
});

el.btnPrev.addEventListener("click", () => {
  state.seed = Math.max(0, state.seed - 1);
  el.seedInput.value = state.seed;
  refreshView();
});
el.btnNext.addEventListener("click", () => {
  state.seed += 1;
  el.seedInput.value = state.seed;
  refreshView();
});
el.btnRand.addEventListener("click", () => {
  state.seed = Math.floor(Math.random() * 10000);
  el.seedInput.value = state.seed;
  if (state.viewMode !== "single") state.batchStart = state.seed;
  refreshView();
});
el.btnBatch.addEventListener("click", () => {
  state.batchStart += state.batchN;
  state.seed = state.batchStart;
  el.seedInput.value = state.seed;
  if (state.viewMode === "single") setMode("grid");
  else refreshView();
});
el.seedInput.addEventListener("change", () => {
  state.seed = Math.max(0, Number(el.seedInput.value) || 0);
  el.seedInput.value = state.seed;
  refreshView();
});

el.btnResetCam.addEventListener("click", frameContent);
el.btnDownloadStl.addEventListener("click", () => {
  if (!state.currentGroup) return;
  const stl = groupToStl(state.currentGroup);
  const blob = new Blob([stl], { type: "model/stl" });
  const a = document.createElement("a");
  a.href = URL.createObjectURL(blob);
  a.download = `${state.modelId}_seed${state.seed}.stl`;
  a.click();
});
el.btnDownloadSheet.addEventListener("click", () => {
  const a = document.createElement("a");
  a.href = el.contactSheet.toDataURL("image/png");
  a.download = `${state.modelId}_sheet_${state.batchN}.png`;
  a.click();
});

let editTimer = null;
el.codeInput.addEventListener("input", () => {
  clearTimeout(editTimer);
  editTimer = setTimeout(() => {
    updateEditor();
    refreshView();
  }, 60);
});
el.btnResetCode.addEventListener("click", () => {
  el.codeInput.value = MODELS[state.modelId].code;
  updateEditor();
  refreshView();
});
el.codeInput.addEventListener("click", updateHoverTip);
el.codeInput.addEventListener("keyup", (e) => {
  if (e.key === "Escape") el.autocomplete.style.display = "none";
  updateHoverTip();
});
el.codeInput.addEventListener("keydown", (e) => {
  if (e.ctrlKey && e.code === "Space") {
    e.preventDefault();
    openAutocomplete();
  } else if (e.key === "Tab") {
    e.preventDefault();
    const s = el.codeInput.selectionStart;
    const end = el.codeInput.selectionEnd;
    el.codeInput.value = el.codeInput.value.slice(0, s) + "    " + el.codeInput.value.slice(end);
    el.codeInput.setSelectionRange(s + 4, s + 4);
    updateEditor();
  }
});
el.codeStage.addEventListener("scroll", () => {
  el.gutter.scrollTop = el.codeStage.scrollTop;
});

// Boot immediately with fallback, then upgrade live to exact fabio-core WASM meshes.
loadModel("drawer_handle");
initFabioWasm()
  .then(() => {
    state.wasmReady = true;
    refreshView();
  })
  .catch((err) => {
    console.warn("fabio-wasm unavailable, staying on JS preview:", err);
  });
