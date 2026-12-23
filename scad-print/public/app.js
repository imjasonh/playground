import { fetchGitHubProject, parseGitHubInput } from './lib/github.js';
import { projectFromUploads } from './lib/project.js';
import { subsetFor, validateProject } from './lib/scad.js';
import { Viewer, dimensions, parseStl } from './viewer.js';

const SAMPLE = `// Edit me, then press Render (⌘/Ctrl + Enter).
$fn = 96;

height = 40;
radius = 20;
wall = 2;

difference() {
  cylinder(h = height, r1 = radius, r2 = radius * 1.25);
  translate([0, 0, wall])
    cylinder(h = height, r1 = radius - wall, r2 = radius * 1.25 - wall);
}

// Text works too: the Liberation fonts are built in.
translate([0, -radius - 6, 0])
  linear_extrude(1.2) text("scad-print", size = 5, halign = "center");
`;

const $ = (id) => document.getElementById(id);
const el = (tag, props = {}, ...children) => {
  const node = document.createElement(tag);
  for (const [key, value] of Object.entries(props)) {
    if (key.includes('-')) {
      node.setAttribute(key, value);
    } else {
      node[key] = value;
    }
  }
  node.append(...children.filter((c) => c !== null && c !== undefined));
  return node;
};

const state = {
  project: null,
  results: new Map(),
  current: null,
  showAll: false,
  config: { slant: false, ordering: false },
  filaments: null,
  order: null,
};

let viewer = null;
function getViewer() {
  viewer ??= new Viewer($('viewer'));
  return viewer;
}

async function api(path, { method = 'GET', body, headers = {} } = {}) {
  const init = { method, headers: { ...headers } };
  if (body !== undefined) {
    init.body = JSON.stringify(body);
    init.headers['content-type'] = 'application/json';
  }
  const resp = await fetch(path, init);
  const data = await resp.json().catch(() => ({}));
  if (!resp.ok) {
    throw new Error(data.error || `HTTP ${resp.status}`);
  }
  return data;
}

const money = (n) => (Number.isFinite(Number(n)) ? `$${Number(n).toFixed(2)}` : '—');
const mm = (d) => `${d.x.toFixed(1)} × ${d.y.toFixed(1)} × ${d.z.toFixed(1)} mm`;
const kb = (n) => (n > 1 << 20 ? `${(n / (1 << 20)).toFixed(1)} MB` : `${Math.max(1, Math.round(n / 1024))} KB`);

// ---------- step 1: sources ----------

function setTab(name) {
  for (const tab of document.querySelectorAll('.tab')) {
    const on = tab.dataset.tab === name;
    tab.classList.toggle('active', on);
    tab.setAttribute('aria-selected', String(on));
  }
  for (const panel of document.querySelectorAll('.panel')) {
    panel.hidden = panel.dataset.panel !== name;
  }
}

function setProject(project, { showList }) {
  state.project = project;
  $('project').hidden = !showList;
  if (!showList) {
    return;
  }
  const paths = Object.keys(project.files).sort();
  $('project-title').textContent = project.source ? `Project · ${project.source}` : 'Project';
  const skipped = project.skipped?.length ? ` Skipped ${project.skipped.length} non-.scad file${project.skipped.length === 1 ? '' : 's'}.` : '';
  $('project-hint').textContent = `${paths.length} .scad file${paths.length === 1 ? '' : 's'}. Files that other files include or use are unchecked; they're libraries.${skipped}`;
  const list = $('file-list');
  list.replaceChildren(...paths.map((path) => {
    const box = el('input', { type: 'checkbox', value: path, checked: project.targets.includes(path) });
    return el('li', {}, el('label', {}, box, path));
  }));
}

function selectedTargets() {
  return [...$('file-list').querySelectorAll('input:checked')].map((b) => b.value);
}

function setSourceStatus(text, kind = '') {
  const s = $('source-status');
  s.textContent = text;
  s.className = `status ${kind}`;
}

async function renderEditor() {
  setSourceStatus('');
  const name = $('editor-name').value.trim() || 'model.scad';
  const path = name.endsWith('.scad') ? name : `${name}.scad`;
  try {
    const files = validateProject({ [path]: $('editor').value });
    setProject({ files, targets: [path] }, { showList: false });
    await renderTargets([path]);
  } catch (err) {
    setSourceStatus(err.message, 'error');
  }
}

async function loadUploads(fileList) {
  setSourceStatus('');
  try {
    const project = await projectFromUploads([...fileList]);
    setProject(project, { showList: true });
    if (Object.keys(project.files).length === 1) {
      await renderTargets(project.targets);
    }
  } catch (err) {
    setSourceStatus(err.message, 'error');
  }
}

async function loadGitHub(event) {
  event.preventDefault();
  const button = event.submitter;
  button.disabled = true;
  button.textContent = 'Loading…';
  setSourceStatus('');
  try {
    const parsed = parseGitHubInput($('gh-repo').value);
    const project = await fetchGitHubProject({
      ...parsed,
      ref: $('gh-ref').value.trim() || parsed.ref,
      path: $('gh-path').value.trim() || parsed.path,
    });
    setProject(project, { showList: true });
    if (project.truncated) {
      $('project-hint').textContent += ' GitHub truncated the file tree; narrow the path if files are missing.';
    }
  } catch (err) {
    setSourceStatus(err.message, 'error');
  } finally {
    button.disabled = false;
    button.textContent = 'Load .scad files';
  }
}

// ---------- step 2: render, view, download ----------

async function renderTargets(paths) {
  if (!paths.length) {
    return;
  }
  $('models-card').hidden = false;
  for (const path of paths) {
    state.results.set(path, { path, name: path.split('/').pop().replace(/\.scad$/i, '.stl'), status: 'pending' });
  }
  drawResults();
  const buttons = [$('render-editor'), $('render-project')];
  buttons.forEach((b) => { b.disabled = true; });
  try {
    for (const path of paths) {
      const files = subsetFor(state.project.files, path);
      let result;
      try {
        const data = await api('/api/render', { method: 'POST', body: { files, main: path } });
        result = data.results[0];
      } catch (err) {
        result = { path, status: 'error', log: err.message };
      }
      const entry = { ...state.results.get(path), ...result };
      if (entry.status === 'ok') {
        const buffer = await (await fetch(entry.url)).arrayBuffer();
        entry.geometry = parseStl(buffer);
        entry.dims = dimensions(entry.geometry);
      }
      state.results.set(path, entry);
      if (entry.status === 'ok' && (!state.current || !state.results.get(state.current)?.geometry)) {
        state.current = path;
      }
      drawResults();
      drawViewer();
    }
  } finally {
    buttons.forEach((b) => { b.disabled = false; });
  }
  drawPrint();
}

function statusChip(entry) {
  const label = { ok: entry.cached ? 'cached' : 'rendered', pending: 'rendering…', empty: 'no geometry', error: 'error' }[entry.status];
  return el('span', { className: `chip ${entry.status}` }, label);
}

function drawResults() {
  const items = [...state.results.values()].map((entry) => {
    const meta = [];
    if (entry.dims) {
      meta.push(mm(entry.dims));
    }
    if (entry.size) {
      meta.push(kb(entry.size));
    }
    if (entry.ms) {
      meta.push(`${(entry.ms / 1000).toFixed(1)} s`);
    }
    if (entry.dims && Math.max(entry.dims.x, entry.dims.y, entry.dims.z) > 220) {
      meta.push('larger than Slant 3D’s 220 mm build volume');
    }
    const li = el('li', { className: `result${state.current === entry.path ? ' selected' : ''}` },
      el('div', { className: 'result-head' }, el('span', { className: 'result-name' }, entry.path), statusChip(entry)),
      meta.length ? el('div', { className: 'result-meta' }, meta.join(' · ')) : null,
      entry.status === 'empty' ? el('div', { className: 'result-meta' }, 'Nothing at the top level; probably a library of modules.') : null,
      entry.status === 'ok'
        ? el('div', { className: 'row' },
          el('a', { href: `${entry.url}?download&name=${encodeURIComponent(entry.name)}`, download: entry.name }, `Download ${entry.name}`),
          el('code', { className: 'result-meta', title: 'sha256 cache key' }, entry.digest.slice(0, 12)))
        : null,
      entry.log ? el('details', {}, el('summary', {}, 'OpenSCAD log'), el('pre', {}, entry.log)) : null,
    );
    li.addEventListener('click', (e) => {
      if (e.target.closest('a, summary, pre')) {
        return;
      }
      if (entry.geometry) {
        state.current = entry.path;
        state.showAll = false;
        drawResults();
        drawViewer();
      }
    });
    return li;
  });
  $('results').replaceChildren(...items);
}

function modelColor(path) {
  const row = document.querySelector(`tr[data-path="${CSS.escape(path)}"] select`);
  const hex = row?.selectedOptions[0]?.dataset.hex;
  return hex ? Number.parseInt(hex.slice(1), 16) : 0x4f8cff;
}

function drawViewer() {
  const ready = [...state.results.values()].filter((e) => e.geometry);
  if (!ready.length) {
    return;
  }
  const shown = state.showAll ? ready : ready.filter((e) => e.path === state.current);
  getViewer().show(shown.map((e) => ({ geometry: e.geometry, color: modelColor(e.path) })));
  $('viewer-label').textContent = state.showAll ? `${ready.length} models` : `${shown[0]?.path ?? ''}${shown[0] ? ` · ${mm(shown[0].dims)}` : ''}`;
  $('show-all').textContent = state.showAll ? 'Show selected' : 'Show all';
}

// ---------- step 3: Slant 3D ----------

async function loadFilaments() {
  if (state.filaments) {
    return state.filaments;
  }
  const data = await api('/api/slant/filaments');
  state.filaments = data.filaments.sort((a, b) => a.profile.localeCompare(b.profile) || a.name.localeCompare(b.name));
  return state.filaments;
}

function filamentSelect(path) {
  const select = el('select', { 'aria-label': `Filament for ${path}` });
  const filaments = state.filaments ?? [];
  const groups = new Map();
  for (const f of filaments) {
    if (!groups.has(f.profile)) {
      groups.set(f.profile, el('optgroup', { label: f.profile }));
    }
    const option = el('option', { value: f.id }, f.name);
    option.dataset.hex = f.hex;
    groups.get(f.profile).append(option);
  }
  select.append(...groups.values());
  const preferred = filaments.find((f) => f.profile === 'PLA' && /black/i.test(f.color) && !/matte/i.test(f.color)) ?? filaments[0];
  if (preferred) {
    select.value = preferred.id;
  }
  return select;
}

function swatchFor(select) {
  const swatch = el('span', { className: 'swatch' });
  const update = () => { swatch.style.background = select.selectedOptions[0]?.dataset.hex ?? 'transparent'; };
  update();
  select.addEventListener('change', update);
  return swatch;
}

async function drawPrint() {
  const ok = [...state.results.values()].filter((e) => e.status === 'ok');
  if (!state.config.slant || ok.length === 0) {
    return;
  }
  $('print-card').hidden = false;
  try {
    await loadFilaments();
  } catch (err) {
    setPrintStatus(`Couldn’t load Slant 3D filaments: ${err.message}`, 'error');
    return;
  }
  const tbody = $('order-rows');
  const existing = new Map([...tbody.querySelectorAll('tr')].map((tr) => [tr.dataset.path, tr]));
  const rows = ok.map((entry) => {
    const prev = existing.get(entry.path);
    if (prev && prev.dataset.digest === entry.digest) {
      return prev;
    }
    const include = el('input', { type: 'checkbox', checked: true, 'aria-label': `Order ${entry.name}` });
    const select = filamentSelect(entry.path);
    const qty = el('input', { type: 'number', min: 1, max: 100, value: 1, 'aria-label': `Quantity of ${entry.name}` });
    const out = el('span', { className: 'estimate' }, '');
    const button = el('button', { type: 'button' }, 'Estimate');
    const tr = el('tr', {},
      el('td', {}, include),
      el('td', {}, entry.name),
      el('td', {}, swatchFor(select), select),
      el('td', {}, qty),
      el('td', {}, button, ' ', out));
    tr.dataset.path = entry.path;
    tr.dataset.digest = entry.digest;
    select.addEventListener('change', () => { out.textContent = ''; drawViewer(); });
    qty.addEventListener('change', () => { out.textContent = ''; });
    button.addEventListener('click', () => estimate(entry, select, qty, out, button));
    return tr;
  });
  tbody.replaceChildren(...rows);
  drawViewer();
}

async function estimate(entry, select, qty, out, button) {
  button.disabled = true;
  out.textContent = 'Uploading to Slant 3D and pricing…';
  try {
    const data = await api('/api/slant/estimate', {
      method: 'POST',
      body: { digest: entry.digest, name: entry.name, filamentId: select.value, quantity: Number(qty.value) },
    });
    const e = data.estimate ?? {};
    const m = data.metrics ?? {};
    const parts = [`${money(e.pricePerUnit)} each`, `${money(e.total)} for ${e.quantity ?? qty.value}`];
    if (m.weight != null) {
      parts.push(`${Number(m.weight).toFixed(0)} g`);
    }
    if (m.supportRequired) {
      parts.push('needs supports');
    }
    out.replaceChildren(m.imageURL ? el('img', { src: m.imageURL, alt: 'Slant 3D preview' }) : '', parts.join(' · '));
  } catch (err) {
    out.textContent = err.message;
  } finally {
    button.disabled = false;
  }
}

function setPrintStatus(text, kind = '') {
  const s = $('print-status');
  s.textContent = text;
  s.className = `status ${kind}`;
}

function shippingDetails() {
  const form = new FormData($('ship-form'));
  const v = (k) => String(form.get(k) ?? '').trim();
  return {
    email: v('email'),
    address: { name: v('name'), line1: v('line1'), line2: v('line2'), city: v('city'), state: v('state'), zip: v('zip'), country: v('country').toUpperCase() },
  };
}

function orderItems() {
  return [...$('order-rows').querySelectorAll('tr')]
    .filter((tr) => tr.querySelector('input[type=checkbox]').checked)
    .map((tr) => {
      const entry = state.results.get(tr.dataset.path);
      return {
        digest: entry.digest,
        name: entry.name,
        filamentId: tr.querySelector('select').value,
        quantity: Number(tr.querySelector('input[type=number]').value),
      };
    });
}

async function quote(event) {
  event.preventDefault();
  const items = orderItems();
  if (!items.length) {
    setPrintStatus('Check at least one model to order.', 'error');
    return;
  }
  const customer = shippingDetails();
  localStorage.setItem('scad-print:ship', JSON.stringify(customer));
  const button = $('quote-button');
  button.disabled = true;
  setPrintStatus('Drafting the order with Slant 3D (uploads any new STLs first)…');
  try {
    const { order } = await api('/api/slant/orders', { method: 'POST', body: { customer, items } });
    showOrder(order);
    setPrintStatus('Quote ready. Nothing has been charged yet.', 'ok');
  } catch (err) {
    setPrintStatus(err.message, 'error');
  } finally {
    button.disabled = false;
  }
}

function showOrder(order) {
  state.order = order;
  $('order-box').hidden = false;
  $('order-id').textContent = order.id;
  $('order-status').textContent = order.status ?? '';
  $('order-status').className = `chip ${order.status === 'DRAFT' ? 'pending' : 'ok'}`;
  $('order-printing').textContent = money(order.printingCost);
  $('order-shipping').textContent = money(order.deliveryCost);
  $('order-total').textContent = money(order.total);
  const placed = order.status && order.status !== 'DRAFT';
  $('pay-button').hidden = placed;
  $('pay-button').disabled = !state.config.ordering;
  $('pay-button').title = state.config.ordering ? '' : 'Ordering is disabled until the Worker has an ORDER_PASSCODE secret';
}

function passcodeHeaders() {
  const passcode = $('passcode').value;
  sessionStorage.setItem('scad-print:passcode', passcode);
  return { authorization: `Bearer ${passcode}` };
}

async function pay() {
  if (!state.order) {
    return;
  }
  if (!confirm(`Pay ${money(state.order.total)} and place order ${state.order.id} with Slant 3D?`)) { // pasta:ignore js_no_alert — paying spends real money
    return;
  }
  $('pay-button').disabled = true;
  setPrintStatus('Placing the order…');
  try {
    const { order } = await api(`/api/slant/orders/${state.order.id}/process`, { method: 'POST', headers: passcodeHeaders() });
    showOrder({ ...state.order, ...order, total: order.total || state.order.total });
    setPrintStatus(`Order ${order.id} placed: ${order.status}. Slant 3D prints, packs, and ships it.`, 'ok');
  } catch (err) {
    $('pay-button').disabled = false;
    setPrintStatus(err.message, 'error');
  }
}

async function refreshOrder() {
  if (!state.order) {
    return;
  }
  try {
    const { order } = await api(`/api/slant/orders/${state.order.id}`, { headers: passcodeHeaders() });
    showOrder(order);
    setPrintStatus(order.tracking ? `Tracking: ${JSON.stringify(order.tracking)}` : `Status: ${order.status}`, 'ok');
  } catch (err) {
    setPrintStatus(err.message, 'error');
  }
}

async function cancelOrder() {
  if (!state.order || !confirm(`Cancel order ${state.order.id}? A paid order is refunded.`)) { // pasta:ignore js_no_alert — intentional cancel confirmation
    return;
  }
  try {
    await api(`/api/slant/orders/${state.order.id}`, { method: 'DELETE', headers: passcodeHeaders() });
    showOrder({ ...state.order, status: 'CANCELED' });
    setPrintStatus(`Order ${state.order.id} canceled.`, 'ok');
  } catch (err) {
    setPrintStatus(err.message, 'error');
  }
}

// ---------- wiring ----------

function restoreShipping() {
  try {
    const saved = JSON.parse(localStorage.getItem('scad-print:ship') ?? 'null');
    if (!saved) {
      return;
    }
    const form = $('ship-form');
    form.elements.email.value = saved.email ?? '';
    for (const [k, v] of Object.entries(saved.address ?? {})) {
      if (form.elements[k]) {
        form.elements[k].value = v;
      }
    }
  } catch {
    // Ignore a corrupt saved address.
  }
}

function init() {
  $('editor').value = SAMPLE;
  $('passcode').value = sessionStorage.getItem('scad-print:passcode') ?? '';
  restoreShipping();

  for (const tab of document.querySelectorAll('.tab')) {
    tab.addEventListener('click', () => setTab(tab.dataset.tab));
  }
  $('render-editor').addEventListener('click', renderEditor);
  $('editor').addEventListener('keydown', (e) => {
    if (e.key === 'Enter' && (e.metaKey || e.ctrlKey)) {
      e.preventDefault();
      renderEditor();
    }
    if (e.key === 'Tab' && !e.shiftKey) {
      e.preventDefault();
      document.execCommand('insertText', false, '  ');
    }
  });

  $('file-input').addEventListener('change', (e) => loadUploads(e.target.files));
  $('dir-input').addEventListener('change', (e) => loadUploads(e.target.files));
  const drop = $('drop');
  drop.addEventListener('dragover', (e) => { e.preventDefault(); drop.classList.add('over'); });
  drop.addEventListener('dragleave', () => drop.classList.remove('over'));
  drop.addEventListener('drop', (e) => {
    e.preventDefault();
    drop.classList.remove('over');
    loadUploads(e.dataTransfer.files);
  });
  $('github-form').addEventListener('submit', loadGitHub);

  $('select-all').addEventListener('click', () => $('file-list').querySelectorAll('input').forEach((b) => { b.checked = true; }));
  $('select-none').addEventListener('click', () => $('file-list').querySelectorAll('input').forEach((b) => { b.checked = false; }));
  $('render-project').addEventListener('click', () => renderTargets(selectedTargets()));
  $('show-all').addEventListener('click', () => {
    state.showAll = !state.showAll;
    drawViewer();
  });

  $('ship-form').addEventListener('submit', quote);
  $('pay-button').addEventListener('click', pay);
  $('refresh-order').addEventListener('click', refreshOrder);
  $('cancel-order').addEventListener('click', cancelOrder);
  $('api-link').addEventListener('click', (e) => {
    e.preventDefault();
    $('api').hidden = !$('api').hidden;
  });

  api('/api/config').then((config) => {
    state.config = config;
    $('meta').textContent = `OpenSCAD ${config.openscad} in a Cloudflare Worker${config.slant ? ' · Slant 3D printing' : ''}`;
    drawPrint();
  }).catch(() => {});
}

init();
