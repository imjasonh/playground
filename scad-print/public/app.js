import { fetchGitHubProject, parseGitHubInput } from './lib/github.js';
import { projectFromUploads } from './lib/project.js';
import { subsetFor, validateProject } from './lib/scad.js';
import { Viewer, dimensions, parseStl } from './viewer.js';

const SAMPLE = `// Edit me, then press Render.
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
  config: { slant: false, payments: false },
  filaments: null,
  order: null,
  // Counts edits to the order form, so a quote that comes back after one
  // is marked stale.
  edits: 0,
  // Proves to the Worker that this tab asked for the quote.
  orderToken: null,
};

// Counts calls to renderTargets, so only the newest one re-enables the
// render buttons.
let renderGeneration = 0;

let viewer = null;
function getViewer() {
  if (!viewer) {
    viewer = new Viewer($('viewer'));
    // OrbitControls takes every touch; let vertical swipes scroll the page.
    viewer.renderer.domElement.style.touchAction = 'pan-y';
  }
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
    throw Object.assign(new Error(data.error || `HTTP ${resp.status}`), {
      status: resp.status,
      retryAfter: retryAfterSeconds(resp.headers.get('retry-after')),
    });
  }
  return data;
}

// Seconds to wait from a Retry-After header, which holds either seconds or
// an HTTP date; null when it's missing or unreadable.
function retryAfterSeconds(header) {
  if (!header) {
    return null;
  }
  const seconds = /^\d+$/.test(header.trim()) ? Number(header) : (Date.parse(header) - Date.now()) / 1000;
  return Number.isFinite(seconds) ? Math.max(1, Math.ceil(seconds)) : null;
}

const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

const money = (n) => (Number.isFinite(Number(n)) ? `$${Number(n).toFixed(2)}` : '—');
const mm = (d) => `${d.x.toFixed(1)} × ${d.y.toFixed(1)} × ${d.z.toFixed(1)} mm`;
const kb = (n) => (n > 1 << 20 ? `${(n / (1 << 20)).toFixed(1)} MB` : `${Math.max(1, Math.round(n / 1024))} KB`);

// ---------- step 1: sources ----------

// Selection follows focus; focusgroup (or its polyfill) moves focus with the
// arrow keys and lands on the selected tab when focus enters the list.
function setTab(name) {
  for (const tab of document.querySelectorAll('[role="tab"]')) {
    const on = tab.dataset.tab === name;
    tab.ariaSelected = String(on);
    tab.toggleAttribute('focusgroupstart', on);
  }
  for (const panel of document.querySelectorAll('[role="tabpanel"]')) {
    panel.hidden = panel.dataset.panel === name ? false : 'until-found';
  }
}

async function polyfillFocusgroup() {
  if (Object.hasOwn(HTMLElement.prototype, 'focusGroup')) {
    return;
  }
  const { polyfill } = await import('./vendor/focusgroup-polyfill.min.js');
  polyfill();
}

function setProject(project, { showList }) {
  state.project = project;
  state.results.clear();
  state.current = null;
  state.showAll = false;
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
  const project = state.project;
  const generation = ++renderGeneration;
  for (const path of paths) {
    state.results.set(path, { path, name: path.split('/').pop().replace(/\.scad$/i, '.stl'), status: 'pending' });
  }
  drawResults();
  const buttons = [$('render-editor'), $('render-project')];
  buttons.forEach((b) => { b.disabled = true; });
  try {
    for (const path of paths) {
      if (state.project !== project) {
        return;
      }
      const files = subsetFor(project.files, path);
      let result;
      try {
        result = await requestRender(project, path, files);
      } catch (err) {
        result = { path, status: 'error', log: err.message };
      }
      if (result === null) {
        return;
      }
      const entry = { ...state.results.get(path), ...result };
      if (entry.status === 'ok') {
        try {
          const resp = await fetch(entry.url);
          if (!resp.ok) {
            throw new Error(`HTTP ${resp.status}`);
          }
          entry.geometry = parseStl(await resp.arrayBuffer());
          entry.dims = dimensions(entry.geometry);
        } catch (err) {
          Object.assign(entry, { status: 'error', url: null, log: `Couldn’t download the STL: ${err.message}` });
        }
      }
      if (state.project !== project) {
        return;
      }
      state.results.set(path, entry);
      if (entry.status === 'ok' && (!state.current || !state.results.get(state.current)?.geometry)) {
        state.current = path;
      }
      drawResults();
      drawViewer();
    }
  } finally {
    // A project loaded mid-render stops this loop without starting another
    // render, so the buttons come back on here.
    if (generation === renderGeneration) {
      buttons.forEach((b) => { b.disabled = false; });
    }
  }
  drawPrint();
}

// The Worker allows 30 renders a minute, and a project renders one request
// per file, so a big project waits out the limit, counting down in the
// model's row. Returns null when another project replaces this one.
async function requestRender(project, path, files) {
  let backoff = 10;
  for (let attempt = 0; ; attempt++) {
    try {
      const data = await api('/api/render', { method: 'POST', body: { files, main: path } });
      return data.results[0];
    } catch (err) {
      if (err.status !== 429 || attempt >= 5) {
        throw err;
      }
      const wait = err.retryAfter ?? backoff;
      backoff = Math.min(backoff * 2, 60);
      for (let left = wait; left > 0; left--) {
        if (state.project !== project) {
          return null;
        }
        state.results.set(path, { ...state.results.get(path), status: 'waiting', wait: left });
        drawResults();
        await sleep(1000);
      }
      if (state.project !== project) {
        return null;
      }
      state.results.set(path, { ...state.results.get(path), status: 'pending', wait: null });
      drawResults();
    }
  }
}

function statusWord(entry) {
  if (entry.status === 'ok' && entry.warnings?.length) {
    return el('span', { className: 'state empty' }, 'Incomplete');
  }
  if (entry.status === 'waiting') {
    return el('span', { className: 'state pending' }, 'Waiting');
  }
  const label = { pending: 'Rendering…', empty: 'No geometry', error: 'Failed' }[entry.status];
  return label ? el('span', { className: `state ${entry.status}` }, label) : null;
}

function selectModel(path) {
  state.current = path;
  state.showAll = false;
  drawResults();
  drawViewer();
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
    if (entry.status === 'ok') {
      meta.push(entry.cached ? 'from cache' : `rendered in ${(entry.ms / 1000).toFixed(1)} s`);
    }
    if (entry.dims && Math.max(entry.dims.x, entry.dims.y, entry.dims.z) > 220) {
      meta.push('larger than Slant 3D’s 220 mm build volume');
    }
    if (entry.status === 'waiting') {
      meta.push(`too many renders this minute; trying again in ${entry.wait} s`);
    }
    if (entry.status === 'empty') {
      meta.push('nothing at the top level, so probably a library of modules');
    }
    if (entry.warnings?.length) {
      meta.push(`${entry.warnings.length === 1 ? 'a part is' : `${entry.warnings.length} parts are`} missing; see the log`);
    }
    const selected = state.current === entry.path && !state.showAll && state.results.size > 1;
    const name = el('button', { type: 'button', className: 'result-name', disabled: !entry.geometry, 'aria-pressed': String(selected) }, entry.path);
    name.addEventListener('click', () => selectModel(entry.path));
    const details = [];
    if (entry.digest) {
      details.push(el('p', {}, 'Cache key (sha256 of the source): ', el('code', {}, entry.digest)));
    }
    if (entry.log) {
      details.push(el('pre', {}, entry.log));
    }
    return el('li', { className: `result${selected ? ' selected' : ''}` },
      el('div', {}, name, ' ', statusWord(entry)),
      meta.length ? el('p', { className: 'result-meta' }, meta.join(' · ')) : null,
      details.length ? el('details', { open: entry.status === 'error' || Boolean(entry.warnings?.length) }, el('summary', {}, entry.log ? 'OpenSCAD log' : 'Details'), ...details) : null,
      entry.status === 'ok'
        ? el('a', { className: 'button-link result-download', href: `${entry.url}?download&name=${encodeURIComponent(entry.name)}`, download: entry.name, 'aria-label': `Download ${entry.name}` }, 'Download STL')
        : null,
    );
  });
  $('results').replaceChildren(...items);
}

function modelColor(path) {
  const row = document.querySelector(`tr[data-path="${CSS.escape(path)}"] select`);
  const hex = row?.selectedOptions[0]?.dataset.hex;
  const color = hex ? Number.parseInt(hex.slice(1), 16) : 0xd9662e;
  const luma = 0.2126 * (color >> 16) + 0.7152 * ((color >> 8) & 0xff) + 0.0722 * (color & 0xff);
  // Black filament would vanish against the dark-mode viewer.
  return luma < 64 && matchMedia('(prefers-color-scheme: dark)').matches ? 0x6b6e75 : color;
}

function drawViewer() {
  const ready = [...state.results.values()].filter((e) => e.geometry);
  if (!ready.length) {
    return;
  }
  const shown = state.showAll ? ready : ready.filter((e) => e.path === state.current);
  $('viewer-empty').hidden = true;
  getViewer().show(shown.map((e) => ({ geometry: e.geometry, color: modelColor(e.path) })));
  $('viewer-label').textContent = `${state.showAll ? `All ${ready.length} models. ` : ''}Drag to orbit; scroll to zoom.`;
  $('show-all').hidden = ready.length < 2;
  $('show-all').textContent = state.showAll ? 'Show one' : 'Show all';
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

function filamentName(id) {
  return state.filaments?.find((f) => f.id === id)?.name ?? id;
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
  if (!state.config.slant) {
    return;
  }
  if (ok.length === 0) {
    if ($('order-rows').childElementCount) {
      $('order-rows').replaceChildren();
      markQuoteStale();
    }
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
  let changed = existing.size !== ok.length;
  const rows = ok.map((entry) => {
    const prev = existing.get(entry.path);
    if (prev && prev.dataset.digest === entry.digest) {
      return prev;
    }
    changed = true;
    // A re-rendered model keeps the choices made for it.
    const include = el('input', { type: 'checkbox', checked: prev?.querySelector('input[type=checkbox]').checked ?? true, 'aria-label': `Order ${entry.name}` });
    const select = filamentSelect(entry.path);
    if (prev) {
      select.value = prev.querySelector('select').value;
    }
    const qty = el('input', { type: 'number', min: 1, max: 100, value: prev?.querySelector('input[type=number]').value ?? 1, 'aria-label': `Quantity of ${entry.name}` });
    const out = el('span', { className: 'estimate' }, '');
    const button = el('button', { type: 'button', 'aria-label': `Get a price for ${entry.name}` }, 'Get price');
    const tr = el('tr', {},
      el('td', {}, include),
      el('td', {}, entry.name),
      el('td', {}, el('span', { className: 'filament' }, swatchFor(select), select)),
      el('td', {}, qty),
      el('td', {}, el('span', { className: 'price' }, button, out)));
    tr.dataset.path = entry.path;
    tr.dataset.digest = entry.digest;
    select.addEventListener('change', () => { out.textContent = ''; drawViewer(); });
    qty.addEventListener('change', () => { out.textContent = ''; });
    button.addEventListener('click', () => estimate(entry, select, qty, out, button));
    return tr;
  });
  tbody.replaceChildren(...rows);
  if (changed) {
    markQuoteStale();
  }
  drawViewer();
}

async function estimate(entry, select, qty, out, button) {
  button.disabled = true;
  out.textContent = 'Sending the STL to Slant 3D…';
  try {
    const data = await api('/api/slant/estimate', {
      method: 'POST',
      body: { digest: entry.digest, name: entry.name, filamentId: select.value, quantity: Number(qty.value) },
    });
    const e = data.estimate ?? {};
    const m = data.metrics ?? {};
    const parts = [`${money(e.total)} for ${e.quantity ?? qty.value}`];
    if (m.weight != null) {
      parts.push(`${Number(m.weight).toFixed(0)} g each`);
    }
    if (m.supportRequired) {
      parts.push('needs supports');
    }
    out.replaceChildren(
      m.imageURL ? el('img', { src: m.imageURL, alt: `Slant 3D’s preview of ${entry.name}` }) : '',
      el('strong', {}, `${money(e.pricePerUnit)} each`), ` · ${parts.join(' · ')}`);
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

// Any change to the models, filaments, or address makes a quote stale,
// including one that is still on its way.
function markQuoteStale() {
  state.edits++;
  if (state.order?.status !== 'quoted' || $('order-box').classList.contains('stale')) {
    return;
  }
  $('order-box').classList.add('stale');
  $('pay-button').disabled = true;
  setReceiptStatus('Your order changed. Update the quote to pay.');
}

function setReceiptStatus(text, kind = '') {
  const s = $('receipt-status');
  s.textContent = text;
  s.className = `status ${kind}`;
}

async function quote(event) {
  event.preventDefault();
  const items = orderItems();
  if (!items.length) {
    setPrintStatus('Select at least one model to print.', 'error');
    return;
  }
  const customer = shippingDetails();
  localStorage.setItem('scad-print:ship', JSON.stringify(customer));
  const button = $('quote-button');
  button.disabled = true;
  setPrintStatus('Getting a quote from Slant 3D. New models are uploaded first, which takes a little while.');
  const edits = state.edits;
  try {
    const { order, token } = await api('/api/slant/orders', { method: 'POST', body: { customer, items } });
    state.orderToken = token;
    showOrder(order);
    setPrintStatus('');
    if (state.edits !== edits) {
      // The quote is for what the form held when it was sent.
      markQuoteStale();
    } else {
      setReceiptStatus(state.config.payments ? 'Quote ready. You haven’t been charged.' : 'Paying is turned off on this site.', state.config.payments ? 'ok' : '');
    }
    button.textContent = 'Update quote';
    button.classList.remove('primary');
    $('receipt-heading').focus({ preventScroll: true });
    $('order-box').scrollIntoView({ block: 'nearest', behavior: 'smooth' });
  } catch (err) {
    setPrintStatus(err.message, 'error');
  } finally {
    button.disabled = false;
  }
}

// `confirming` isn't a server status: it's a quote whose checkout came back
// paid before Stripe's webhook reached the Worker.
const ORDER_STATES = {
  quoted: ['Your quote', '', ''],
  confirming: ['Your order', 'Payment received. Waiting for Stripe to confirm it…', ''],
  placing: ['Your order', 'Payment received. Placing the order with Slant 3D…', ''],
  placed: ['Your order', 'Paid and placed with Slant 3D.', 'ok'],
  refunding: ['Your order', 'The order couldn’t be placed, so your payment is being refunded.', 'error'],
  refunded: ['Your order', 'Refunded. The order couldn’t be placed.', 'error'],
};

// What a placed order's Slant 3D status means for the buyer.
const SHIPPING_STATES = {
  PAID: ['Paid and placed. Slant 3D will start printing it soon.', 'ok'],
  QUEUED: ['Paid and placed. It’s in Slant 3D’s print queue.', 'ok'],
  PRINTING: ['Slant 3D is printing it.', 'ok'],
  ITEMS_ON_SHELF: ['Printed. Waiting to be finished and packed.', 'ok'],
  POST_PROCESSING: ['Printed. Slant 3D is finishing the parts.', 'ok'],
  COMPLETED: ['Printed. Slant 3D is getting it ready to ship.', 'ok'],
  IN_REVIEW: ['Slant 3D is reviewing the order before printing it.', ''],
  AWAITING_SHIPMENT: ['Printed and packed. Waiting for the carrier to pick it up.', 'ok'],
  SHIPPED: ['Shipped.', 'ok'],
  DELIVERED: ['Delivered.', 'ok'],
  CANCELED: ['Slant 3D canceled the order. Open an issue below to get your money back.', 'error'],
  PAYMENT_ERROR: ['Slant 3D had a problem charging for the order. Open an issue below if it doesn’t print.', 'error'],
};

function trackingDetails(tracking) {
  if (!tracking) {
    return [];
  }
  if (typeof tracking === 'string') {
    return [`Tracking number ${tracking}.`];
  }
  const number = tracking.trackingNumber;
  let url = null;
  try {
    url = /^https?:$/.test(new URL(tracking.trackingUrl).protocol) ? tracking.trackingUrl : null;
  } catch {
    // Not a URL, so no link.
  }
  if (!number && !url) {
    return [];
  }
  const carrier = tracking.carrier ? ` (${tracking.carrier})` : '';
  const label = number ? `Tracking number ${number}` : 'Track the package';
  return [url ? el('a', { href: url }, label) : label, `${carrier}.`];
}

function showOrder(order, { shipping } = {}) {
  state.order = order;
  $('print-card').hidden = false;
  $('order-box').hidden = false;
  $('order-box').classList.remove('stale');
  let [heading, text, kind] = ORDER_STATES[order.status] ?? ['Your order', `Status: ${order.status}`, ''];
  if (order.status === 'placed' && typeof shipping?.status === 'string') {
    [text, kind] = SHIPPING_STATES[shipping.status]
      ?? [`Paid and placed. Slant 3D says it’s ${shipping.status.toLowerCase().replaceAll('_', ' ')}.`, 'ok'];
  }
  $('receipt-heading').textContent = heading;
  const details = [text, order.error].filter(Boolean);
  if (shipping?.arriveBy) {
    details.push(`Arrives by ${new Date(shipping.arriveBy).toLocaleDateString()}.`);
  }
  const tracking = trackingDetails(shipping?.tracking);
  if (tracking.length) {
    details.push(el('span', {}, ...tracking));
  }
  $('order-state').replaceChildren(...details.flatMap((d, i) => (i ? [' ', d] : [d])));
  $('order-state').className = `order-state ${kind}`;

  $('order-items').replaceChildren(...(order.items ?? []).map((i) => {
    const dims = [...state.results.values()].find((e) => e.name === i.name)?.dims;
    return el('li', {},
      el('span', { className: 'item-name' }, i.name),
      el('span', { className: 'item-qty' }, `× ${i.quantity}`),
      el('span', { className: 'item-detail' }, [filamentName(i.filamentId), dims ? mm(dims) : ''].filter(Boolean).join(' · ')));
  }));
  $('order-printing').textContent = money(order.printingCost);
  $('order-shipping').textContent = money(order.deliveryCost);
  $('fee-row').hidden = order.serviceFee === null;
  $('order-fee').textContent = money(order.serviceFee);
  $('order-total').textContent = money(order.total ?? order.slantTotal);

  const to = order.shipTo ?? {};
  const cityLine = [to.city, [to.state, to.zip].filter(Boolean).join(' ')].filter(Boolean).join(', ');
  $('order-ship').replaceChildren(...[to.name, to.line1, to.line2, cityLine, to.country, to.email]
    .filter(Boolean).flatMap((line, i) => (i ? [el('br'), line] : [line])));

  const open = order.status === 'quoted';
  $('order-ref-label').textContent = open ? 'Quote' : 'Order';
  $('order-id').textContent = order.id;
  $('pay-button').hidden = !open;
  $('pay-hint').hidden = !open;
  $('pay-button').disabled = !state.config.payments || order.total === null;
  $('pay-button').textContent = order.total === null ? 'Pay with Stripe' : `Pay ${money(order.total)} with Stripe`;
  $('order-links').hidden = open;
}

async function pay() {
  if (!state.order || $('order-box').classList.contains('stale')) {
    return;
  }
  $('pay-button').disabled = true;
  setReceiptStatus('Opening Stripe checkout…');
  try {
    const { url } = await api(`/api/orders/${state.order.id}/checkout`, { method: 'POST', body: { token: state.orderToken } });
    const filaments = Object.fromEntries((state.order.items ?? []).map((i) => [i.filamentId, filamentName(i.filamentId)]));
    sessionStorage.setItem(`scad-print:order:${state.order.id}`, JSON.stringify({ order: state.order, token: state.orderToken, filaments }));
    location.assign(url);
  } catch (err) {
    $('pay-button').disabled = false;
    setReceiptStatus(err.message, 'error');
  }
}

// After Stripe sends the buyer back: show the saved quote, then follow the
// order until the webhook has placed or refunded it.
async function resumeCheckout(params) {
  const id = params.get('order');
  if (!/^SLANT_[A-Za-z0-9]+$/.test(id ?? '')) {
    return;
  }
  document.body.classList.add('returning');
  $('print-card').hidden = false;
  const saved = JSON.parse(sessionStorage.getItem(`scad-print:order:${id}`) ?? 'null');
  state.filaments = Object.entries(saved?.filaments ?? {}).map(([fid, name]) => ({ id: fid, name }));
  state.orderToken = saved?.token ?? null;
  const session = params.get('session');
  if (!session) {
    $('print-heading').textContent = 'Payment canceled';
    if (saved) {
      showOrder(saved.order);
      setReceiptStatus('Nothing was charged. Your quote is still open.');
    } else {
      setPrintStatus('This quote isn’t available in this tab. Start a new order to get another.');
    }
    $('order-links').hidden = false;
    return;
  }
  $('print-heading').textContent = 'Thanks for your order';
  if (saved) {
    showOrder({ ...saved.order, status: 'confirming' });
  }
  const every = 1500;
  let delay = every;
  for (let attempt = 0; attempt < 40; attempt++) {
    try {
      const body = await api(`/api/orders/${id}?session=${encodeURIComponent(session)}`);
      setPrintStatus('');
      delay = every;
      // Stripe sent the buyer back, so the quote is paid even before the
      // webhook says so.
      const order = body.order.status === 'quoted' ? { ...body.order, status: 'confirming' } : body.order;
      showOrder(order, body);
      if (order.status === 'placed' || order.status === 'refunded') {
        setReceiptStatus(order.status === 'placed' ? 'Keep this page’s link to check on the order later.' : 'Stripe is returning the payment to your card.');
        return;
      }
    } catch (err) {
      if (err.status >= 400 && err.status < 500 && err.status !== 408 && err.status !== 429) {
        setPrintStatus(err.message, 'error');
        return;
      }
      delay = Math.min(delay * 2, 30_000);
      setPrintStatus(`Couldn’t check on the order: ${err.message}. Trying again in ${Math.round(delay / 1000)} s.`, 'error');
    }
    await sleep(delay);
  }
  setReceiptStatus('Still waiting for the payment to go through. Reload this page to check again.');
}

async function copyOrderLink() {
  try {
    await navigator.clipboard.writeText(location.href);
    setReceiptStatus('Copied the link to this order.', 'ok');
  } catch {
    setReceiptStatus(`Copy this link to check on the order later: ${location.href}`);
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
  restoreShipping();
  polyfillFocusgroup().catch((err) => console.error('focusgroup polyfill', err));

  for (const tab of document.querySelectorAll('[role="tab"]')) {
    tab.addEventListener('click', () => setTab(tab.dataset.tab));
    tab.addEventListener('focus', () => setTab(tab.dataset.tab));
  }
  for (const panel of document.querySelectorAll('[role="tabpanel"]')) {
    panel.addEventListener('beforematch', () => setTab(panel.dataset.panel));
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

  $('choose-files').addEventListener('click', () => $('file-input').click());
  $('choose-folder').addEventListener('click', () => $('dir-input').click());
  $('file-input').addEventListener('change', (e) => loadUploads(e.target.files));
  $('dir-input').addEventListener('change', (e) => loadUploads(e.target.files));
  const drop = $('drop');
  drop.addEventListener('dragover', (e) => { e.preventDefault(); drop.classList.add('over'); });
  drop.addEventListener('dragleave', (e) => {
    if (!drop.contains(e.relatedTarget)) {
      drop.classList.remove('over');
    }
  });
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
  $('copy-link').addEventListener('click', copyOrderLink);
  $('order-rows').addEventListener('change', markQuoteStale);
  $('order-rows').addEventListener('input', markQuoteStale);
  $('ship-form').addEventListener('input', markQuoteStale);
  const country = $('ship-form').elements.country;
  const stateRequired = () => { $('ship-form').elements.state.required = country.value.trim().toUpperCase() === 'US'; };
  country.addEventListener('input', stateRequired);
  stateRequired();

  start();
}

// A paid order's page doesn't need the config, so it shows even when the
// config can't be loaded.
async function start() {
  try {
    state.config = await api('/api/config');
    $('meta').textContent = `OpenSCAD ${state.config.openscad}`;
  } catch (err) {
    console.error('config', err);
  }
  const params = new URLSearchParams(location.search);
  if (params.has('order')) {
    resumeCheckout(params);
  } else {
    renderEditor();
  }
}

init();
