// HTTP API for scad-print. index.js wires in the real OpenSCAD renderer;
// tests pass their own.
//
//   POST /api/stl                      raw .scad body -> binary STL
//   POST /api/render                   project (JSON, zip, multipart, or GitHub) -> STL links
//   GET  /stl/<digest>.stl             download a rendered STL from R2
//   GET  /api/config                   which optional features are configured
//   GET  /api/slant/filaments          Slant 3D filaments in stock
//   POST /api/slant/estimate           upload an STL to Slant 3D and price it
//   POST /api/slant/orders             draft an order: prints + shipping, no charge
//   POST /api/orders/<id>/checkout     a Stripe Checkout page for a drafted order
//   GET  /api/orders/<id>?session=<cs> an order's status, for whoever paid for it
//   POST /api/stripe/webhook           Stripe says a checkout was paid: place the order

import { fetchGitHubProject, parseGitHubInput } from '../public/lib/github.js';
import { projectFromUploads } from '../public/lib/project.js';
import { basename, normalizePath, pickTargets, projectDigest, subsetFor, validateProject } from '../public/lib/scad.js';
import { missingParts } from './render.js';
import { SLANT_API, Slant, SlantError, summarizeOrder } from './slant.js';
import { STRIPE_API, Stripe, StripeError, chargeFor, timingSafeEqual, verifyWebhook } from './stripe.js';

const MAX_BODY_BYTES = 10 << 20;
const MAX_LOG_CHARS = 8000;
// R2 custom metadata holds at most 2 KB in all, counted in UTF-8 bytes.
const MAX_WARNING_BYTES = 1500;
const MAX_NAME_BYTES = 200;
const utf8 = new TextEncoder();
// Each render can take seconds of CPU and most of an isolate's memory.
const MAX_TARGETS = 20;
const DIGEST_RE = /^[0-9a-f]{64}$/;
const ORDER_RE = /^SLANT_[A-Za-z0-9]+$/;
// A checkout that started placing an order and has been silent this long
// crashed; a retried webhook takes over.
const STALE_PLACING_MS = 5 * 60 * 1000;
// Stripe Checkout sessions must last at least 30 minutes.
const CHECKOUT_TTL_S = 45 * 60;
const MIN_CHECKOUT_TTL_S = 31 * 60;
// A paid order that Slant 3D still lists as a draft after this long is
// refunded.
const GIVE_UP_PLACING_MS = 24 * 60 * 60 * 1000;
// A claim older than this may have been taken over, so its holder doesn't
// start processing the order. Slant 3D and Stripe calls time out well
// within STALE_PLACING_MS.
const PROCESS_DEADLINE_MS = 60 * 1000;
// Once an attempt may have reached Slant 3D, a 404 for the order is retried
// this long before the payment is refunded.
const GONE_GRACE_MS = 60 * 60 * 1000;
// Slant 3D order states that mean it took the order, and those that mean it
// won't print. Any other state is retried. Its documentation lists DRAFT,
// SUBMITTED, PRINTING, SHIPPED, and CANCELLED (which covers refunded
// orders); an earlier version of its OpenAPI spec listed the rest.
const ACCEPTED = new Set([
  'SUBMITTED', 'PRINTING', 'SHIPPED',
  'PAID', 'QUEUED', 'ITEMS_ON_SHELF', 'POST_PROCESSING', 'COMPLETED',
  'IN_REVIEW', 'AWAITING_SHIPMENT', 'DELIVERED',
]);
const REFUSED = new Set(['CANCELLED', 'CANCELED', 'PAYMENT_ERROR']);
// Slant 3D errors that say "not now" rather than "no".
const RETRYABLE = new Set([408, 409, 425, 429]);

export class HttpError extends Error {
  constructor(status, message) {
    super(message);
    this.status = status;
  }
}

function json(body, status = 200, headers = {}) {
  return new Response(JSON.stringify(body), {
    status,
    headers: { 'content-type': 'application/json; charset=utf-8', ...headers },
  });
}

function trimLog(log) {
  return log.length > MAX_LOG_CHARS ? `…${log.slice(-MAX_LOG_CHARS)}` : log;
}

// `text` cut to at most `max` UTF-8 bytes, on a character boundary.
function truncateBytes(text, max) {
  let out = '';
  let size = 0;
  for (const ch of text) {
    size += utf8.encode(ch).length;
    if (size > max) {
      break;
    }
    out += ch;
  }
  return out;
}

function stlName(path) {
  return basename(path).replace(/\.scad$/i, '.stl');
}

// A file name that is safe inside a quoted content-disposition header.
function safeFileName(name) {
  return name.replace(/[^\w.-]/g, '_');
}

// The request body, counted as it streams in: content-length can be absent
// or wrong.
async function readBody(request) {
  const tooBig = () => new HttpError(413, `request body larger than ${MAX_BODY_BYTES} bytes`);
  if (Number(request.headers.get('content-length') ?? 0) > MAX_BODY_BYTES) {
    throw tooBig();
  }
  if (!request.body) {
    return new Uint8Array();
  }
  const chunks = [];
  let total = 0;
  const reader = request.body.getReader();
  for (;;) {
    const { done, value } = await reader.read();
    if (done) {
      break;
    }
    total += value.byteLength;
    if (total > MAX_BODY_BYTES) {
      await reader.cancel();
      throw tooBig();
    }
    chunks.push(value);
  }
  const out = new Uint8Array(total);
  let at = 0;
  for (const chunk of chunks) {
    out.set(chunk, at);
    at += chunk.byteLength;
  }
  return out;
}

async function readText(request) {
  return new TextDecoder().decode(await readBody(request));
}

// A JSON object body.
async function readJson(request) {
  const text = await readText(request);
  let body;
  try {
    body = JSON.parse(text);
  } catch {
    throw new HttpError(400, 'body must be JSON');
  }
  if (typeof body !== 'object' || body === null || Array.isArray(body)) {
    throw new HttpError(400, 'body must be a JSON object');
  }
  return body;
}

// A project from any of the request shapes /api/render accepts. The
// project code throws plain Errors for input it rejects, which become 400s.
async function projectFromRequest(request, env, fetchFn) {
  try {
    return await readProject(request, env, fetchFn);
  } catch (err) {
    if (err instanceof HttpError || !(err instanceof Error) || err instanceof TypeError || err instanceof RangeError || err instanceof ReferenceError) {
      throw err;
    }
    throw new HttpError(400, err.message);
  }
}

async function readProject(request, env, fetchFn) {
  const type = (request.headers.get('content-type') ?? '').split(';')[0].trim().toLowerCase();
  const url = new URL(request.url);

  if (type === 'application/zip' || type === 'application/x-zip-compressed') {
    return projectFromUploads([new File([await readBody(request)], 'upload.zip')]);
  }
  if (type === 'multipart/form-data') {
    const form = await new Response(await readBody(request), { headers: { 'content-type': request.headers.get('content-type') } }).formData();
    const uploads = [...form.values()].filter((v) => typeof v === 'object' && 'arrayBuffer' in v);
    return projectFromUploads(uploads);
  }
  if (type === 'application/json') {
    const body = await readJson(request);
    if (body.github) {
      const parsed = parseGitHubInput(String(body.github));
      const project = await fetchGitHubProject({
        ...parsed,
        ref: body.ref == null ? parsed.ref : String(body.ref),
        path: body.path == null ? parsed.path : String(body.path),
        token: env.GITHUB_TOKEN ?? '',
        fetchFn,
      });
      return project;
    }
    const files = validateProject(body.files);
    let targets;
    if (typeof body.main === 'string') {
      targets = [normalizePath(body.main) ?? body.main];
    } else if (Array.isArray(body.targets)) {
      targets = body.targets.map((t) => normalizePath(String(t)) ?? String(t));
    } else {
      targets = pickTargets(files);
    }
    for (const t of targets) {
      if (!Object.hasOwn(files, t)) {
        throw new HttpError(400, `target ${t} is not one of the files`);
      }
    }
    return { files, targets };
  }
  const name = url.searchParams.get('name') || 'model.scad';
  const files = validateProject({ [name.endsWith('.scad') ? name : `${name}.scad`]: await readText(request) });
  return { files, targets: Object.keys(files) };
}

// The rate-limit key for a client address. An IPv6 client usually holds a
// whole /64, so the key is that prefix.
export function addressKey(ip) {
  if (!ip.includes(':')) {
    return ip;
  }
  const [head, tail = ''] = ip.split('::');
  const left = head ? head.split(':') : [];
  const right = ip.includes('::') && tail ? tail.split(':') : [];
  const groups = ip.includes('::') ? [...left, ...Array.from({ length: 8 - left.length - right.length }, () => '0'), ...right] : left;
  return `${groups.slice(0, 4).map((g) => g.toLowerCase().replace(/^0+(?=.)/, '')).join(':')}::/64`;
}

export function createApp({ render, openscadVersion, fetchFn = (...args) => fetch(...args), slantOptions = {} }) {
  async function renderTarget(env, files, main) {
    const project = subsetFor(files, main);
    const digest = await projectDigest(project, main);
    const key = `stl/${digest}.stl`;
    const base = { path: main, name: stlName(main), digest, url: `/stl/${digest}.stl` };

    const existing = await env.STL.head(key);
    if (existing) {
      const warnings = existing.customMetadata?.warnings ?? '';
      return { ...base, status: 'ok', cached: true, size: existing.size, log: warnings, warnings: warnings ? warnings.split('\n') : [] };
    }
    const result = await renderOneAtATime({ files: project, main });
    if (result.status !== 'ok') {
      return { ...base, url: null, status: result.status, cached: false, size: 0, log: trimLog(result.log), warnings: [], ms: result.ms };
    }
    const warnings = missingParts(result.log);
    let kept = '';
    for (const line of warnings) {
      const next = kept ? `${kept}\n${line}` : line;
      if (utf8.encode(next).length > MAX_WARNING_BYTES) {
        break;
      }
      kept = next;
    }
    await env.STL.put(key, result.stl, {
      httpMetadata: { contentType: 'model/stl' },
      customMetadata: { name: truncateBytes(base.name, MAX_NAME_BYTES), openscad: openscadVersion, renderMs: String(result.ms), warnings: kept },
    });
    return { ...base, status: 'ok', cached: false, size: result.stl.length, log: trimLog(result.log), warnings, ms: result.ms };
  }

  // Renders wait their turn: two at once could need more memory than an
  // isolate has.
  let queue = Promise.resolve();
  function renderOneAtATime(job) {
    const run = queue.then(() => render(job));
    queue = run.catch(() => {});
    return run;
  }

  async function handleRender(request, env) {
    const project = await projectFromRequest(request, env, fetchFn);
    if (project.targets.length > MAX_TARGETS) {
      throw new HttpError(400, `this project has ${project.targets.length} models; render at most ${MAX_TARGETS} at a time`);
    }
    const results = [];
    for (const main of project.targets) {
      results.push(await renderTarget(env, project.files, main));
    }
    return json({ source: project.source ?? null, targets: project.targets, skipped: project.skipped ?? [], results });
  }

  async function handleStl(request, env) {
    const project = await projectFromRequest(request, env, fetchFn);
    if (project.targets.length !== 1) {
      throw new HttpError(400, `/api/stl renders one file; this project has ${project.targets.length} targets (use /api/render)`);
    }
    const result = await renderTarget(env, project.files, project.targets[0]);
    if (result.status !== 'ok') {
      return new Response(result.log || result.status, {
        status: 422,
        headers: { 'content-type': 'text/plain; charset=utf-8', 'x-scad-status': result.status },
      });
    }
    const obj = await env.STL.get(`stl/${result.digest}.stl`);
    return new Response(obj.body, {
      headers: {
        'content-type': 'model/stl',
        'content-disposition': `attachment; filename="${safeFileName(result.name)}"`,
        'x-scad-digest': result.digest,
        'x-cache': result.cached ? 'HIT' : 'MISS',
        'x-scad-warnings': String(result.warnings.length),
      },
    });
  }

  async function handleDownload(request, env, digest) {
    const obj = await env.STL.get(`stl/${digest}.stl`);
    if (!obj) {
      throw new HttpError(404, 'no STL with that digest; render it first');
    }
    const url = new URL(request.url);
    const name = safeFileName(url.searchParams.get('name') || obj.customMetadata?.name || `${digest.slice(0, 12)}.stl`);
    const headers = {
      'content-type': 'model/stl',
      'content-length': String(obj.size),
      'cache-control': 'public, max-age=31536000, immutable',
      etag: obj.httpEtag,
    };
    if (url.searchParams.has('download')) {
      headers['content-disposition'] = `attachment; filename="${name}"`;
    }
    return new Response(obj.body, { headers });
  }

  function slantFor(env) {
    return new Slant({
      apiKey: env.SLANT_API_KEY,
      platformId: env.SLANT_PLATFORM_ID ?? '',
      base: env.SLANT_API_BASE || SLANT_API,
      fetchFn,
      ...slantOptions,
    });
  }

  // The Slant file for an STL, uploading it the first time. Slant allows 100
  // uploads a day per platform, so the file id is remembered in R2.
  // `uploaded` says whether this call uploaded it.
  async function slantFileId(env, slant, digest, name, { fresh = false } = {}) {
    if (!DIGEST_RE.test(digest ?? '')) {
      throw new HttpError(400, 'digest must be a sha256 hex string');
    }
    const platformId = await slant.platformId();
    const recKey = `slant/${digest}.json`;
    const rec = fresh ? null : await env.STL.get(recKey);
    if (rec) {
      const saved = await rec.json();
      if (saved.platformId === platformId) {
        return { fileId: saved.fileId, uploaded: false };
      }
    }
    const obj = await env.STL.get(`stl/${digest}.stl`);
    if (!obj) {
      throw new HttpError(404, 'no STL with that digest; render it first');
    }
    const safe = String(name || 'model.stl').replace(/[^\w.-]/g, '_').replace(/\.stl$/i, '').slice(0, 80);
    const file = await slant.uploadStl({ name: `${safe}-${digest.slice(0, 12)}.stl`, bytes: await obj.arrayBuffer() });
    await env.STL.put(recKey, JSON.stringify({ fileId: file.publicFileServiceId, platformId, name: safe, uploadedAt: new Date().toISOString() }), {
      httpMetadata: { contentType: 'application/json' },
    });
    return { fileId: file.publicFileServiceId, uploaded: true };
  }

  function checkQuantity(q) {
    const quantity = Number(q ?? 1);
    if (!Number.isInteger(quantity) || quantity < 1 || quantity > 100) {
      throw new HttpError(400, 'quantity must be a whole number from 1 to 100');
    }
    return quantity;
  }

  // Runs `use` with the Slant file for an STL. A remembered file that Slant
  // no longer has is uploaded again, once. Other 404s, such as for an
  // unknown filament, don't spend an upload.
  async function withSlantFile(env, slant, digest, name, use) {
    const { fileId, uploaded } = await slantFileId(env, slant, digest, name);
    try {
      return await use(fileId);
    } catch (err) {
      if (uploaded || !(err instanceof SlantError && err.status === 404) || (await slantHasFile(slant, fileId))) {
        throw err;
      }
      return use((await slantFileId(env, slant, digest, name, { fresh: true })).fileId);
    }
  }

  async function slantHasFile(slant, fileId) {
    try {
      await slant.getFile(fileId);
      return true;
    } catch (err) {
      if (err instanceof SlantError && err.status === 404) {
        return false;
      }
      throw err;
    }
  }

  async function handleEstimate(request, env) {
    const body = await readJson(request);
    const slant = slantFor(env);
    const quantity = checkQuantity(body.quantity);
    const { fileId, file, estimate } = await withSlantFile(env, slant, body.digest, body.name, async (fileId) => ({
      fileId,
      file: await slant.waitForAnalysis(fileId),
      estimate: await slant.estimate(fileId, { filamentId: body.filamentId || undefined, quantity }),
    }));
    const m = file?.metrics ?? {};
    return json({
      fileId,
      metrics: { x: m.x, y: m.y, z: m.z, weight: m.weight, volume: m.volume, supportRequired: m.supportRequired, imageURL: m.imageURL },
      notes: file?.notes ?? null,
      estimate,
    });
  }

  function checkCustomer(customer) {
    const a = customer?.address ?? {};
    const missing = ['name', 'line1', 'city', 'zip', 'country'].filter((k) => !String(a[k] ?? '').trim());
    if (!/^[^@\s]+@[^@\s]+\.[^@\s]+$/.test(customer?.email ?? '')) {
      missing.unshift('email');
    }
    if (missing.length) {
      throw new HttpError(400, `missing shipping details: ${missing.join(', ')}`);
    }
    const clean = (v) => String(v ?? '').trim().slice(0, 200);
    return {
      email: clean(customer.email),
      address: {
        name: clean(a.name),
        line1: clean(a.line1),
        line2: clean(a.line2),
        city: clean(a.city),
        state: clean(a.state),
        zip: clean(a.zip),
        country: clean(a.country).toUpperCase(),
      },
    };
  }

  async function handleDraft(request, env) {
    const body = await readJson(request);
    const customer = checkCustomer(body.customer);
    if (!Array.isArray(body.items) || body.items.length === 0 || body.items.length > 25) {
      throw new HttpError(400, 'an order needs 1 to 25 items');
    }
    const wanted = body.items.map((item) => {
      if (typeof item !== 'object' || item === null) {
        throw new HttpError(400, 'each item must be an object');
      }
      if (!item.filamentId) {
        throw new HttpError(400, `pick a filament for ${item.name ?? item.digest}`);
      }
      if (!DIGEST_RE.test(item.digest ?? '')) {
        throw new HttpError(400, 'digest must be a sha256 hex string');
      }
      return {
        digest: item.digest,
        filamentId: String(item.filamentId),
        quantity: checkQuantity(item.quantity),
        name: String(item.name ?? '').slice(0, 100),
      };
    });
    const slant = slantFor(env);
    const items = [];
    for (const { digest, ...item } of wanted) {
      const fileId = await withSlantFile(env, slant, digest, item.name, async (id) => {
        await slant.waitForAnalysis(id);
        return id;
      });
      items.push({ ...item, fileId });
    }
    const order = summarizeOrder(await slant.draftOrder({ customer, items }));
    if (!ORDER_RE.test(order.id ?? '')) {
      throw new SlantError(`Slant 3D returned an order without an id: ${JSON.stringify(order.id)}`);
    }
    const slantCents = Math.round(order.total * 100);
    const record = {
      id: order.id,
      status: 'quoted',
      token: randomToken(),
      customer,
      items: items.map(({ name, quantity, filamentId }) => ({ name, quantity, filamentId })),
      printingCost: order.printingCost,
      deliveryCost: order.deliveryCost,
      slantCents,
      chargeCents: payments(env) ? chargeFor(slantCents, pricing(env)) : null,
      sessions: [],
      createdAt: new Date().toISOString(),
    };
    await ordersBucket(env).put(orderKey(order.id), JSON.stringify(record), { httpMetadata: { contentType: 'application/json' } });
    return json({ order: publicOrder(record), token: record.token }, 201);
  }

  function payments(env) {
    return Boolean(env.SLANT_API_KEY && env.STRIPE_SECRET_KEY && env.STRIPE_WEBHOOK_SECRET);
  }

  function pricing(env) {
    const raw = String(env.PRICE_MARKUP_PERCENT ?? '').trim();
    const markup = raw === '' ? 0 : Number(raw);
    if (!Number.isFinite(markup) || markup < 0) {
      throw new HttpError(503, `PRICE_MARKUP_PERCENT must be a number of at least 0, not ${JSON.stringify(raw)}`);
    }
    return { markupPercent: markup };
  }

  function stripeFor(env) {
    return new Stripe({ secretKey: env.STRIPE_SECRET_KEY, base: env.STRIPE_API_BASE || STRIPE_API, fetchFn });
  }

  const orderKey = (id) => `orders/${id}.json`;

  // Orders live in their own bucket, apart from the STL cache, so clearing
  // the cache can't lose a paid order.
  function ordersBucket(env) {
    if (!env.ORDERS) {
      throw new HttpError(503, 'orders are not configured: bind the ORDERS bucket');
    }
    return env.ORDERS;
  }

  function randomToken() {
    return Array.from(crypto.getRandomValues(new Uint8Array(16)), (b) => b.toString(16).padStart(2, '0')).join('');
  }

  // An order record and the etag that a conditional write must match.
  async function loadOrder(env, id) {
    if (!ORDER_RE.test(id ?? '')) {
      return null;
    }
    const obj = await ordersBucket(env).get(orderKey(id));
    return obj ? { record: await obj.json(), etag: obj.etag } : null;
  }

  // Writes `record` only if the stored one still has `etag`. Returns the new
  // etag, or null when another request changed the record first.
  async function saveOrder(env, record, etag) {
    const put = await ordersBucket(env).put(orderKey(record.id), JSON.stringify(record), {
      httpMetadata: { contentType: 'application/json' },
      onlyIf: { etagMatches: etag },
    });
    return put?.etag ?? null;
  }

  // The parts of an order record its buyer sees.
  function publicOrder(record) {
    return {
      id: record.id,
      status: record.status,
      items: record.items,
      printingCost: record.printingCost,
      deliveryCost: record.deliveryCost,
      slantTotal: record.slantCents / 100,
      total: record.chargeCents === null ? null : record.chargeCents / 100,
      serviceFee: record.chargeCents === null ? null : (record.chargeCents - record.slantCents) / 100,
      shipTo: { email: record.customer.email, ...record.customer.address },
      error: record.error ?? null,
      placedAt: record.placedAt ?? null,
      slantStatus: record.slantStatus ?? null,
    };
  }

  async function handleCheckout(request, env, id) {
    if (!payments(env)) {
      throw new HttpError(503, 'payments are not configured: set STRIPE_SECRET_KEY and STRIPE_WEBHOOK_SECRET');
    }
    const { token } = await readJson(request);
    const loaded = await loadOrder(env, id);
    if (!loaded) {
      throw new HttpError(404, `no quote ${id}`);
    }
    let { record, etag } = loaded;
    if (!record.token || !timingSafeEqual(String(token ?? ''), record.token)) {
      throw new HttpError(404, `no quote ${id}`);
    }
    if (record.status !== 'quoted') {
      throw new HttpError(409, `order ${id} is already ${record.status}`);
    }
    if (record.chargeCents === null) {
      throw new HttpError(409, `quote ${id} predates payments; get a new quote`);
    }
    const stripe = stripeFor(env);
    const last = record.sessions.at(-1);
    if (last) {
      const session = await stripe.getCheckoutSession(last);
      if (session.status === 'open' && session.url) {
        return json({ url: session.url });
      }
      if (session.status === 'complete') {
        throw new HttpError(409, `order ${id} is paid; it's being placed now`);
      }
    }
    // The key and expiry are saved before Stripe is called, so a retry after
    // a failed save repeats the same request and gets the same session.
    const now = Math.floor(Date.now() / 1000);
    const origin = new URL(request.url).origin;
    let pending = record.pendingCheckout;
    if (!pending || pending.origin !== origin || pending.expiresAt - now < MIN_CHECKOUT_TTL_S) {
      const attempt = (record.checkoutAttempts ?? 0) + 1;
      pending = { key: `checkout-${id}-${attempt}`, expiresAt: now + CHECKOUT_TTL_S, origin };
      record = { ...record, checkoutAttempts: attempt, pendingCheckout: pending };
      etag = await saveOrder(env, record, etag);
      if (!etag) {
        throw new HttpError(409, `order ${id} changed while starting checkout; try again`);
      }
    }
    const names = record.items.map((i) => (i.quantity > 1 ? `${i.quantity} × ${i.name}` : i.name)).join(', ');
    const session = await stripe.createCheckoutSession({
      mode: 'payment',
      customer_email: record.customer.email,
      client_reference_id: id,
      expires_at: pending.expiresAt,
      line_items: [{
        quantity: 1,
        price_data: {
          currency: 'usd',
          unit_amount: record.chargeCents,
          product_data: { name: '3D print from scad-print', description: `${names}, printed and shipped by Slant 3D (order ${id})`.slice(0, 500) },
        },
      }],
      // The fee in chargeFor is a card's.
      payment_method_types: ['card'],
      metadata: { slant_order: id, scad_print_origin: origin },
      payment_intent_data: { metadata: { slant_order: id, scad_print_origin: origin } },
      success_url: `${origin}/?order=${id}&session={CHECKOUT_SESSION_ID}`,
      cancel_url: `${origin}/?order=${id}&canceled=1`,
    }, pending.key);
    record = { ...record, sessions: [...record.sessions, session.id], pendingCheckout: null };
    if (!(await saveOrder(env, record, etag))) {
      throw new HttpError(409, `order ${id} changed while starting checkout; try again`);
    }
    return json({ url: session.url });
  }

  async function handleOrderStatus(request, env, id) {
    const session = new URL(request.url).searchParams.get('session') ?? '';
    const loaded = await loadOrder(env, id);
    if (!loaded || !session || !loaded.record.sessions.includes(session)) {
      throw new HttpError(404, `no order ${id} for that checkout`);
    }
    const { record } = loaded;
    const body = { order: publicOrder(record) };
    if (record.status === 'placed') {
      try {
        const live = await slantFor(env).getOrder(id);
        const numbers = live?.fulfillment?.trackingNumbers;
        body.shipping = {
          status: live?.status,
          arriveBy: live?.arriveByDate ?? null,
          trackingNumbers: Array.isArray(numbers) ? numbers.filter((n) => typeof n === 'string' && n) : [],
          carrier: live?.fulfillment?.provider ?? null,
        };
      } catch (err) {
        console.error(err);
      }
    }
    return json(body);
  }

  // What Slant 3D did with a paid order: { placed }, { refund: reason }, or
  // { retry: error } when it can't be told yet. `draft` on a retry says
  // Slant 3D's last answer listed the order as a draft, and `attempted` that
  // a call to process it may still land.
  async function placeOrder(slant, record) {
    let current;
    try {
      current = await slant.getOrder(record.id);
    } catch (err) {
      if (err instanceof SlantError && err.status === 404) {
        if (record.claims === 1 || Date.now() - Date.parse(record.firstClaimedAt) > GONE_GRACE_MS) {
          return { refund: 'Slant 3D no longer has the order' };
        }
      }
      return { retry: err };
    }
    const before = settled(current);
    if (before) {
      return before;
    }
    if (Date.now() - Date.parse(record.firstClaimedAt) > GIVE_UP_PLACING_MS) {
      return { refund: 'Slant 3D still listed the order as a draft after a day' };
    }
    let total;
    try {
      total = summarizeOrder(current).total;
    } catch (err) {
      return { retry: err, draft: true };
    }
    if (Math.round(total * 100) > record.slantCents) {
      return { refund: `Slant 3D's price went up from $${(record.slantCents / 100).toFixed(2)} to $${total.toFixed(2)}` };
    }
    if (Date.now() - Date.parse(record.claimedAt) > PROCESS_DEADLINE_MS) {
      return { retry: new Error('the claim on the order got too old to place it'), draft: true };
    }
    let failure = null;
    try {
      const outcome = settled(await slant.processOrder(record.id));
      if (outcome?.placed || outcome?.refund) {
        return outcome;
      }
    } catch (err) {
      failure = err;
    }
    // The order may have gone through even though the answer was lost or
    // unclear.
    let after;
    try {
      after = await slant.getOrder(record.id);
    } catch {
      return { retry: failure ?? new SlantError('Slant 3D gave an unclear answer to placing the order'), attempted: true };
    }
    const outcome = settled(after);
    if (outcome) {
      return outcome;
    }
    if (failure instanceof SlantError && failure.status >= 400 && failure.status < 500 && !RETRYABLE.has(failure.status)) {
      return { refund: `Slant 3D couldn't take the order: ${failure.message}` };
    }
    return { retry: failure ?? new SlantError('Slant 3D still lists the order as a draft'), draft: true, attempted: true };
  }

  // The outcome a Slant 3D order's status already decides, or null for a
  // draft. A missing or unknown status proves nothing, so it's a retry.
  function settledStatus(order) {
    return typeof order?.status === 'string' ? order.status.toUpperCase() : '';
  }

  function settled(order) {
    const status = settledStatus(order);
    if (status === 'DRAFT') {
      return null;
    }
    if (ACCEPTED.has(status)) {
      return { placed: true, status };
    }
    if (REFUSED.has(status)) {
      return { refund: `Slant 3D marked the order ${status.toLowerCase().replace('_', ' ')}` };
    }
    return { retry: new SlantError(`Slant 3D returned order ${order?.publicId ?? ''} with status ${JSON.stringify(order?.status ?? null)}`) };
  }

  // Cancels the Slant 3D order before its payment goes back, so a call to
  // process it that lands late can't print an order that was refunded, and
  // so Slant 3D refunds us for one it already took. Returns the error when
  // it can't be canceled yet, and null when it is canceled, gone, or a draft
  // that Slant 3D won't cancel.
  async function cancelSlantOrder(slant, id) {
    let failure;
    try {
      await slant.cancelOrder(id);
      return null;
    } catch (err) {
      failure = err;
    }
    if (failure instanceof SlantError && failure.status === 404) {
      return null;
    }
    try {
      const status = settledStatus(await slant.getOrder(id));
      if (REFUSED.has(status)) {
        return null;
      }
      const refused = failure instanceof SlantError && failure.status >= 400 && failure.status < 500 && !RETRYABLE.has(failure.status);
      return status === 'DRAFT' && refused ? null : failure;
    } catch (err) {
      return err instanceof SlantError && err.status === 404 ? null : failure;
    }
  }

  // Saves the order as refunding before refunding it, so a retry can never
  // place an order whose payment went back.
  async function refundOrder(env, record, etag, reason, error) {
    let next = { ...record, status: 'refunding', refundReason: reason, error };
    etag = await saveOrder(env, next, etag);
    if (!etag) {
      return json({ error: 'order changed; retry later' }, 503);
    }
    return finishRefund(env, next, etag);
  }

  async function finishRefund(env, record, etag) {
    await refund(env, record.paymentIntent, record.refundReason ?? 'refund');
    const next = { ...record, status: 'refunded' };
    if (!(await saveOrder(env, next, etag))) {
      console.error(`order ${record.id} was refunded but changed before it could be marked refunded`);
    }
    return json({ received: true, status: 'refunded' });
  }

  // Refunds a payment in full. One that was already refunded, such as from
  // the Stripe dashboard, or that is disputed, which returns the money
  // itself, counts as done.
  async function refund(env, paymentIntent, reason) {
    try {
      await stripeFor(env).refund(paymentIntent, reason);
    } catch (err) {
      if (!(err instanceof StripeError && (err.code === 'charge_already_refunded' || err.code === 'charge_disputed'))) {
        throw err;
      }
    }
  }

  // Places the Slant 3D order for a paid checkout, at most once. A payment
  // that can't end in a placed order is refunded.
  async function fulfill(env, session, origin) {
    const paymentIntent = session.payment_intent;
    const id = session.metadata?.slant_order;
    if (!id) {
      return json({ received: true, ignored: 'not a scad-print checkout' });
    }
    if (typeof paymentIntent !== 'string' || !paymentIntent) {
      // Nothing could be refunded, so nothing is placed.
      console.error(`paid checkout ${session.id} for order ${id} has no payment intent`);
      return json({ error: 'checkout has no payment intent' }, 400);
    }
    const loaded = await loadOrder(env, id);
    if (!loaded) {
      if (session.metadata?.scad_print_origin === origin) {
        // This Worker took the payment but lost the order, so nothing can
        // be placed for it.
        console.error(`paid checkout ${session.id} names order ${id}, which is gone; refunding`);
        await refund(env, paymentIntent, 'unknown_order');
        return json({ received: true, refunded: true });
      }
      // Another deployment may share the Stripe account; leave its payment alone.
      console.error(`paid checkout ${session.id} names order ${id}, which this Worker doesn't have`);
      return json({ received: true, ignored: 'unknown order' });
    }
    let { record, etag } = loaded;
    const mine = record.paymentIntent === paymentIntent;
    if (record.paymentIntent && !mine) {
      // A second checkout for the same quote was paid too.
      await refund(env, paymentIntent, 'duplicate_payment');
      return json({ received: true, refunded: true });
    }
    if (mine) {
      if (record.status === 'refunding') {
        return finishRefund(env, record, etag);
      }
      if (record.status !== 'placing') {
        return json({ received: true, status: record.status });
      }
      if (Date.now() - Date.parse(record.claimedAt) < STALE_PLACING_MS) {
        return json({ error: 'order is being placed; retry later' }, 503);
      }
    } else {
      if (record.status !== 'quoted') {
        return json({ received: true, status: record.status });
      }
      record = { ...record, paymentIntent };
      if (!record.sessions.includes(session.id) || session.amount_total !== record.chargeCents || session.currency !== 'usd') {
        return refundOrder(env, record, etag, 'amount_mismatch', 'the payment did not match the quote');
      }
    }

    const now = new Date().toISOString();
    record = { ...record, status: 'placing', claimedAt: now, firstClaimedAt: record.firstClaimedAt ?? now, claims: (record.claims ?? 0) + 1 };
    etag = await saveOrder(env, record, etag);
    if (!etag) {
      return json({ error: 'order changed; retry later' }, 503);
    }

    // A payment refunded or disputed outside the Worker, such as while
    // Slant 3D was down, must not buy a print.
    const payment = await stripeFor(env).getPaymentIntent(paymentIntent);
    const charge = payment.latest_charge;
    if (charge?.refunded || charge?.disputed) {
      const failure = await cancelSlantOrder(slantFor(env), id);
      if (failure) {
        console.error(`order ${id} was refunded outside the Worker but Slant 3D wouldn't cancel it; Stripe will retry`, failure);
        return json({ error: 'Slant 3D is not answering; retry later' }, 503);
      }
      record = { ...record, status: 'refunded', refundReason: charge.refunded ? 'refunded_outside' : 'disputed', error: 'the payment was refunded or disputed before the order was placed' };
      if (!(await saveOrder(env, record, etag))) {
        return json({ error: 'order changed; retry later' }, 503);
      }
      return json({ received: true, status: 'refunded' });
    }

    const outcome = await placeOrder(slantFor(env), record);
    if (outcome.placed) {
      record = { ...record, status: 'placed', placedAt: new Date().toISOString(), slantStatus: outcome.status ?? null };
      if (!(await saveOrder(env, record, etag))) {
        console.error(`order ${id} was placed but changed before it could be marked placed`);
      }
      return json({ received: true, status: 'placed' });
    }
    let decision = outcome;
    const waited = Date.now() - Date.parse(record.firstClaimedAt);
    if (!decision.refund && decision.draft && waited > GIVE_UP_PLACING_MS) {
      decision = { refund: `Slant 3D didn't take the order: ${decision.retry.message}`, attempted: decision.attempted };
    }
    if (decision.refund) {
      const failure = await cancelSlantOrder(slantFor(env), id);
      if (!failure) {
        return refundOrder(env, record, etag, 'slant_order_failed', decision.refund);
      }
      decision = { retry: failure, attempted: decision.attempted };
    }
    // Past the give-up time without a draft status, Slant 3D may be
    // printing it; refunding could pay for the print twice.
    console.error(waited > GIVE_UP_PLACING_MS ? `placing ${id} is in doubt and needs a person` : `placing ${id} is in doubt; Stripe will retry`, decision.retry);
    // A call to process the order may still land, so the claim stays until
    // it can't; otherwise the next retry takes over at once.
    if (!decision.attempted) {
      await saveOrder(env, { ...record, claimedAt: new Date(0).toISOString() }, etag);
    }
    return json({ error: 'Slant 3D is not answering; retry later' }, 503);
  }

  async function handleWebhook(request, env) {
    if (!payments(env)) {
      throw new HttpError(503, 'payments are not configured');
    }
    const event = await verifyWebhook(await readText(request), request.headers.get('stripe-signature'), env.STRIPE_WEBHOOK_SECRET);
    const session = event.data?.object;
    const paid = (event.type === 'checkout.session.completed' || event.type === 'checkout.session.async_payment_succeeded')
      && session?.payment_status === 'paid';
    if (!paid) {
      return json({ received: true, ignored: event.type });
    }
    return fulfill(env, session, new URL(request.url).origin);
  }

  // Estimates and quotes upload to Slant 3D, which allows 100 uploads a day,
  // and renders cost CPU time.
  async function rateLimit(request, env, binding = 'RATE_LIMIT', what = 'Slant 3D requests') {
    if (!env[binding]) {
      return;
    }
    const key = addressKey(request.headers.get('cf-connecting-ip') ?? 'unknown');
    const { success } = await env[binding].limit({ key });
    if (!success) {
      throw new HttpError(429, `too many ${what} from your address; wait a minute`);
    }
  }

  async function route(request, env) {
    const url = new URL(request.url);
    const { pathname } = url;
    const method = request.method;

    if (pathname === '/api/config' && method === 'GET') {
      return json({
        openscad: openscadVersion,
        slant: Boolean(env.SLANT_API_KEY),
        payments: payments(env),
      });
    }
    if (pathname === '/api/stl' && method === 'POST') {
      await rateLimit(request, env, 'RENDER_LIMIT', 'renders');
      return handleStl(request, env);
    }
    if (pathname === '/api/render' && method === 'POST') {
      await rateLimit(request, env, 'RENDER_LIMIT', 'renders');
      return handleRender(request, env);
    }
    const stl = pathname.match(/^\/stl\/([0-9a-f]{64})\.stl$/);
    if (stl && (method === 'GET' || method === 'HEAD')) {
      return handleDownload(request, env, stl[1]);
    }
    if (pathname === '/api/slant/filaments' && method === 'GET') {
      return json({ filaments: await slantFor(env).filaments() }, 200, { 'cache-control': 'public, max-age=300' });
    }
    if (pathname === '/api/slant/estimate' && method === 'POST') {
      await rateLimit(request, env);
      return handleEstimate(request, env);
    }
    if (pathname === '/api/slant/orders' && method === 'POST') {
      await rateLimit(request, env);
      return handleDraft(request, env);
    }
    const order = pathname.match(/^\/api\/orders\/(SLANT_[A-Za-z0-9]+)(\/checkout)?$/);
    if (order && order[2] && method === 'POST') {
      await rateLimit(request, env);
      return handleCheckout(request, env, order[1]);
    }
    if (order && !order[2] && method === 'GET') {
      return handleOrderStatus(request, env, order[1]);
    }
    if (pathname === '/api/stripe/webhook' && method === 'POST') {
      return handleWebhook(request, env);
    }
    if (pathname.startsWith('/api/') || pathname.startsWith('/stl/')) {
      throw new HttpError(404, `no route for ${method} ${pathname}`);
    }
    return env.ASSETS ? env.ASSETS.fetch(request) : new Response('not found', { status: 404 });
  }

  // Orders the sweep reads on one run, and how long a placed order is
  // watched for Slant 3D canceling it.
  const SWEEP_LIMIT = 200;
  const WATCH_PLACED_MS = 60 * 24 * 60 * 60 * 1000;
  // Slant 3D states after which an order can't be canceled.
  const DONE = new Set(['SHIPPED', 'DELIVERED', 'COMPLETED']);
  const SWEEP_STATE = 'sweep/state.json';
  // A quote whose checkout started this recently may have been paid while
  // every webhook failed.
  const WATCH_QUOTED_MS = 7 * 24 * 60 * 60 * 1000;

  // Runs from the cron trigger. Stripe retries a webhook for three days;
  // this finishes orders whose webhooks stopped, and refunds placed orders
  // that Slant 3D canceled later.
  async function sweep(env) {
    if (!payments(env) || !env.ORDERS) {
      return;
    }
    // Each run picks up after the last order the previous one reached, so
    // orders past the limit aren't starved by the ones before them.
    let after = null;
    try {
      const saved = await env.ORDERS.get(SWEEP_STATE);
      after = saved ? ((await saved.json())?.after ?? null) : null;
    } catch (err) {
      console.error('the order sweep lost its place and starts over', err);
    }
    let cursor;
    let seen = 0;
    let last = null;
    let full = false;
    do {
      const page = await env.ORDERS.list({ prefix: 'orders/', cursor, startAfter: cursor || !after ? undefined : after });
      for (const { key } of page.objects) {
        if (seen >= SWEEP_LIMIT) {
          full = true;
          break;
        }
        seen++;
        last = key;
        try {
          await sweepOrder(env, key.slice('orders/'.length, -'.json'.length));
        } catch (err) {
          console.error(`sweeping ${key} failed`, err);
        }
      }
      cursor = !full && page.truncated ? page.cursor : undefined;
    } while (cursor);
    try {
      await env.ORDERS.put(SWEEP_STATE, JSON.stringify({ after: full ? last : null }), { httpMetadata: { contentType: 'application/json' } });
    } catch (err) {
      console.error('the order sweep could not save its place', err);
    }
  }

  async function sweepOrder(env, id) {
    const loaded = await loadOrder(env, id);
    if (!loaded) {
      return;
    }
    let { record, etag } = loaded;
    if (record.status === 'refunding' || (record.status === 'placing' && Date.now() - Date.parse(record.claimedAt) >= STALE_PLACING_MS)) {
      // The same path a redelivered webhook takes for this payment.
      await fulfill(env, { id: 'sweep', payment_intent: record.paymentIntent, metadata: { slant_order: id } }, null);
      return;
    }
    if (record.status === 'quoted') {
      const last = record.sessions?.at(-1);
      if (last && Date.now() - Date.parse(record.createdAt) < WATCH_QUOTED_MS) {
        const session = await stripeFor(env).getCheckoutSession(last);
        if (session.status === 'complete' && session.payment_status === 'paid') {
          await fulfill(env, session, null);
        }
      }
      return;
    }
    if (record.status !== 'placed' || DONE.has(record.slantStatus) || Date.now() - Date.parse(record.placedAt) > WATCH_PLACED_MS) {
      return;
    }
    const order = await slantFor(env).getOrder(id);
    const status = typeof order?.status === 'string' ? order.status.toUpperCase() : '';
    if (REFUSED.has(status)) {
      await refundOrder(env, record, etag, 'slant_order_canceled', `Slant 3D marked the order ${status.toLowerCase().replace('_', ' ')} after taking it`);
      return;
    }
    if (status && status !== record.slantStatus) {
      record = { ...record, slantStatus: status };
      await saveOrder(env, record, etag);
    }
  }

  async function handle(request, env) {
    try {
      return await route(request, env);
    } catch (err) {
      if (!(err instanceof HttpError)) {
        console.error(err);
      }
      if (err instanceof HttpError || err instanceof SlantError || err instanceof StripeError) {
        const upstream = !(err instanceof HttpError) && err.status === 502;
        return json({ error: upstream ? `${err instanceof SlantError ? 'Slant 3D' : 'Stripe'} isn't answering; try again` : err.message }, err.status);
      }
      // Anything else, such as an R2 failure, is no fault of the caller's,
      // and its message is internal.
      return json({ error: 'internal error' }, 500);
    }
  }
  handle.scheduled = sweep;
  return handle;
}
