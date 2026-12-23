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
import { basename, pickTargets, projectDigest, subsetFor, validateProject } from '../public/lib/scad.js';
import { SLANT_API, Slant, SlantError, summarizeOrder } from './slant.js';
import { STRIPE_API, Stripe, StripeError, chargeFor, verifyWebhook } from './stripe.js';

const MAX_BODY_BYTES = 10 << 20;
const MAX_LOG_CHARS = 8000;
const DIGEST_RE = /^[0-9a-f]{64}$/;
const ORDER_RE = /^SLANT_[A-Za-z0-9]+$/;
// A checkout that started placing an order and has been silent this long
// crashed; a retried webhook takes over.
const STALE_PLACING_MS = 5 * 60 * 1000;
// Stripe Checkout sessions last at least 30 minutes.
const CHECKOUT_TTL_S = 45 * 60;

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

function stlName(path) {
  return basename(path).replace(/\.scad$/i, '.stl');
}

function checkLength(request) {
  const length = Number(request.headers.get('content-length') ?? 0);
  if (length > MAX_BODY_BYTES) {
    throw new HttpError(413, `request body larger than ${MAX_BODY_BYTES} bytes`);
  }
}

async function readJson(request) {
  checkLength(request);
  try {
    return await request.json();
  } catch {
    throw new HttpError(400, 'body must be JSON');
  }
}

// A project from any of the request shapes /api/render accepts.
async function projectFromRequest(request, env, fetchFn) {
  checkLength(request);
  const type = (request.headers.get('content-type') ?? '').split(';')[0].trim().toLowerCase();
  const url = new URL(request.url);

  if (type === 'application/zip' || type === 'application/x-zip-compressed') {
    const blob = await request.blob();
    return projectFromUploads([new File([blob], 'upload.zip')]);
  }
  if (type === 'multipart/form-data') {
    const form = await request.formData();
    const uploads = [...form.values()].filter((v) => typeof v === 'object' && 'arrayBuffer' in v);
    return projectFromUploads(uploads);
  }
  if (type === 'application/json') {
    const body = await readJson(request);
    if (body.github) {
      const parsed = parseGitHubInput(String(body.github));
      const project = await fetchGitHubProject({
        ...parsed,
        ref: body.ref ?? parsed.ref,
        path: body.path ?? parsed.path,
        token: env.GITHUB_TOKEN ?? '',
        fetchFn,
      });
      return project;
    }
    const files = validateProject(body.files);
    let targets;
    if (typeof body.main === 'string') {
      targets = [body.main];
    } else if (Array.isArray(body.targets)) {
      targets = body.targets.map(String);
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
  const files = validateProject({ [name.endsWith('.scad') ? name : `${name}.scad`]: await request.text() });
  return { files, targets: Object.keys(files) };
}

export function createApp({ render, openscadVersion, fetchFn = (...args) => fetch(...args), slantOptions = {} }) {
  async function renderTarget(env, files, main) {
    const project = subsetFor(files, main);
    const digest = await projectDigest(project, main);
    const key = `stl/${digest}.stl`;
    const base = { path: main, name: stlName(main), digest, url: `/stl/${digest}.stl` };

    const existing = await env.STL.head(key);
    if (existing) {
      return { ...base, status: 'ok', cached: true, size: existing.size, log: '' };
    }
    const result = await render({ files: project, main });
    if (result.status !== 'ok') {
      return { ...base, url: null, status: result.status, cached: false, size: 0, log: trimLog(result.log), ms: result.ms };
    }
    await env.STL.put(key, result.stl, {
      httpMetadata: { contentType: 'model/stl' },
      customMetadata: { name: base.name, openscad: openscadVersion, renderMs: String(result.ms) },
    });
    return { ...base, status: 'ok', cached: false, size: result.stl.length, log: trimLog(result.log), ms: result.ms };
  }

  async function handleRender(request, env) {
    const project = await projectFromRequest(request, env, fetchFn);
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
        'content-disposition': `attachment; filename="${result.name}"`,
        'x-scad-digest': result.digest,
        'x-cache': result.cached ? 'HIT' : 'MISS',
      },
    });
  }

  async function handleDownload(request, env, digest) {
    const obj = await env.STL.get(`stl/${digest}.stl`);
    if (!obj) {
      throw new HttpError(404, 'no STL with that digest; render it first');
    }
    const url = new URL(request.url);
    const name = (url.searchParams.get('name') || obj.customMetadata?.name || `${digest.slice(0, 12)}.stl`).replace(/[^\w.-]/g, '_');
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
        return saved.fileId;
      }
    }
    const obj = await env.STL.get(`stl/${digest}.stl`);
    if (!obj) {
      throw new HttpError(404, 'no STL with that digest; render it first');
    }
    const safe = String(name || 'model.stl').replace(/[^\w.-]/g, '_').replace(/\.stl$/i, '');
    const file = await slant.uploadStl({ name: `${safe}-${digest.slice(0, 12)}.stl`, bytes: await obj.arrayBuffer() });
    await env.STL.put(recKey, JSON.stringify({ fileId: file.publicFileServiceId, platformId, name: safe, uploadedAt: new Date().toISOString() }), {
      httpMetadata: { contentType: 'application/json' },
    });
    return file.publicFileServiceId;
  }

  function checkQuantity(q) {
    const quantity = Number(q ?? 1);
    if (!Number.isInteger(quantity) || quantity < 1 || quantity > 100) {
      throw new HttpError(400, 'quantity must be a whole number from 1 to 100');
    }
    return quantity;
  }

  // Runs `use` with the Slant file for an STL. A remembered file that Slant
  // no longer has is uploaded again, once.
  async function withSlantFile(env, slant, digest, name, use) {
    try {
      return await use(await slantFileId(env, slant, digest, name));
    } catch (err) {
      if (!(err instanceof SlantError && err.status === 404)) {
        throw err;
      }
      return use(await slantFileId(env, slant, digest, name, { fresh: true }));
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
    const slant = slantFor(env);
    const items = [];
    for (const item of body.items) {
      if (!item.filamentId) {
        throw new HttpError(400, `pick a filament for ${item.name ?? item.digest}`);
      }
      items.push({
        fileId: await withSlantFile(env, slant, item.digest, item.name, async (fileId) => {
          await slant.waitForAnalysis(fileId);
          return fileId;
        }),
        filamentId: String(item.filamentId),
        quantity: checkQuantity(item.quantity),
        name: String(item.name ?? '').slice(0, 100),
      });
    }
    const order = summarizeOrder(await slant.draftOrder({ customer, items }));
    if (!ORDER_RE.test(order.id ?? '')) {
      throw new SlantError(`Slant 3D returned an order without an id: ${JSON.stringify(order.id)}`);
    }
    const slantCents = Math.round(order.total * 100);
    const record = {
      id: order.id,
      status: 'quoted',
      customer,
      items: items.map(({ name, quantity, filamentId }) => ({ name, quantity, filamentId })),
      printingCost: order.printingCost,
      deliveryCost: order.deliveryCost,
      slantCents,
      chargeCents: payments(env) ? chargeFor(slantCents, pricing(env)) : null,
      sessions: [],
      createdAt: new Date().toISOString(),
    };
    await env.STL.put(orderKey(order.id), JSON.stringify(record), { httpMetadata: { contentType: 'application/json' } });
    return json({ order: publicOrder(record) }, 201);
  }

  function payments(env) {
    return Boolean(env.SLANT_API_KEY && env.STRIPE_SECRET_KEY && env.STRIPE_WEBHOOK_SECRET);
  }

  function pricing(env) {
    const markup = Number(env.PRICE_MARKUP_PERCENT ?? 0);
    return { markupPercent: Number.isFinite(markup) && markup >= 0 ? markup : 0 };
  }

  function stripeFor(env) {
    return new Stripe({ secretKey: env.STRIPE_SECRET_KEY, base: env.STRIPE_API_BASE || STRIPE_API, fetchFn });
  }

  const orderKey = (id) => `orders/${id}.json`;

  // An order record and the etag that a conditional write must match.
  async function loadOrder(env, id) {
    if (!ORDER_RE.test(id ?? '')) {
      return null;
    }
    const obj = await env.STL.get(orderKey(id));
    return obj ? { record: await obj.json(), etag: obj.etag } : null;
  }

  // Writes `record` only if the stored one still has `etag`. Returns the new
  // etag, or null when another request changed the record first.
  async function saveOrder(env, record, etag) {
    const put = await env.STL.put(orderKey(record.id), JSON.stringify(record), {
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
    };
  }

  async function handleCheckout(request, env, id) {
    if (!payments(env)) {
      throw new HttpError(503, 'payments are not configured: set STRIPE_SECRET_KEY and STRIPE_WEBHOOK_SECRET');
    }
    const loaded = await loadOrder(env, id);
    if (!loaded) {
      throw new HttpError(404, `no quote ${id}`);
    }
    const { record, etag } = loaded;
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
    }
    const origin = new URL(request.url).origin;
    const names = record.items.map((i) => (i.quantity > 1 ? `${i.quantity} × ${i.name}` : i.name)).join(', ');
    const session = await stripe.createCheckoutSession({
      mode: 'payment',
      customer_email: record.customer.email,
      client_reference_id: id,
      expires_at: Math.floor(Date.now() / 1000) + CHECKOUT_TTL_S,
      line_items: [{
        quantity: 1,
        price_data: {
          currency: 'usd',
          unit_amount: record.chargeCents,
          product_data: { name: '3D print from scad-print', description: `${names}, printed and shipped by Slant 3D (order ${id})`.slice(0, 500) },
        },
      }],
      metadata: { slant_order: id },
      payment_intent_data: { metadata: { slant_order: id } },
      success_url: `${origin}/?order=${id}&session={CHECKOUT_SESSION_ID}`,
      cancel_url: `${origin}/?order=${id}&canceled=1`,
    }, `checkout-${id}-${record.sessions.length}`);
    record.sessions.push(session.id);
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
        const live = summarizeOrder(await slantFor(env).getOrder(id));
        body.shipping = { status: live.status, arriveBy: live.arriveBy, tracking: live.tracking };
      } catch (err) {
        console.error(err);
      }
    }
    return json(body);
  }

  // Places the Slant 3D order for a paid checkout, at most once. Any payment
  // that doesn't end in a placed order is refunded.
  async function fulfill(env, session) {
    const stripe = stripeFor(env);
    const paymentIntent = session.payment_intent;
    const id = session.metadata?.slant_order;
    const loaded = await loadOrder(env, id);
    if (!loaded) {
      console.error(`paid checkout ${session.id} for unknown order ${id}; refunding`);
      await stripe.refund(paymentIntent, 'unknown_order');
      return json({ received: true, refunded: true });
    }
    let { record, etag } = loaded;
    const mine = record.paymentIntent === paymentIntent;
    if (record.paymentIntent && !mine) {
      // A second checkout for the same quote was paid too.
      await stripe.refund(paymentIntent, 'duplicate_payment');
      return json({ received: true, refunded: true });
    }
    if (mine && record.status !== 'placing') {
      return json({ received: true });
    }
    if (mine && Date.now() - Date.parse(record.claimedAt) < STALE_PLACING_MS) {
      return json({ error: 'order is being placed; retry later' }, 503);
    }
    if (!record.sessions.includes(session.id) || session.amount_total !== record.chargeCents || session.currency !== 'usd') {
      record = { ...record, status: 'refunded', paymentIntent, error: 'the payment did not match the quote' };
      await stripe.refund(paymentIntent, 'amount_mismatch');
      await saveOrder(env, record, etag);
      return json({ received: true, refunded: true });
    }

    record = { ...record, status: 'placing', paymentIntent, claimedAt: new Date().toISOString() };
    etag = await saveOrder(env, record, etag);
    if (!etag) {
      return json({ error: 'order changed; retry later' }, 503);
    }

    const slant = slantFor(env);
    try {
      const current = summarizeOrder(await slant.getOrder(id));
      if (current.status === 'DRAFT') {
        if (Math.round(current.total * 100) > record.slantCents) {
          throw new SlantError(`Slant 3D's price went up from $${(record.slantCents / 100).toFixed(2)} to $${current.total.toFixed(2)}`, 409);
        }
        await slant.processOrder(id);
      }
      record = { ...record, status: 'placed', placedAt: new Date().toISOString() };
    } catch (err) {
      console.error(`placing ${id} failed; refunding`, err);
      await stripe.refund(paymentIntent, 'slant_order_failed');
      record = { ...record, status: 'refunded', error: `Slant 3D couldn't take the order: ${err.message}` };
    }
    if (!(await saveOrder(env, record, etag))) {
      console.error(`order ${id} changed while it was being placed; left as ${record.status} in the log only`);
    }
    return json({ received: true, status: record.status });
  }

  async function handleWebhook(request, env) {
    if (!payments(env)) {
      throw new HttpError(503, 'payments are not configured');
    }
    checkLength(request);
    const event = await verifyWebhook(await request.text(), request.headers.get('stripe-signature'), env.STRIPE_WEBHOOK_SECRET);
    const session = event.data?.object;
    const paid = (event.type === 'checkout.session.completed' || event.type === 'checkout.session.async_payment_succeeded')
      && session?.payment_status === 'paid';
    if (!paid) {
      return json({ received: true, ignored: event.type });
    }
    return fulfill(env, session);
  }

  // Estimates and quotes upload to Slant 3D, which allows 100 uploads a day.
  async function rateLimit(request, env) {
    if (!env.RATE_LIMIT) {
      return;
    }
    const key = request.headers.get('cf-connecting-ip') ?? 'unknown';
    const { success } = await env.RATE_LIMIT.limit({ key });
    if (!success) {
      throw new HttpError(429, 'too many Slant 3D requests from your address; wait a minute');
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
      return handleStl(request, env);
    }
    if (pathname === '/api/render' && method === 'POST') {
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

  return async function handle(request, env) {
    try {
      return await route(request, env);
    } catch (err) {
      const status = err instanceof HttpError || err instanceof SlantError || err instanceof StripeError ? err.status : 400;
      if (!(err instanceof HttpError)) {
        console.error(err);
      }
      return json({ error: err?.message ?? String(err) }, status);
    }
  };
}
