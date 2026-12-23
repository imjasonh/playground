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
//   POST /api/slant/orders/<id>/process  pay for and place a drafted order (passcode)
//   GET  /api/slant/orders/<id>        order status (passcode)
//   DELETE /api/slant/orders/<id>      cancel and refund (passcode)

import { fetchGitHubProject, parseGitHubInput } from '../public/lib/github.js';
import { projectFromUploads } from '../public/lib/project.js';
import { basename, pickTargets, projectDigest, sha256Hex, subsetFor, validateProject } from '../public/lib/scad.js';
import { SLANT_API, Slant, SlantError, summarizeOrder } from './slant.js';

const MAX_BODY_BYTES = 10 << 20;
const MAX_LOG_CHARS = 8000;
const DIGEST_RE = /^[0-9a-f]{64}$/;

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

  async function requirePasscode(request, env) {
    if (!env.ORDER_PASSCODE) {
      throw new HttpError(403, 'ordering is disabled: set the ORDER_PASSCODE secret on the Worker');
    }
    const given = (request.headers.get('authorization') ?? '').replace(/^Bearer\s+/i, '');
    const [a, b] = await Promise.all([sha256Hex(given), sha256Hex(env.ORDER_PASSCODE)]);
    let diff = 0;
    for (let i = 0; i < a.length; i++) {
      diff |= a.charCodeAt(i) ^ b.charCodeAt(i);
    }
    if (!given || diff !== 0) {
      throw new HttpError(401, 'wrong order passcode');
    }
  }

  // The Slant file for an STL, uploading it the first time. Slant allows 100
  // uploads a day per platform, so the file id is remembered in R2.
  async function slantFileId(env, slant, digest, name) {
    if (!DIGEST_RE.test(digest ?? '')) {
      throw new HttpError(400, 'digest must be a sha256 hex string');
    }
    const platformId = await slant.platformId();
    const recKey = `slant/${digest}.json`;
    const rec = await env.STL.get(recKey);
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

  async function handleEstimate(request, env) {
    const body = await readJson(request);
    const slant = slantFor(env);
    const quantity = checkQuantity(body.quantity);
    const fileId = await slantFileId(env, slant, body.digest, body.name);
    const file = await slant.waitForAnalysis(fileId);
    const estimate = await slant.estimate(fileId, { filamentId: body.filamentId || undefined, quantity });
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
        fileId: await slantFileId(env, slant, item.digest, item.name),
        filamentId: String(item.filamentId),
        quantity: checkQuantity(item.quantity),
        name: String(item.name ?? '').slice(0, 100),
      });
    }
    const order = await slant.draftOrder({ customer, items });
    return json({ order: summarizeOrder(order) }, 201);
  }

  async function route(request, env) {
    const url = new URL(request.url);
    const { pathname } = url;
    const method = request.method;

    if (pathname === '/api/config' && method === 'GET') {
      return json({
        openscad: openscadVersion,
        slant: Boolean(env.SLANT_API_KEY),
        ordering: Boolean(env.SLANT_API_KEY && env.ORDER_PASSCODE),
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
      return handleEstimate(request, env);
    }
    if (pathname === '/api/slant/orders' && method === 'POST') {
      return handleDraft(request, env);
    }
    const order = pathname.match(/^\/api\/slant\/orders\/(SLANT_[A-Za-z0-9]+)(\/process)?$/);
    if (order) {
      await requirePasscode(request, env);
      const slant = slantFor(env);
      if (order[2] && method === 'POST') {
        return json({ order: summarizeOrder(await slant.processOrder(order[1])) });
      }
      if (!order[2] && method === 'GET') {
        return json({ order: summarizeOrder(await slant.getOrder(order[1])) });
      }
      if (!order[2] && method === 'DELETE') {
        await slant.cancelOrder(order[1]);
        return json({ canceled: order[1] });
      }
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
      const status = err instanceof HttpError || err instanceof SlantError ? err.status : 400;
      if (!(err instanceof HttpError)) {
        console.error(err);
      }
      return json({ error: err?.message ?? String(err) }, status);
    }
  };
}
