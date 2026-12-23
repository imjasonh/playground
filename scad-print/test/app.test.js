import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { test } from 'node:test';

import { createApp } from '../src/app.js';
import { createFakeSlant } from './fake-slant.js';
import { FakeBucket, makeZip } from './helpers.js';

const sha256 = (s) => createHash('sha256').update(s).digest('hex');
const BASE = 'https://scad-print.test';

// A renderer that records calls and turns "cube" into a one-triangle STL.
function fakeRender() {
  const calls = [];
  const render = async ({ files, main }) => {
    calls.push({ main, paths: Object.keys(files).sort() });
    if (!files[main].includes('cube')) {
      return { status: 'empty', log: 'Current top level object is empty.', ms: 1 };
    }
    if (files[main].includes('(;')) {
      return { status: 'error', log: 'ERROR: Parser error', ms: 1 };
    }
    const stl = new Uint8Array(134);
    new DataView(stl.buffer).setUint32(80, 1, true);
    return { status: 'ok', stl, log: 'rendered', ms: 5 };
  };
  return { render, calls };
}

function setup({ secrets = {} } = {}) {
  const renderer = fakeRender();
  const slant = createFakeSlant();
  const handle = createApp({ render: renderer.render, openscadVersion: 'test', fetchFn: slant.fetchFn, slantOptions: { pollMs: 0 } });
  const env = { STL: new FakeBucket(), ...secrets };
  const call = (path, init) => handle(new Request(`${BASE}${path}`, init), env);
  const post = (path, body, headers = {}) => call(path, { method: 'POST', headers: { 'content-type': 'application/json', ...headers }, body: JSON.stringify(body) });
  return { call, post, env, renderer, slant };
}

test('POST /api/stl renders once and caches by the sha256 of the source', async () => {
  const { call, renderer, env } = setup();
  const src = 'cube(10);';
  const first = await call('/api/stl', { method: 'POST', body: src });
  assert.equal(first.status, 200);
  assert.equal(first.headers.get('x-scad-digest'), sha256(src));
  assert.equal(first.headers.get('x-cache'), 'MISS');
  assert.equal((await first.arrayBuffer()).byteLength, 134);
  assert.ok(env.STL.objects.has(`stl/${sha256(src)}.stl`));

  const second = await call('/api/stl', { method: 'POST', body: src });
  assert.equal(second.headers.get('x-cache'), 'HIT');
  assert.equal(renderer.calls.length, 1);
});

test('POST /api/stl returns the OpenSCAD log on failure', async () => {
  const { call } = setup();
  const resp = await call('/api/stl', { method: 'POST', body: 'cube(;' });
  assert.equal(resp.status, 422);
  assert.match(await resp.text(), /Parser error/);
});

test('POST /api/render renders each target with only the files it needs', async () => {
  const { post, renderer } = setup();
  const files = {
    'lib.scad': 'module m(){}',
    'a.scad': 'use <lib.scad>\ncube(1);',
    'b.scad': 'cube(2);',
  };
  const resp = await post('/api/render', { files });
  assert.equal(resp.status, 200);
  const body = await resp.json();
  assert.deepEqual(body.targets, ['a.scad', 'b.scad']);
  assert.deepEqual(body.results.map((r) => [r.path, r.status, r.name]), [['a.scad', 'ok', 'a.stl'], ['b.scad', 'ok', 'b.stl']]);
  assert.equal(body.results[1].digest, sha256('cube(2);'));
  assert.equal(body.results[1].url, `/stl/${sha256('cube(2);')}.stl`);
  assert.deepEqual(renderer.calls, [{ main: 'a.scad', paths: ['a.scad', 'lib.scad'] }, { main: 'b.scad', paths: ['b.scad'] }]);

  const one = await (await post('/api/render', { files, main: 'b.scad' })).json();
  assert.deepEqual(one.results.map((r) => [r.path, r.cached]), [['b.scad', true]]);
  assert.equal((await post('/api/render', { files, main: 'nope.scad' })).status, 400);
});

test('POST /api/render accepts a zip and reports libraries as empty', async () => {
  const { call } = setup();
  const zip = makeZip([
    { path: 'p/main.scad', text: 'cube(1);' },
    { path: 'p/orphan.scad', text: 'module lonely(){}' },
    { path: 'p/README.md', text: '# hi' },
  ]);
  const resp = await call('/api/render', { method: 'POST', headers: { 'content-type': 'application/zip' }, body: zip });
  const body = await resp.json();
  assert.deepEqual(body.results.map((r) => [r.path, r.status]), [['p/main.scad', 'ok'], ['p/orphan.scad', 'empty']]);
});

test('POST /api/render accepts multipart uploads', async () => {
  const { call } = setup();
  const form = new FormData();
  form.append('file', new File(['cube(4);'], 'four.scad'));
  form.append('file', new File(['notes'], 'notes.md'));
  const body = await (await call('/api/render', { method: 'POST', body: form })).json();
  assert.deepEqual(body.results.map((r) => r.path), ['four.scad']);
  assert.deepEqual(body.skipped, ['notes.md']);
});

test('GET /stl/<digest>.stl downloads, with a filename when asked', async () => {
  const { call } = setup();
  const src = 'cube(5);';
  await call('/api/stl?name=five', { method: 'POST', body: src });
  const resp = await call(`/stl/${sha256(src)}.stl?download&name=my part.stl`);
  assert.equal(resp.status, 200);
  assert.equal(resp.headers.get('content-type'), 'model/stl');
  assert.equal(resp.headers.get('content-disposition'), 'attachment; filename="my_part.stl"');
  assert.equal((await call(`/stl/${'0'.repeat(64)}.stl`)).status, 404);
});

test('Slant 3D routes need the API key secret', async () => {
  const { call } = setup();
  const resp = await call('/api/slant/filaments');
  assert.equal(resp.status, 503);
  assert.match((await resp.json()).error, /SLANT_API_KEY/);
  const config = await (await call('/api/config')).json();
  assert.deepEqual(config, { openscad: 'test', slant: false, ordering: false });
});

test('filaments hide out-of-stock colors', async () => {
  const { call, slant } = setup({ secrets: { SLANT_API_KEY: 'sl-test' } });
  const body = await (await call('/api/slant/filaments')).json();
  assert.deepEqual(body.filaments.map((f) => f.id), ['fil-black', 'fil-red']);
  assert.deepEqual(body.filaments[0], { id: 'fil-black', name: 'PLA BLACK', profile: 'PLA', color: 'black', hex: '#000000' });
  assert.equal(slant.calls[0].auth, 'Bearer sl-test');
});

test('estimate uploads an STL to Slant 3D once, then prices it', async () => {
  const { call, post, slant, env } = setup({ secrets: { SLANT_API_KEY: 'sl-test' } });
  const src = 'cube(6);';
  const digest = sha256(src);
  assert.equal((await post('/api/slant/estimate', { digest, name: 'six.stl' })).status, 404);

  await call('/api/stl', { method: 'POST', body: src });
  const resp = await post('/api/slant/estimate', { digest, name: 'six.stl', filamentId: 'fil-black', quantity: 2 });
  assert.equal(resp.status, 200, await resp.clone().text());
  const body = await resp.json();
  assert.equal(body.fileId, 'file-1');
  assert.equal(body.metrics.weight, 12.5);
  assert.deepEqual(body.estimate, { total: 9, pricePerUnit: 4.5, quantity: 2 });

  const upload = slant.calls.find((c) => c.url.endsWith('/files/direct-upload'));
  assert.deepEqual(JSON.parse(upload.body), { name: `six-${digest.slice(0, 12)}.stl`, platformId: 'plat-1', ownerId: 'scad-print' });
  assert.ok(env.STL.objects.has(`slant/${digest}.json`));

  await post('/api/slant/estimate', { digest, name: 'six.stl' });
  assert.equal(slant.calls.filter((c) => c.url.endsWith('/files/direct-upload')).length, 1);
  assert.equal(slant.calls.filter((c) => c.url.startsWith('https://s3.example')).length, 1);
});

test('draft, pay, check, and cancel an order', async () => {
  const { call, post, slant } = setup({ secrets: { SLANT_API_KEY: 'sl-test', ORDER_PASSCODE: 'hunter2' } });
  const src = 'cube(7);';
  await call('/api/stl', { method: 'POST', body: src });
  const customer = {
    email: 'me@example.com',
    address: { name: 'Me', line1: '1 Main St', city: 'Brooklyn', state: 'NY', zip: '11201', country: 'us' },
  };
  const items = [{ digest: sha256(src), name: 'seven.stl', filamentId: 'fil-black', quantity: 1 }];

  assert.equal((await post('/api/slant/orders', { customer: { email: 'x' }, items })).status, 400);
  const draft = await post('/api/slant/orders', { customer, items });
  assert.equal(draft.status, 201);
  assert.deepEqual((await draft.json()).order, {
    id: 'SLANT_123', status: 'DRAFT', printingCost: 9, deliveryCost: 5.25, total: 14.25, arriveBy: null, tracking: null,
  });
  const sent = JSON.parse(slant.calls.find((c) => c.method === 'POST' && c.url.endsWith('/orders')).body);
  assert.equal(sent.platformId, 'plat-1');
  assert.equal(sent.customer.details.address.country, 'US');
  assert.deepEqual(sent.items, [{ type: 'PRINT', publicFileServiceId: 'file-1', filamentId: 'fil-black', quantity: 1, name: 'seven.stl' }]);

  assert.equal((await call('/api/slant/orders/SLANT_123/process', { method: 'POST' })).status, 401);
  assert.equal((await call('/api/slant/orders/SLANT_123/process', { method: 'POST', headers: { authorization: 'Bearer nope' } })).status, 401);
  assert.ok(!slant.calls.some((c) => c.method === 'POST' && c.url.endsWith('/orders/SLANT_123')));

  const auth = { authorization: 'Bearer hunter2' };
  const paid = await call('/api/slant/orders/SLANT_123/process', { method: 'POST', headers: auth });
  assert.equal(paid.status, 200);
  assert.equal((await paid.json()).order.status, 'PAID');
  assert.equal((await (await call('/api/slant/orders/SLANT_123', { headers: auth })).json()).order.status, 'PAID');
  assert.deepEqual(await (await call('/api/slant/orders/SLANT_123', { method: 'DELETE', headers: auth })).json(), { canceled: 'SLANT_123' });
});

test('paying is disabled without ORDER_PASSCODE', async () => {
  const { call } = setup({ secrets: { SLANT_API_KEY: 'sl-test' } });
  const resp = await call('/api/slant/orders/SLANT_123/process', { method: 'POST', headers: { authorization: 'Bearer ' } });
  assert.equal(resp.status, 403);
  assert.match((await resp.json()).error, /ORDER_PASSCODE/);
});

test('unknown API routes are JSON 404s', async () => {
  const { call } = setup();
  const resp = await call('/api/nope');
  assert.equal(resp.status, 404);
  assert.match((await resp.json()).error, /no route/);
});
