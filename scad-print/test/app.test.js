import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { test } from 'node:test';

import { addressKey, createApp } from '../src/app.js';
import { signWebhook } from '../src/stripe.js';
import { createFakeSlant } from './fake-slant.js';
import { FAKE_WEBHOOK_SECRET, createFakeStripe } from './fake-stripe.js';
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
    const log = files[main].includes('fancy') ? "WARNING: Ignoring unknown module 'fancy' in file a.scad, line 1\nrendered" : 'rendered';
    return { status: 'ok', stl, log, ms: 5 };
  };
  return { render, calls };
}

const PAYMENTS = { SLANT_API_KEY: 'sl-test', STRIPE_SECRET_KEY: 'sk_test_fake', STRIPE_WEBHOOK_SECRET: FAKE_WEBHOOK_SECRET };

function setup({ secrets = {} } = {}) {
  const renderer = fakeRender();
  const slant = createFakeSlant();
  const stripe = createFakeStripe({ onWebhook: (payload, signature) => webhook(payload, signature) });
  const fetchFn = (url, init) => (new URL(url).hostname === 'api.stripe.com' ? stripe : slant).fetchFn(url, init);
  const handle = createApp({ render: renderer.render, openscadVersion: 'test', fetchFn, slantOptions: { pollMs: 0 } });
  const env = { STL: new FakeBucket(), ORDERS: new FakeBucket(), ...secrets };
  const call = (path, init) => handle(new Request(`${BASE}${path}`, init), env);
  const post = (path, body, headers = {}) => call(path, { method: 'POST', headers: { 'content-type': 'application/json', ...headers }, body: JSON.stringify(body) });
  const webhook = (payload, signature) => call('/api/stripe/webhook', { method: 'POST', headers: { 'stripe-signature': signature }, body: payload });
  return { call, handle, post, webhook, sweep: () => handle.scheduled(env), env, renderer, slant, stripe };
}

const CUSTOMER = {
  email: 'me@example.com',
  address: { name: 'Me', line1: '1 Main St', city: 'Brooklyn', state: 'NY', zip: '11201', country: 'us' },
};

// Renders a part and drafts a Slant 3D order for it.
async function quote(t) {
  const src = 'cube(7);';
  await t.call('/api/stl', { method: 'POST', body: src });
  const items = [{ digest: sha256(src), name: 'seven.stl', filamentId: 'fil-black', quantity: 1 }];
  const resp = await t.post('/api/slant/orders', { customer: CUSTOMER, items });
  assert.equal(resp.status, 201, await resp.clone().text());
  const body = await resp.json();
  assert.match(body.token, /^[0-9a-f]{32}$/);
  t.token = body.token;
  return body.order;
}

const startCheckout = (t, token = t.token) => t.post('/api/orders/SLANT_123/checkout', { token });

async function checkout(t) {
  const resp = await startCheckout(t);
  assert.equal(resp.status, 200, await resp.clone().text());
  const { url } = await resp.json();
  return url.split('/').at(-1);
}

async function record(env) {
  return (await env.ORDERS.get('orders/SLANT_123.json')).json();
}

// Lets the next retry take over a claim that a call to Slant 3D may still
// land under.
async function staleClaim(env) {
  const rec = await record(env);
  await env.ORDERS.put('orders/SLANT_123.json', JSON.stringify({ ...rec, claimedAt: new Date(Date.now() - 10 * 60 * 1000).toISOString() }));
}

const slantProcessCalls = (slant) => slant.calls.filter((c) => c.method === 'POST' && c.url.endsWith('/orders/SLANT_123')).length;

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
  assert.deepEqual(config, { openscad: 'test', slant: false, payments: false });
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

test('an STL that Slant 3D no longer has is uploaded again', async () => {
  const { call, post, slant } = setup({ secrets: { SLANT_API_KEY: 'sl-test' } });
  const src = 'cube(8);';
  await call('/api/stl', { method: 'POST', body: src });
  const body = { digest: sha256(src), name: 'eight.stl', filamentId: 'fil-black' };
  assert.equal((await (await post('/api/slant/estimate', body)).json()).fileId, 'file-1');
  slant.files.clear();
  const again = await post('/api/slant/estimate', body);
  assert.equal(again.status, 200, await again.clone().text());
  assert.equal((await again.json()).fileId, 'file-1');
  assert.equal(slant.calls.filter((c) => c.url.endsWith('/files/direct-upload')).length, 2);

  slant.files.clear();
  const draft = await post('/api/slant/orders', { customer: CUSTOMER, items: [{ ...body, quantity: 1 }] });
  assert.equal(draft.status, 201, await draft.clone().text());
  assert.equal(slant.calls.filter((c) => c.url.endsWith('/files/direct-upload')).length, 3);
});

test('a 404 that isn\'t about the file spends no upload', async () => {
  const { call, post, slant } = setup({ secrets: { SLANT_API_KEY: 'sl-test' } });
  const src = 'cube(8);';
  await call('/api/stl', { method: 'POST', body: src });
  const body = { digest: sha256(src), name: 'eight.stl', filamentId: 'fil-black' };
  assert.equal((await post('/api/slant/estimate', body)).status, 200);
  assert.equal((await post('/api/slant/estimate', { ...body, filamentId: 'fil-missing' })).status, 404);
  assert.equal(slant.calls.filter((c) => c.url.endsWith('/files/direct-upload')).length, 1);
});

test('a quote drafts a Slant 3D order and prices it with Stripe fees', async () => {
  const t = setup({ secrets: { ...PAYMENTS, PRICE_MARKUP_PERCENT: '10' } });
  const src = 'cube(7);';
  await t.call('/api/stl', { method: 'POST', body: src });
  const items = [{ digest: sha256(src), name: 'seven.stl', filamentId: 'fil-black', quantity: 1 }];
  assert.equal((await t.post('/api/slant/orders', { customer: { email: 'x' }, items })).status, 400);

  const order = await quote(t);
  // (9.75 * 1.10 + 0.30) / (1 - 0.029), rounded up to the cent.
  assert.deepEqual(order, {
    id: 'SLANT_123', status: 'quoted', items: [{ name: 'seven.stl', quantity: 1, filamentId: 'fil-black' }],
    printingCost: 4.5, deliveryCost: 5.25, slantTotal: 9.75, total: 11.36, serviceFee: 1.61,
    shipTo: { email: 'me@example.com', name: 'Me', line1: '1 Main St', line2: '', city: 'Brooklyn', state: 'NY', zip: '11201', country: 'US' },
    error: null, placedAt: null, slantStatus: null,
  });
  const sent = JSON.parse(t.slant.calls.find((c) => c.method === 'POST' && c.url.endsWith('/orders')).body);
  assert.equal(sent.platformId, 'plat-1');
  assert.equal(sent.customer.details.address.country, 'US');
  assert.deepEqual(sent.items, [{ type: 'PRINT', publicFileServiceId: 'file-1', filamentId: 'fil-black', quantity: 1, name: 'seven.stl' }]);
  assert.equal(slantProcessCalls(t.slant), 0);
});

test('paying through Stripe Checkout places the Slant 3D order once', async () => {
  const t = setup({ secrets: PAYMENTS });
  assert.deepEqual(await (await t.call('/api/config')).json(), { openscad: 'test', slant: true, payments: true });
  await quote(t);
  const session = await checkout(t);
  assert.equal(await checkout(t), session, 'an open checkout is reused');
  assert.equal(t.stripe.sessions.size, 1);

  const created = new URLSearchParams(t.stripe.calls.find((c) => c.path === '/v1/checkout/sessions').body);
  assert.equal(created.get('line_items[0][price_data][unit_amount]'), '1036');
  assert.equal(created.get('customer_email'), 'me@example.com');
  assert.equal(created.get('metadata[slant_order]'), 'SLANT_123');
  assert.equal(created.get('success_url'), `${BASE}/?order=SLANT_123&session={CHECKOUT_SESSION_ID}`);
  assert.equal(t.stripe.calls[0].auth, 'Bearer sk_test_fake');

  assert.equal((await t.call('/api/orders/SLANT_123')).status, 404, 'status needs the checkout session');
  assert.equal((await t.call('/api/orders/SLANT_123?session=cs_test_99')).status, 404);
  const before = await (await t.call(`/api/orders/SLANT_123?session=${session}`)).json();
  assert.equal(before.order.status, 'quoted');

  const { payload, signature } = await t.stripe.pay(session);
  const resp = await t.webhook(payload, signature);
  assert.equal(resp.status, 200, await resp.clone().text());
  assert.equal((await resp.json()).status, 'placed');
  assert.equal(slantProcessCalls(t.slant), 1);

  const after = await (await t.call(`/api/orders/SLANT_123?session=${session}`)).json();
  assert.equal(after.order.status, 'placed');
  assert.equal(after.shipping.status, 'SUBMITTED');
  assert.deepEqual(after.shipping.trackingNumbers, []);

  t.slant.state.orders.set('SLANT_123', 'SHIPPED');
  const shipped = await (await t.call(`/api/orders/SLANT_123?session=${session}`)).json();
  assert.deepEqual(shipped.shipping.trackingNumbers, ['1Z999']);
  assert.equal(shipped.shipping.carrier, 'UPS');
  t.slant.state.orders.set('SLANT_123', 'SUBMITTED');

  assert.equal((await t.webhook(payload, signature)).status, 200, 'a redelivered event is a no-op');
  assert.equal(slantProcessCalls(t.slant), 1);
  assert.equal(t.stripe.refunds.length, 0);
  assert.equal((await startCheckout(t)).status, 409);
});

test('only the tab that asked for a quote can pay for it', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  for (const token of [null, '', 'nope', t.token.replace(/.$/, (c) => (c === '0' ? '1' : '0'))]) {
    assert.equal((await startCheckout(t, token)).status, 404, String(token));
  }
  assert.equal(t.stripe.sessions.size, 0);
});

test('a paid checkout waiting on its webhook is not offered again', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const session = await checkout(t);
  t.stripe.sessions.get(session).status = 'complete';
  const resp = await startCheckout(t);
  assert.equal(resp.status, 409);
  assert.match((await resp.json()).error, /is paid/);
  assert.equal(t.stripe.sessions.size, 1);
});

test('a checkout retried after a failed save gets the same Stripe session', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const put = t.env.ORDERS.put.bind(t.env.ORDERS);
  let fail = true;
  t.env.ORDERS.put = async (key, value, options) => {
    if (fail && key === 'orders/SLANT_123.json' && JSON.parse(value).sessions.length) {
      fail = false;
      return null;
    }
    return put(key, value, options);
  };
  assert.equal((await startCheckout(t)).status, 409);
  const session = await checkout(t);
  assert.equal(t.stripe.sessions.size, 1);
  assert.deepEqual((await record(t.env)).sessions, [session]);
});

test('webhooks with bad signatures change nothing', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const session = await checkout(t);
  const { payload } = await t.stripe.pay(session);
  const forged = await signWebhook(payload, 'whsec_wrong');
  const stale = await signWebhook(payload, FAKE_WEBHOOK_SECRET, Math.floor(Date.now() / 1000) - 600);
  for (const signature of [forged, stale, '', 't=1', 'v1=abc']) {
    const resp = await t.webhook(payload, signature);
    assert.equal(resp.status, 400, signature);
  }
  assert.equal(slantProcessCalls(t.slant), 0);
  assert.equal((await record(t.env)).status, 'quoted');
});

test('events other than a paid checkout are ignored', async () => {
  const t = setup({ secrets: PAYMENTS });
  const payload = JSON.stringify({ type: 'checkout.session.completed', data: { object: { payment_status: 'unpaid' } } });
  const resp = await t.webhook(payload, await signWebhook(payload, FAKE_WEBHOOK_SECRET));
  assert.deepEqual(await resp.json(), { received: true, ignored: 'checkout.session.completed' });
});

test('a payment is refunded when Slant 3D raised its price', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const session = await checkout(t);
  t.slant.state.printingCost = '12.00';
  const { payload, signature } = await t.stripe.pay(session);
  assert.equal((await (await t.webhook(payload, signature)).json()).status, 'refunded');
  assert.equal(slantProcessCalls(t.slant), 0);
  assert.deepEqual(t.stripe.refunds.map((r) => [r.payment_intent, r.reason]), [['pi_test_1', 'slant_order_failed']]);
  const rec = await record(t.env);
  assert.equal(rec.status, 'refunded');
  assert.match(rec.error, /price went up from \$9\.75 to \$17\.25/);
});

test('a payment is refunded when Slant 3D rejects the order', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const session = await checkout(t);
  t.slant.state.failProcess = 'declined';
  const { payload, signature } = await t.stripe.pay(session);
  assert.equal((await (await t.webhook(payload, signature)).json()).status, 'refunded');
  assert.equal(t.stripe.refunds.length, 1);
  assert.match((await record(t.env)).error, /card declined/);
  assert.equal(t.slant.state.orders.get('SLANT_123'), 'CANCELLED', 'canceled so a late call can\'t print it');
  const status = await (await t.call(`/api/orders/SLANT_123?session=${session}`)).json();
  assert.equal(status.order.status, 'refunded');
});

test('a payment that does not match the quote is refunded', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const session = await checkout(t);
  const { payload, signature } = await t.stripe.pay(session, { amountTotal: 100 });
  assert.deepEqual(await (await t.webhook(payload, signature)).json(), { received: true, status: 'refunded' });
  assert.equal(slantProcessCalls(t.slant), 0);
  assert.equal((await record(t.env)).status, 'refunded');
});

test('an order Slant 3D placed but whose answer was lost is not refunded', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const session = await checkout(t);
  t.slant.state.failProcess = 'lost';
  const { payload, signature } = await t.stripe.pay(session);
  assert.equal((await (await t.webhook(payload, signature)).json()).status, 'placed');
  assert.equal(t.stripe.refunds.length, 0);
});

test('while Slant 3D is down a paid order waits for Stripe to retry', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const session = await checkout(t);
  const { payload, signature } = await t.stripe.pay(session);
  for (const failure of [() => { t.slant.state.down = true; }, () => { t.slant.state.failProcess = 'down'; }]) {
    failure();
    assert.equal((await t.webhook(payload, signature)).status, 503);
    assert.equal((await record(t.env)).status, 'placing');
    t.slant.state.down = false;
    t.slant.state.failProcess = null;
    await staleClaim(t.env);
  }
  assert.equal(t.stripe.refunds.length, 0);
  assert.equal((await (await t.webhook(payload, signature)).json()).status, 'placed');
  assert.equal(slantProcessCalls(t.slant), 2);

  // After a day of that, the buyer gets the money back, but only once
  // Slant 3D says the order is still a draft: while it can't be read, it
  // may be printing.
  const t2 = setup({ secrets: PAYMENTS });
  await quote(t2);
  const again = await t2.stripe.pay(await checkout(t2));
  t2.slant.state.down = true;
  assert.equal((await t2.webhook(again.payload, again.signature)).status, 503);
  const rec = await record(t2.env);
  await t2.env.ORDERS.put('orders/SLANT_123.json', JSON.stringify({ ...rec, firstClaimedAt: new Date(Date.now() - 25 * 3600 * 1000).toISOString() }));
  assert.equal((await t2.webhook(again.payload, again.signature)).status, 503);
  assert.equal(t2.stripe.refunds.length, 0);
  t2.slant.state.down = false;
  assert.equal((await (await t2.webhook(again.payload, again.signature)).json()).status, 'refunded');
  assert.match((await record(t2.env)).error, /still listed the order as a draft/);
  assert.equal(slantProcessCalls(t2.slant), 0, 'an order past its day is canceled, not processed');
  assert.equal(t2.slant.state.orders.get('SLANT_123'), 'CANCELLED');
});

test('Slant 3D asking to slow down is retried, not refunded', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const { payload, signature } = await t.stripe.pay(await checkout(t));
  t.slant.state.failProcess = 'busy';
  assert.equal((await t.webhook(payload, signature)).status, 503);
  assert.equal(t.stripe.refunds.length, 0);
  t.slant.state.failProcess = null;
  await staleClaim(t.env);
  assert.equal((await (await t.webhook(payload, signature)).json()).status, 'placed');
});

test('a placed order whose reply lacks costs stays placed', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const { payload, signature } = await t.stripe.pay(await checkout(t));
  t.slant.state.orders.set('SLANT_123', 'SUBMITTED');
  t.slant.state.bare = true;
  assert.equal((await (await t.webhook(payload, signature)).json()).status, 'placed');
  assert.equal(slantProcessCalls(t.slant), 0);
  assert.equal(t.stripe.refunds.length, 0);
});

test('an order reply without a status is never taken as placed', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const { payload, signature } = await t.stripe.pay(await checkout(t));
  t.slant.state.noStatus = true;
  assert.equal((await t.webhook(payload, signature)).status, 503);
  assert.equal(slantProcessCalls(t.slant), 0);
  assert.equal((await record(t.env)).status, 'placing');
  t.slant.state.noStatus = false;
  assert.equal((await (await t.webhook(payload, signature)).json()).status, 'placed');
});

test('a paid order that Slant 3D no longer has is refunded at once', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const { payload, signature } = await t.stripe.pay(await checkout(t));
  t.slant.state.orders.delete('SLANT_123');
  assert.equal((await (await t.webhook(payload, signature)).json()).status, 'refunded');
  assert.match((await record(t.env)).error, /no longer has/);
});

test('a payment already refunded from the dashboard is marked refunded', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const session = await checkout(t);
  const { payload, signature } = await t.stripe.pay(session);
  t.stripe.refundedElsewhere.add(t.stripe.sessions.get(session).payment_intent);
  t.slant.state.failProcess = 'declined';
  assert.equal((await (await t.webhook(payload, signature)).json()).status, 'refunded');
  assert.equal((await record(t.env)).status, 'refunded');
});

test('a Slant 3D status it does not know is retried, in any case', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const { payload, signature } = await t.stripe.pay(await checkout(t));
  t.slant.state.orders.set('SLANT_123', 'ON_HOLD');
  assert.equal((await t.webhook(payload, signature)).status, 503);
  assert.equal((await record(t.env)).status, 'placing');
  t.slant.state.orders.set('SLANT_123', 'printing');
  assert.equal((await (await t.webhook(payload, signature)).json()).status, 'placed');
  assert.equal(slantProcessCalls(t.slant), 0);
  assert.equal(t.stripe.refunds.length, 0);
});

test('Slant 3D canceling an order refunds it', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const { payload, signature } = await t.stripe.pay(await checkout(t));
  t.slant.state.orders.set('SLANT_123', 'CANCELLED');
  assert.equal((await (await t.webhook(payload, signature)).json()).status, 'refunded');
  assert.match((await record(t.env)).error, /marked the order cancelled/);
});

test('a payment refunded or disputed before placing buys no print', async () => {
  for (const mark of ['refundedElsewhere', 'disputed']) {
    const t = setup({ secrets: PAYMENTS });
    await quote(t);
    const session = await checkout(t);
    const { payload, signature } = await t.stripe.pay(session);
    t.stripe[mark].add(t.stripe.sessions.get(session).payment_intent);
    assert.equal((await (await t.webhook(payload, signature)).json()).status, 'refunded');
    assert.equal(slantProcessCalls(t.slant), 0, mark);
    assert.equal(t.stripe.refunds.length, 0, mark);
    assert.equal(t.slant.state.orders.get('SLANT_123'), 'CANCELLED', mark);
  }
});

test('an order stays with Slant 3D until it can be canceled, then goes back', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const session = await checkout(t);
  const { payload, signature } = await t.stripe.pay(session);
  t.stripe.disputed.add(t.stripe.sessions.get(session).payment_intent);
  t.slant.state.failCancel = true;
  assert.equal((await t.webhook(payload, signature)).status, 503);
  assert.notEqual((await record(t.env)).status, 'refunded');
  t.slant.state.failCancel = false;
  await staleClaim(t.env);
  assert.equal((await (await t.webhook(payload, signature)).json()).status, 'refunded');
  assert.equal(t.slant.state.orders.get('SLANT_123'), 'CANCELLED');

  const u = setup({ secrets: PAYMENTS });
  await quote(u);
  u.slant.state.failProcess = 'declined';
  u.slant.state.failCancel = true;
  const paid = await u.stripe.pay(await checkout(u));
  assert.equal((await u.webhook(paid.payload, paid.signature)).status, 503);
  assert.equal(u.stripe.refunds.length, 0, 'no refund while the order might still print');
  u.slant.state.failCancel = false;
  await staleClaim(u.env);
  assert.equal((await (await u.webhook(paid.payload, paid.signature)).json()).status, 'refunded');
});

test('a refund of a disputed payment counts as done', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const session = await checkout(t);
  const { payload, signature } = await t.stripe.pay(session);
  const paymentIntent = t.stripe.sessions.get(session).payment_intent;
  const rec = await record(t.env);
  await t.env.ORDERS.put('orders/SLANT_123.json', JSON.stringify({ ...rec, status: 'refunding', paymentIntent, refundReason: 'slant_order_failed' }));
  t.stripe.disputed.add(paymentIntent);
  assert.equal((await (await t.webhook(payload, signature)).json()).status, 'refunded');
});

test('the sweep reaches orders past its limit on later runs', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const { payload, signature } = await t.stripe.pay(await checkout(t));
  t.slant.state.failProcess = 'down';
  assert.equal((await t.webhook(payload, signature)).status, 503);
  t.slant.state.failProcess = null;
  await staleClaim(t.env);
  for (let i = 0; i < 205; i++) {
    await t.env.ORDERS.put(`orders/SLANT_0${String(i).padStart(3, '0')}.json`, JSON.stringify({ id: `SLANT_0${i}`, status: 'quoted', sessions: [] }));
  }
  await t.sweep();
  assert.equal((await record(t.env)).status, 'placing', 'past the limit on the first run');
  await t.sweep();
  assert.equal((await record(t.env)).status, 'placed');
});

test('the sweep places a paid quote whose webhooks all failed', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  await t.stripe.pay(await checkout(t));
  assert.equal((await record(t.env)).status, 'quoted');
  await t.sweep();
  assert.equal((await record(t.env)).status, 'placed');
  assert.equal(slantProcessCalls(t.slant), 1);
});

test('a checkout from another origin gets its own idempotency key', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  await checkout(t);
  const other = await t.env.ORDERS.get('orders/SLANT_123.json');
  const rec = await other.json();
  await t.env.ORDERS.put('orders/SLANT_123.json', JSON.stringify({ ...rec, sessions: [] }));
  const resp = await t.handle(new Request('https://preview.example/api/orders/SLANT_123/checkout', {
    method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ token: t.token }),
  }), t.env);
  assert.equal(resp.status, 200, await resp.clone().text());
});

test('a 404 from Slant 3D after an attempt is retried for an hour', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const { payload, signature } = await t.stripe.pay(await checkout(t));
  t.slant.state.failProcess = 'down';
  assert.equal((await t.webhook(payload, signature)).status, 503);
  t.slant.state.failProcess = null;
  t.slant.state.orders.delete('SLANT_123');
  await staleClaim(t.env);
  assert.equal((await t.webhook(payload, signature)).status, 503);
  assert.equal(t.stripe.refunds.length, 0);
  const rec = await record(t.env);
  await t.env.ORDERS.put('orders/SLANT_123.json', JSON.stringify({ ...rec, firstClaimedAt: new Date(Date.now() - 2 * 3600 * 1000).toISOString() }));
  assert.equal((await (await t.webhook(payload, signature)).json()).status, 'refunded');
  assert.match((await record(t.env)).error, /no longer has the order/);
});

test('a payment for an order this Worker lost is refunded; another deployment\'s is left alone', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const session = await checkout(t);
  assert.equal(t.stripe.sessions.get(session).metadata.scad_print_origin, BASE);
  const { payload, signature } = await t.stripe.pay(session);
  t.env.ORDERS.objects.clear();
  assert.equal((await (await t.webhook(payload, signature)).json()).refunded, true);
  assert.equal(t.stripe.refunds.length, 1);

  const other = JSON.parse(payload);
  other.data.object.metadata.scad_print_origin = 'https://other.example';
  other.data.object.payment_intent = 'pi_other';
  const body = JSON.stringify(other);
  assert.equal((await (await t.webhook(body, await signWebhook(body, FAKE_WEBHOOK_SECRET))).json()).ignored, 'unknown order');
  assert.equal(t.stripe.refunds.length, 1);
});

test('the sweep finishes stuck orders and refunds ones Slant 3D cancels later', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const { payload, signature } = await t.stripe.pay(await checkout(t));
  t.slant.state.failProcess = 'down';
  assert.equal((await t.webhook(payload, signature)).status, 503);
  t.slant.state.failProcess = null;
  await staleClaim(t.env);
  for (let i = 0; i < 3; i++) {
    await t.env.ORDERS.put(`orders/SLANT_9${i}.json`, JSON.stringify({ id: `SLANT_9${i}`, status: 'quoted', sessions: [] }));
  }
  await t.sweep();
  assert.equal((await record(t.env)).status, 'placed');
  assert.equal((await record(t.env)).slantStatus, 'SUBMITTED');

  t.slant.state.orders.set('SLANT_123', 'SHIPPED');
  await t.sweep();
  assert.equal((await record(t.env)).slantStatus, 'SHIPPED');
  t.slant.state.orders.set('SLANT_123', 'CANCELED');
  await t.sweep();
  assert.equal((await record(t.env)).status, 'placed', 'a shipped order is no longer watched');

  const rec = await record(t.env);
  await t.env.ORDERS.put('orders/SLANT_123.json', JSON.stringify({ ...rec, slantStatus: 'PRINTING' }));
  await t.sweep();
  await t.sweep();
  assert.equal((await record(t.env)).status, 'refunded');
  assert.equal(t.stripe.refunds.length, 1);
  assert.equal(slantProcessCalls(t.slant), 2, 'the failed call and the one that took');
});

test('a bad PRICE_MARKUP_PERCENT stops quotes instead of pricing at cost', async () => {
  const t = setup({ secrets: { ...PAYMENTS, PRICE_MARKUP_PERCENT: '10%' } });
  const src = 'cube(7);';
  await t.call('/api/stl', { method: 'POST', body: src });
  const resp = await t.post('/api/slant/orders', { customer: CUSTOMER, items: [{ digest: sha256(src), name: 'a', filamentId: 'fil-black', quantity: 1 }] });
  assert.equal(resp.status, 503);
  assert.match((await resp.json()).error, /PRICE_MARKUP_PERCENT/);
});

test('a paid checkout without a payment intent places nothing', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const session = await checkout(t);
  const event = { type: 'checkout.session.completed', data: { object: { id: session, payment_status: 'paid', payment_intent: null, amount_total: 1, currency: 'usd', metadata: { slant_order: 'SLANT_123' } } } };
  const payload = JSON.stringify(event);
  assert.equal((await t.webhook(payload, await signWebhook(payload, FAKE_WEBHOOK_SECRET))).status, 400);
  assert.equal(slantProcessCalls(t.slant), 0);
  assert.equal((await record(t.env)).status, 'quoted');
});

test('a payment for an order Slant 3D cancelled is refunded', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const session = await checkout(t);
  t.slant.state.orders.set('SLANT_123', 'CANCELLED');
  const { payload, signature } = await t.stripe.pay(session);
  assert.equal((await (await t.webhook(payload, signature)).json()).status, 'refunded');
  assert.match((await record(t.env)).error, /cancelled/);
});

test('a refund interrupted by a crash is finished, and the order never placed', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const session = await checkout(t);
  const { payload, signature } = await t.stripe.pay(session);
  const rec = await record(t.env);
  await t.env.ORDERS.put('orders/SLANT_123.json', JSON.stringify({ ...rec, status: 'refunding', paymentIntent: 'pi_test_1', refundReason: 'slant_order_failed' }));
  assert.equal((await (await t.webhook(payload, signature)).json()).status, 'refunded');
  assert.equal(slantProcessCalls(t.slant), 0);
  assert.equal(t.stripe.refunds.length, 1);
});

test('payments that are not for a known scad-print order are left alone', async () => {
  const t = setup({ secrets: PAYMENTS });
  for (const metadata of [{}, { slant_order: 'SLANT_999' }]) {
    const payload = JSON.stringify({
      type: 'checkout.session.completed',
      data: { object: { id: 'cs_other', payment_status: 'paid', payment_intent: 'pi_other', amount_total: 500, currency: 'usd', metadata } },
    });
    const resp = await t.webhook(payload, await signWebhook(payload, FAKE_WEBHOOK_SECRET));
    assert.equal(resp.status, 200);
    assert.ok((await resp.json()).ignored);
  }
  assert.equal(t.stripe.refunds.length, 0);
});

test('a Slant 3D order without usable costs is never quoted', async () => {
  for (const printingCost of ['', '$9.00', '0', '-1']) {
    const t = setup({ secrets: PAYMENTS });
    t.slant.state.printingCost = printingCost;
    const src = 'cube(7);';
    await t.call('/api/stl', { method: 'POST', body: src });
    const items = [{ digest: sha256(src), name: 'seven.stl', filamentId: 'fil-black', quantity: 1 }];
    const resp = await t.post('/api/slant/orders', { customer: CUSTOMER, items });
    assert.equal(resp.status, 502, printingCost);
    assert.equal(t.env.ORDERS.objects.has('orders/SLANT_123.json'), false);
  }
});

test('a bad quantity is refused before anything is uploaded', async () => {
  const t = setup({ secrets: PAYMENTS });
  const src = 'cube(7);';
  await t.call('/api/stl', { method: 'POST', body: src });
  const items = [{ digest: sha256(src), name: 'a.stl', filamentId: 'fil-black', quantity: 1 }, { digest: sha256(src), name: 'b.stl', filamentId: 'fil-black', quantity: 0 }];
  assert.equal((await t.post('/api/slant/orders', { customer: CUSTOMER, items })).status, 400);
  assert.equal(t.slant.calls.length, 0);
});

test('a second paid checkout for the same quote is refunded', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const first = await checkout(t);
  t.stripe.sessions.get(first).status = 'expired';
  const second = await checkout(t);
  assert.notEqual(first, second);

  for (const session of [first, second]) {
    const { payload, signature } = await t.stripe.pay(session);
    assert.equal((await t.webhook(payload, signature)).status, 200);
  }
  assert.equal(slantProcessCalls(t.slant), 1);
  assert.deepEqual(t.stripe.refunds.map((r) => [r.payment_intent, r.reason]), [['pi_test_2', 'duplicate_payment']]);
  assert.equal((await record(t.env)).paymentIntent, 'pi_test_1');
});

test('a webhook retried after a crash mid-placement finishes without placing twice', async () => {
  const t = setup({ secrets: PAYMENTS });
  await quote(t);
  const session = await checkout(t);
  const { payload, signature } = await t.stripe.pay(session);
  // The first delivery claimed the order and got Slant 3D to process it,
  // then died before recording that.
  const rec = await record(t.env);
  await t.env.ORDERS.put('orders/SLANT_123.json', JSON.stringify({ ...rec, status: 'placing', paymentIntent: 'pi_test_1', claimedAt: new Date().toISOString() }));
  t.slant.state.orders.set('SLANT_123', 'SUBMITTED');

  assert.equal((await t.webhook(payload, signature)).status, 503, 'a fresh claim makes Stripe retry later');
  const claimed = await record(t.env);
  await t.env.ORDERS.put('orders/SLANT_123.json', JSON.stringify({ ...claimed, claimedAt: new Date(Date.now() - 10 * 60 * 1000).toISOString() }));

  assert.equal((await (await t.webhook(payload, signature)).json()).status, 'placed');
  assert.equal(slantProcessCalls(t.slant), 0);
  assert.equal(t.stripe.refunds.length, 0);
});

test('checkout needs the Stripe secrets', async () => {
  const t = setup({ secrets: { SLANT_API_KEY: 'sl-test' } });
  const order = await quote(t);
  assert.equal(order.total, null);
  const resp = await startCheckout(t);
  assert.equal(resp.status, 503);
  assert.match((await resp.json()).error, /STRIPE_SECRET_KEY/);
  assert.equal((await t.call('/api/stripe/webhook', { method: 'POST', body: '{}' })).status, 503);
  assert.equal((await t.call('/api/orders/SLANT_9/checkout', { method: 'POST' })).status, 503);
});

test('Slant 3D requests are rate limited per address', async () => {
  const t = setup({ secrets: PAYMENTS });
  const keys = [];
  t.env.RATE_LIMIT = { limit: async ({ key }) => ({ success: keys.push(key) < 2 }) };
  const estimate = () => t.post('/api/slant/estimate', { digest: 'nope' }, { 'cf-connecting-ip': '203.0.113.9' });
  assert.equal((await estimate()).status, 400);
  const limited = await estimate();
  assert.equal(limited.status, 429);
  assert.match((await limited.json()).error, /too many/);
  assert.deepEqual(keys, ['203.0.113.9', '203.0.113.9']);
});

test('unknown API routes are JSON 404s', async () => {
  const { call } = setup();
  const resp = await call('/api/nope');
  assert.equal(resp.status, 404);
  assert.match((await resp.json()).error, /no route/);
});

test('warnings about missing parts come back on a cache hit too', async () => {
  const { call } = setup();
  const src = 'cube(1); fancy();';
  for (const cache of ['MISS', 'HIT']) {
    const resp = await call('/api/stl', { method: 'POST', body: src });
    assert.equal(resp.headers.get('x-cache'), cache);
    assert.equal(resp.headers.get('x-scad-warnings'), '1');
  }
  const body = await (await call('/api/render', { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ files: { 'a.scad': src } }) })).json();
  assert.equal(body.results[0].cached, true);
  assert.deepEqual(body.results[0].warnings, ["WARNING: Ignoring unknown module 'fancy' in file a.scad, line 1"]);
});

test('the body limit counts bytes, not the content-length header', async () => {
  const { call, renderer } = setup();
  const chunk = new TextEncoder().encode('x'.repeat(1 << 20));
  let sent = 0;
  const body = new ReadableStream({
    pull(controller) {
      sent++;
      controller.enqueue(chunk);
      if (sent === 12) {
        controller.close();
      }
    },
  });
  const resp = await call('/api/stl', { method: 'POST', body, duplex: 'half' });
  assert.equal(resp.status, 413);
  assert.ok(sent <= 12);
  assert.equal(renderer.calls.length, 0);
});

test('a render request may hold at most 20 models', async () => {
  const { call, renderer } = setup();
  const files = Object.fromEntries(Array.from({ length: 21 }, (_, i) => [`m${i}.scad`, `cube(${i});`]));
  const resp = await call('/api/render', { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ files }) });
  assert.equal(resp.status, 400);
  assert.match((await resp.json()).error, /at most 20/);
  assert.equal(renderer.calls.length, 0);
});

test('renders are rate limited per address and run one at a time', async () => {
  let running = 0;
  let most = 0;
  const handle = createApp({
    openscadVersion: 'test',
    render: async () => {
      most = Math.max(most, ++running);
      await new Promise((resolve) => setTimeout(resolve, 5));
      running--;
      const stl = new Uint8Array(134);
      return { status: 'ok', stl, log: '', ms: 1 };
    },
  });
  const keys = [];
  const env = { STL: new FakeBucket(), RENDER_LIMIT: { limit: async ({ key }) => ({ success: keys.push(key) <= 3 }) } };
  const stl = (src) => handle(new Request(`${BASE}/api/stl`, { method: 'POST', body: src, headers: { 'cf-connecting-ip': '198.51.100.7' } }), env);
  const statuses = (await Promise.all(['cube(1);', 'cube(2);', 'cube(3);', 'cube(4);'].map(stl))).map((r) => r.status);
  assert.deepEqual(statuses, [200, 200, 200, 429]);
  assert.equal(most, 1);
  assert.deepEqual(new Set(keys), new Set(['198.51.100.7']));
});

test('a bug in the Worker is a 500 that says nothing about the code', async () => {
  const { call, env } = setup();
  env.STL.head = async () => {
    throw new TypeError("Cannot read properties of null (reading 'size')");
  };
  const resp = await call('/api/stl', { method: 'POST', body: 'cube(1);' });
  assert.equal(resp.status, 500);
  assert.deepEqual(await resp.json(), { error: 'internal error' });
});

test('names become safe file names, and ./ in a target is the same file', async () => {
  const { call } = setup();
  const resp = await call('/api/stl?name=a%22b', { method: 'POST', body: 'cube(12);' });
  assert.equal(resp.headers.get('content-disposition'), 'attachment; filename="a_b.stl"');
  const render = await call('/api/render', { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ files: { './a.scad': 'cube(1);' }, main: './a.scad' }) });
  assert.equal(render.status, 200, await render.clone().text());
  assert.equal((await render.json()).results[0].path, 'a.scad');
});

test('rate limits key IPv6 clients by their /64', () => {
  assert.equal(addressKey('203.0.113.7'), '203.0.113.7');
  assert.equal(addressKey('2001:DB8:0001:2:3:4:5:6'), '2001:db8:1:2::/64');
  assert.equal(addressKey('2001:db8::1'), '2001:db8:0:0::/64');
  assert.equal(addressKey('2001:db8:1:2::'), '2001:db8:1:2::/64');
});

test('zips together can\'t pass the project size limit', async () => {
  const { call } = setup();
  const big = 'x'.repeat(900 << 10);
  const zip = makeZip(Array.from({ length: 10 }, (_, i) => ({ path: `m${i}.scad`, text: big })));
  const form = new FormData();
  for (let i = 0; i < 2; i++) {
    form.append('file', new File([zip], `p${i}.zip`));
  }
  const resp = await call('/api/render', { method: 'POST', body: form });
  assert.equal(resp.status, 400);
  assert.match((await resp.json()).error, /add up to more than/);
});

test('malformed bodies are 400s, and internal errors don\'t leak', async () => {
  const t = setup({ secrets: PAYMENTS });
  for (const body of ['null', '[1]', '"x"']) {
    const resp = await t.call('/api/render', { method: 'POST', headers: { 'content-type': 'application/json' }, body });
    assert.equal(resp.status, 400, body);
  }
  const src = 'cube(7);';
  await t.call('/api/stl', { method: 'POST', body: src });
  const draft = await t.post('/api/slant/orders', { customer: CUSTOMER, items: [null] });
  assert.equal(draft.status, 400);
  t.env.STL.head = async () => {
    throw new Error('R2 internal detail');
  };
  const resp = await t.call('/api/stl', { method: 'POST', body: src });
  assert.equal(resp.status, 500);
  assert.equal((await resp.json()).error, 'internal error');
});
