// Stripe as far as the Worker uses it, as a fetch function: Checkout
// sessions, refunds, and a stand-in for the hosted checkout page whose Pay
// button sends the signed webhook and then redirects like Stripe does.

import { signWebhook } from '../src/stripe.js';

export const FAKE_WEBHOOK_SECRET = 'whsec_fake';

// `origin` is where the fake checkout page is served. `onWebhook(payload,
// signature)` delivers a webhook to the Worker and returns its Response.
export function createFakeStripe({ origin = 'https://stripe.example', onWebhook = async () => new Response(null) } = {}) {
  const calls = [];
  const sessions = new Map();
  const refunds = [];
  const idempotent = new Map();
  let events = 0;
  const err = (message, status = 400, code = undefined) => Response.json({ error: { message, code } }, { status });
  // Payment intents refunded outside the Worker, such as from the dashboard.
  const refundedElsewhere = new Set();
  // Payment intents whose charge is disputed.
  const disputed = new Set();

  function createSession(form) {
    if (form.get('mode') !== 'payment') {
      return err('mode must be payment');
    }
    const id = `cs_test_${sessions.size + 1}`;
    const session = {
      id,
      object: 'checkout.session',
      status: 'open',
      payment_status: 'unpaid',
      payment_intent: null,
      url: `${origin}/pay/${id}`,
      amount_total: Number(form.get('line_items[0][price_data][unit_amount]')) * Number(form.get('line_items[0][quantity]')),
      currency: form.get('line_items[0][price_data][currency]'),
      customer_email: form.get('customer_email'),
      client_reference_id: form.get('client_reference_id'),
      metadata: { slant_order: form.get('metadata[slant_order]'), scad_print_origin: form.get('metadata[scad_print_origin]') },
      success_url: form.get('success_url'),
      cancel_url: form.get('cancel_url'),
      product: form.get('line_items[0][price_data][product_data][name]'),
    };
    sessions.set(id, session);
    return Response.json(session);
  }

  // Marks a session paid and returns the signed webhook Stripe would send.
  async function pay(id, { type = 'checkout.session.completed', amountTotal } = {}) {
    const session = sessions.get(id);
    session.status = 'complete';
    session.payment_status = 'paid';
    session.payment_intent ??= `pi_test_${id.split('_').at(-1)}`;
    const payload = JSON.stringify({
      id: `evt_test_${++events}`,
      type,
      data: { object: { ...session, amount_total: amountTotal ?? session.amount_total } },
    });
    return { payload, signature: await signWebhook(payload, FAKE_WEBHOOK_SECRET) };
  }

  function checkoutPage(session) {
    const amount = (session.amount_total / 100).toFixed(2);
    return new Response(`<!doctype html>
<html lang="en"><meta charset="utf-8"><title>Fake Stripe Checkout</title>
<body style="font: 16px system-ui; max-width: 30rem; margin: 3rem auto">
<h1>Fake Stripe Checkout</h1>
<p>${session.product} for <strong>$${amount}</strong>, billed to ${session.customer_email}.</p>
<form method="post"><button type="submit">Pay $${amount}</button></form>
<p><a href="${session.cancel_url}">Back to scad-print</a></p>
</body></html>`, { headers: { 'content-type': 'text/html; charset=utf-8' } });
  }

  const fetchFn = async (url, init = {}) => {
    const method = init.method ?? 'GET';
    const u = new URL(url);
    const headers = new Headers(init.headers);
    const body = typeof init.body === 'string' ? init.body : '';
    calls.push({ method, path: u.pathname, auth: headers.get('authorization'), body });

    const page = u.pathname.match(/^\/pay\/(cs_test_\d+)$/);
    if (page) {
      const session = sessions.get(page[1]);
      if (!session) {
        return new Response('no such checkout', { status: 404 });
      }
      if (method === 'GET') {
        return checkoutPage(session);
      }
      if (session.status === 'open') {
        const { payload, signature } = await pay(session.id);
        const resp = await onWebhook(payload, signature);
        if (!resp.ok) {
          return new Response(`webhook failed: ${resp.status} ${await resp.text()}`, { status: 502 });
        }
      }
      return new Response(null, { status: 303, headers: { location: session.success_url.replace('{CHECKOUT_SESSION_ID}', session.id) } });
    }

    if (!headers.get('authorization')?.startsWith('Bearer sk_')) {
      return err('invalid API key', 401);
    }
    const key = headers.get('idempotency-key');
    if (key && idempotent.has(key)) {
      const seen = idempotent.get(key);
      if (seen.body !== body) {
        return err('Keys for idempotent requests can only be used with the same parameters they were first used with.', 400);
      }
      return seen.resp.clone();
    }
    const form = new URLSearchParams(body);
    let resp;
    const get = u.pathname.match(/^\/v1\/checkout\/sessions\/(cs_test_\d+)$/);
    const intent = u.pathname.match(/^\/v1\/payment_intents\/(pi_[\w]+)$/);
    if (method === 'POST' && u.pathname === '/v1/checkout/sessions') {
      resp = createSession(form);
    } else if (method === 'GET' && get) {
      resp = sessions.has(get[1]) ? Response.json(sessions.get(get[1])) : err('no such checkout session', 404);
    } else if (method === 'GET' && intent) {
      const pi = intent[1];
      const refunded = refundedElsewhere.has(pi) || refunds.some((r) => r.payment_intent === pi);
      resp = Response.json({ id: pi, object: 'payment_intent', latest_charge: { id: `ch_${pi}`, refunded, disputed: disputed.has(pi) } });
    } else if (method === 'POST' && u.pathname === '/v1/refunds' && refundedElsewhere.has(form.get('payment_intent'))) {
      resp = err('Charge has already been refunded.', 400, 'charge_already_refunded');
    } else if (method === 'POST' && u.pathname === '/v1/refunds' && disputed.has(form.get('payment_intent'))) {
      resp = err('Charge has been disputed.', 400, 'charge_disputed');
    } else if (method === 'POST' && u.pathname === '/v1/refunds') {
      const refund = { id: `re_test_${refunds.length + 1}`, payment_intent: form.get('payment_intent'), reason: form.get('metadata[reason]') };
      refunds.push(refund);
      resp = Response.json(refund);
    } else {
      resp = err(`unexpected ${method} ${u.pathname}`, 404);
    }
    if (key) {
      idempotent.set(key, { body, resp: resp.clone() });
    }
    return resp;
  };

  return { fetchFn, calls, sessions, refunds, refundedElsewhere, disputed, pay };
}
