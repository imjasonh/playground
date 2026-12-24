// Stripe Checkout for prints: the customer pays scad-print, and scad-print
// pays Slant 3D. Uses the REST API directly (form-encoded), so it runs in
// Workers and Node without the Stripe SDK.

import { timeout } from './timeout.js';

export const STRIPE_API = 'https://api.stripe.com/v1';

// Every call gives up after this long, so a hung request can't act after
// another webhook took over its order.
const REQUEST_TIMEOUT_MS = 20 * 1000;

// Stripe's signature timestamps older than this are replays.
const WEBHOOK_TOLERANCE_S = 300;

export class StripeError extends Error {
  constructor(message, status = 502, code = '') {
    super(message);
    this.status = status;
    this.code = code;
  }
}

// Stripe's form encoding of nested objects: a[b][0][c]=v.
export function formEncode(value, prefix = '', out = new URLSearchParams()) {
  if (value === undefined || value === null) {
    return out;
  }
  if (typeof value === 'object') {
    for (const [k, v] of Object.entries(value)) {
      formEncode(v, prefix ? `${prefix}[${k}]` : k, out);
    }
  } else {
    out.append(prefix, String(value));
  }
  return out;
}

export class Stripe {
  constructor({ secretKey, fetchFn = fetch, base = STRIPE_API }) {
    if (!secretKey) {
      throw new StripeError('payments are not configured (no STRIPE_SECRET_KEY secret)', 503);
    }
    this.secretKey = secretKey;
    this.fetch = fetchFn;
    this.base = base;
  }

  async request(method, path, { params, idempotencyKey } = {}) {
    const headers = { authorization: `Bearer ${this.secretKey}` };
    let body;
    if (params) {
      headers['content-type'] = 'application/x-www-form-urlencoded';
      body = formEncode(params).toString();
    }
    if (idempotencyKey) {
      headers['idempotency-key'] = idempotencyKey;
    }
    const resp = await this.fetch(`${this.base}${path}`, { method, headers, body, signal: timeout(REQUEST_TIMEOUT_MS) });
    const data = await resp.json().catch(() => ({}));
    if (!resp.ok) {
      const message = data?.error?.message ?? `HTTP ${resp.status}`;
      throw new StripeError(`Stripe ${method} ${path}: ${message}`, resp.status >= 400 && resp.status < 500 ? resp.status : 502, data?.error?.code ?? '');
    }
    return data;
  }

  createCheckoutSession(params, idempotencyKey) {
    return this.request('POST', '/checkout/sessions', { params, idempotencyKey });
  }

  getCheckoutSession(id) {
    return this.request('GET', `/checkout/sessions/${encodeURIComponent(id)}`);
  }

  // The payment intent with its latest charge, to see refunds and disputes.
  getPaymentIntent(id) {
    return this.request('GET', `/payment_intents/${encodeURIComponent(id)}?expand[]=latest_charge`);
  }

  refund(paymentIntent, reason) {
    return this.request('POST', '/refunds', {
      params: { payment_intent: paymentIntent, metadata: { reason } },
      idempotencyKey: `refund-${paymentIntent}`,
    });
  }
}

async function hmacHex(secret, message) {
  const enc = new TextEncoder();
  const key = await crypto.subtle.importKey('raw', enc.encode(secret), { name: 'HMAC', hash: 'SHA-256' }, false, ['sign']);
  const sig = new Uint8Array(await crypto.subtle.sign('HMAC', key, enc.encode(message)));
  return [...sig].map((b) => b.toString(16).padStart(2, '0')).join('');
}

// Compares two strings in time that depends only on their length.
export function timingSafeEqual(a, b) {
  if (a.length !== b.length) {
    return false;
  }
  let diff = 0;
  for (let i = 0; i < a.length; i++) {
    diff |= a.charCodeAt(i) ^ b.charCodeAt(i);
  }
  return diff === 0;
}

// The `Stripe-Signature` header for `payload`, as Stripe computes it.
export async function signWebhook(payload, secret, timestamp = Math.floor(Date.now() / 1000)) {
  return `t=${timestamp},v1=${await hmacHex(secret, `${timestamp}.${payload}`)}`;
}

// Returns the event in a webhook request body, or throws a 400 when its
// signature doesn't check out.
export async function verifyWebhook(payload, header, secret, nowS = Math.floor(Date.now() / 1000)) {
  const parts = (header ?? '').split(',').map((p) => p.split('='));
  const timestamp = Number(parts.find(([k]) => k === 't')?.[1]);
  const signatures = parts.filter(([k]) => k === 'v1').map(([, v]) => v ?? '');
  if (!Number.isInteger(timestamp) || signatures.length === 0) {
    throw new StripeError('webhook: malformed Stripe-Signature header', 400);
  }
  if (Math.abs(nowS - timestamp) > WEBHOOK_TOLERANCE_S) {
    throw new StripeError('webhook: signature timestamp outside the tolerance', 400);
  }
  const expected = await hmacHex(secret, `${timestamp}.${payload}`);
  if (!signatures.some((s) => timingSafeEqual(s, expected))) {
    throw new StripeError('webhook: signature does not match', 400);
  }
  return JSON.parse(payload);
}

// What to charge, in cents, so that after Stripe's fee scad-print keeps the
// Slant 3D cost plus its markup. Stripe takes `feePercent` of the charge
// plus `feeCents`.
export function chargeFor(slantCents, { markupPercent = 0, feePercent = 2.9, feeCents = 30 } = {}) {
  if (!Number.isInteger(slantCents) || slantCents < 0) {
    throw new RangeError(`bad Slant 3D cost: ${slantCents}`);
  }
  const keep = slantCents * (1 + markupPercent / 100);
  return Math.ceil((keep + feeCents) / (1 - feePercent / 100));
}
