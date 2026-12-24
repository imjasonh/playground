// Client for the Slant 3D print API (v2, https://slant3dapi.com/v2/api).
//
// Flow: upload an STL (presigned PUT, then confirm), price it per filament,
// draft an order with a shipping address (prints + shipping, no charge),
// then process the draft, which charges the Slant account's payment method
// and queues the print.

import { timeout } from './timeout.js';

export const SLANT_API = 'https://slant3dapi.com/v2/api';

export class SlantError extends Error {
  constructor(message, status = 502) {
    super(message);
    this.status = status;
  }
}

// Every call gives up after this long, so a hung request can't act after
// another webhook took over its order. Uploads of large STLs get longer.
const REQUEST_TIMEOUT_MS = 20 * 1000;
const UPLOAD_TIMEOUT_MS = 60 * 1000;

const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

export class Slant {
  constructor({ apiKey, platformId = '', fetchFn = fetch, base = SLANT_API, pollMs = 3000 }) {
    if (!apiKey) {
      throw new SlantError('Slant 3D is not configured (no SLANT_API_KEY secret)', 503);
    }
    this.apiKey = apiKey;
    this.platform = platformId;
    this.fetch = fetchFn;
    this.base = base;
    this.pollMs = pollMs;
  }

  async request(method, path, body) {
    const headers = { authorization: `Bearer ${this.apiKey}`, accept: 'application/json' };
    if (body !== undefined) {
      headers['content-type'] = 'application/json';
    }
    const resp = await this.fetch(`${this.base}${path}`, {
      method,
      headers,
      body: body === undefined ? undefined : JSON.stringify(body),
      signal: timeout(REQUEST_TIMEOUT_MS),
    });
    const text = await resp.text();
    let payload = null;
    try {
      payload = text ? JSON.parse(text) : null;
    } catch {
      payload = null;
    }
    if (!resp.ok || payload?.success === false) {
      const detail = payload?.message || payload?.error?.message || payload?.error || text.slice(0, 300) || resp.statusText;
      throw new SlantError(`Slant 3D ${method} ${path}: ${typeof detail === 'string' ? detail : JSON.stringify(detail)}`, resp.status >= 400 && resp.status < 500 ? resp.status : 502);
    }
    return payload && typeof payload === 'object' && 'data' in payload ? payload.data : payload;
  }

  async platformId() {
    if (!this.platform) {
      const platforms = await this.request('GET', '/platforms');
      const list = Array.isArray(platforms) ? platforms : platforms?.platforms ?? [];
      const first = list.find((p) => p.enabled !== false) ?? list[0];
      if (!first?.id) {
        throw new SlantError('no Slant 3D platform: create one on your Slant 3D account page, or set SLANT_PLATFORM_ID', 503);
      }
      this.platform = first.id;
    }
    return this.platform;
  }

  async filaments() {
    const rows = await this.request('GET', '/filaments');
    return (Array.isArray(rows) ? rows : [])
      .filter((f) => f.available !== false)
      .map((f) => ({ id: f.publicId, name: f.name, profile: f.profile, color: f.color, hex: f.hexValue }));
  }

  async uploadStl({ name, bytes, ownerId = 'scad-print' }) {
    const platformId = await this.platformId();
    const slot = await this.request('POST', '/files/direct-upload', { name, platformId, ownerId });
    const signed = new URL(slot.presignedUrl).searchParams.get('X-Amz-SignedHeaders') ?? '';
    const headers = signed.includes('content-type') ? { 'content-type': 'application/octet-stream' } : {};
    const put = await this.fetch(slot.presignedUrl, { method: 'PUT', headers, body: bytes, signal: timeout(UPLOAD_TIMEOUT_MS) });
    if (!put.ok) {
      throw new SlantError(`Slant 3D upload PUT: HTTP ${put.status}`);
    }
    const file = await this.request('POST', '/files/confirm-upload', { filePlaceholder: slot.filePlaceholder });
    return { ...file, publicFileServiceId: file?.publicFileServiceId ?? slot.filePlaceholder.publicFileServiceId, platformId };
  }

  async getFile(fileId) {
    return this.request('GET', `/files/${encodeURIComponent(fileId)}`);
  }

  // Slant analyzes an upload after it's confirmed; the estimate needs that.
  async waitForAnalysis(fileId, attempts = 10) {
    let file = await this.getFile(fileId);
    for (let i = 1; i < attempts && file?.metrics?.weight == null; i++) {
      await sleep(this.pollMs);
      file = await this.getFile(fileId);
    }
    return file;
  }

  async estimate(fileId, { filamentId, quantity = 1 } = {}) {
    const options = { quantity };
    if (filamentId) {
      options.filamentId = filamentId;
    }
    return this.request('POST', `/files/${encodeURIComponent(fileId)}/estimate`, { options });
  }

  async draftOrder({ customer, items }) {
    const platformId = await this.platformId();
    const data = await this.request('POST', '/orders', {
      platformId,
      ownerId: 'scad-print',
      customer: { platformId, details: customer },
      items: items.map((item) => ({
        type: 'PRINT',
        publicFileServiceId: item.fileId,
        filamentId: item.filamentId,
        quantity: item.quantity,
        name: item.name,
      })),
    });
    return data?.order ?? data;
  }

  async processOrder(orderId) {
    const data = await this.request('POST', `/orders/${encodeURIComponent(orderId)}`);
    return data?.order ?? data;
  }

  // Cancels the order and refunds Slant 3D's charge for it. An order that
  // already shipped is only refunded.
  async cancelOrder(orderId) {
    const data = await this.request('DELETE', `/orders/${encodeURIComponent(orderId)}`);
    return data?.order ?? data;
  }

  async getOrder(orderId) {
    const data = await this.request('GET', `/orders/${encodeURIComponent(orderId)}`);
    return data?.order ?? data;
  }
}

function cost(order, field, { positive = false } = {}) {
  const raw = order?.[field];
  const value = typeof raw === 'number' || (typeof raw === 'string' && raw.trim() !== '') ? Number(raw) : NaN;
  if (!Number.isFinite(value) || value < 0 || (positive && value === 0)) {
    throw new SlantError(`Slant 3D returned order ${order?.publicId} without a usable ${field}: ${JSON.stringify(raw)}`);
  }
  return value;
}

// The fields of a Slant order the UI shows. Throws unless both costs are
// present, so an order is never priced from a missing number.
export function summarizeOrder(order) {
  const printing = cost(order, 'printingCost', { positive: true });
  const delivery = cost(order, 'deliveryCost');
  return {
    id: order?.publicId,
    status: order?.status,
    printingCost: printing,
    deliveryCost: delivery,
    total: Math.round((printing + delivery) * 100) / 100,
  };
}
