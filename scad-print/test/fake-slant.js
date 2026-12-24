// Slant 3D v2 as far as the Worker uses it, as a fetch function. The unit
// tests call it directly; e2e/fake-services.js serves it over HTTP for
// `wrangler dev`.

// `uploadOrigin` is where the presigned upload URL points; `analysisPolls`
// is how many GET /files/{id} calls see no metrics before analysis is done.
// A draft's printing cost is the estimate's $4.50 per part unless a test
// sets `state.printingCost` to move it. `state.failProcess` makes placing an
// order fail: 'declined' refuses it, 'lost' places it but answers 502, and
// 'down' answers 502 without placing it, and 'busy' answers 429 without
// placing it. `state.down` fails every order read. `state.bare` leaves the
// costs out of orders that aren't drafts, and `state.noStatus` leaves the
// status out of every order. Order ids start at SLANT_123, and `state.orders` maps each to its
// status.
export function createFakeSlant({ uploadOrigin = 'https://s3.example', analysisPolls = 1 } = {}) {
  const calls = [];
  const files = new Map();
  const state = { orders: new Map(), printingCost: null, failProcess: null, failCancel: false, down: false, bare: false, noStatus: false };
  const parts = new Map();
  const ok = (data, status = 200) => Response.json({ success: true, message: 'ok', data }, { status });
  const order = (id) => {
    const status = state.orders.get(id);
    if (state.bare && status !== 'DRAFT') {
      return { publicId: id, status };
    }
    return {
      publicId: id,
      status: state.noStatus ? undefined : status,
      printingCost: state.printingCost ?? (4.5 * parts.get(id)).toFixed(2),
      deliveryCost: '5.25',
      fulfillment: status === 'SHIPPED'
        ? { status: 'SHIPPED', provider: 'UPS', trackingNumbers: ['1Z999'] }
        : null,
    };
  };

  const fetchFn = async (url, init = {}) => {
    const method = init.method ?? 'GET';
    const u = new URL(url);
    const headers = new Headers(init.headers);
    const body = typeof init.body === 'string' ? init.body : undefined;
    calls.push({ method, url: u.href, auth: headers.get('authorization'), body });
    if (u.pathname.startsWith('/upload/')) {
      return new Response(null, { status: method === 'PUT' ? 200 : 405 });
    }
    const json = body ? JSON.parse(body) : {};
    const path = u.pathname.replace(/^\/v2\/api/, '');
    const orderRoute = path.match(/^\/orders\/(SLANT_\d+)$/);
    if (orderRoute) {
      const id = orderRoute[1];
      if (!state.orders.has(id)) {
        return Response.json({ success: false, message: 'no such order' }, { status: 404 });
      }
      if (state.down) {
        return new Response('bad gateway', { status: 502 });
      }
      if (method === 'GET') {
        return ok({ order: order(id) });
      }
      if (method === 'DELETE') {
        if (state.failCancel) {
          return new Response('bad gateway', { status: 502 });
        }
        if (state.orders.get(id) !== 'SHIPPED') {
          state.orders.set(id, 'CANCELLED');
        }
        return ok(order(id));
      }
      if (state.failProcess === 'declined') {
        return Response.json({ success: false, message: 'card declined' }, { status: 402 });
      }
      if (state.failProcess === 'down') {
        return new Response('bad gateway', { status: 502 });
      }
      if (state.failProcess === 'busy') {
        return Response.json({ success: false, message: 'slow down' }, { status: 429 });
      }
      if (state.orders.get(id) !== 'DRAFT') {
        return Response.json({ success: false, message: `order is ${state.orders.get(id)}` }, { status: 409 });
      }
      state.orders.set(id, 'SUBMITTED');
      if (state.failProcess === 'lost') {
        return new Response('gateway timeout', { status: 504 });
      }
      return ok(order(id));
    }
    const fileRoute = path.match(/^\/files\/(file-\d+)(\/estimate)?$/);
    if (fileRoute) {
      const file = files.get(fileRoute[1]);
      if (!file) {
        return Response.json({ success: false, message: 'no such file' }, { status: 404 });
      }
      if (fileRoute[2] && method === 'POST' && json.options.filamentId === 'fil-missing') {
        return Response.json({ success: false, message: 'no such filament' }, { status: 404 });
      }
      if (fileRoute[2] && method === 'POST') {
        const quantity = json.options.quantity;
        return ok({ total: 4.5 * quantity, pricePerUnit: 4.5, quantity });
      }
      file.polls++;
      const ready = file.polls > analysisPolls;
      return ok({ publicFileServiceId: fileRoute[1], name: file.name, metrics: ready ? { weight: 12.5, x: 10, y: 10, z: 10 } : {} });
    }
    switch (`${method} ${path}`) {
      case 'GET /platforms':
        return ok([{ id: 'plat-1', enabled: true }]);
      case 'GET /filaments':
        return ok([
          { publicId: 'fil-black', name: 'PLA BLACK', profile: 'PLA', color: 'black', hexValue: '#000000', available: true },
          { publicId: 'fil-red', name: 'PLA RED', profile: 'PLA', color: 'red', hexValue: '#d32f2f', available: true },
          { publicId: 'fil-gone', name: 'PLA GOLD', profile: 'PLA', color: 'gold', hexValue: '#ffd700', available: false },
        ]);
      case 'POST /files/direct-upload': {
        const id = `file-${files.size + 1}`;
        files.set(id, { name: json.name, polls: 0 });
        return ok({
          presignedUrl: `${uploadOrigin}/upload/${id}?X-Amz-SignedHeaders=content-type%3Bhost`,
          filePlaceholder: { publicFileServiceId: id, name: json.name },
        });
      }
      case 'POST /files/confirm-upload':
        return ok({ publicFileServiceId: json.filePlaceholder.publicFileServiceId, metrics: {} });
      case 'POST /orders': {
        const id = `SLANT_${123 + state.orders.size}`;
        state.orders.set(id, 'DRAFT');
        parts.set(id, json.items.reduce((n, item) => n + item.quantity, 0));
        return ok({ order: order(id) }, 201);
      }
      default:
        return Response.json({ success: false, message: `unexpected ${method} ${path}` }, { status: 404 });
    }
  };
  return { fetchFn, calls, state, files };
}
