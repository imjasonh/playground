// Slant 3D v2 as far as the Worker uses it, as a fetch function. The unit
// tests call it directly; e2e/fake-slant-server.js serves it over HTTP for
// `wrangler dev`.

export const FAKE_ORDER = 'SLANT_123';

// `uploadOrigin` is where the presigned upload URL points; `analysisPolls`
// is how many GET /files/{id} calls see no metrics before analysis is done.
export function createFakeSlant({ uploadOrigin = 'https://s3.example', analysisPolls = 1 } = {}) {
  const calls = [];
  const files = new Map();
  let orderStatus = null;
  const ok = (data, status = 200) => Response.json({ success: true, message: 'ok', data }, { status });
  const order = () => ({ publicId: FAKE_ORDER, status: orderStatus, printingCost: '9.00', deliveryCost: '5.25' });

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
    const fileRoute = path.match(/^\/files\/(file-\d+)(\/estimate)?$/);
    if (fileRoute) {
      const file = files.get(fileRoute[1]);
      if (!file) {
        return Response.json({ success: false, message: 'no such file' }, { status: 404 });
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
      case 'POST /orders':
        orderStatus = 'DRAFT';
        return ok({ order: order() }, 201);
      case `POST /orders/${FAKE_ORDER}`:
        orderStatus = 'PAID';
        return ok({ order: order() });
      case `GET /orders/${FAKE_ORDER}`:
        return ok({ order: order() });
      case `DELETE /orders/${FAKE_ORDER}`:
        orderStatus = 'CANCELLED';
        return ok(null);
      default:
        return Response.json({ success: false, message: `unexpected ${method} ${path}` }, { status: 404 });
    }
  };
  return { fetchFn, calls };
}
