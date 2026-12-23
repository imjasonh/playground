// Serve the fake Slant 3D and Stripe over HTTP so `wrangler dev` can talk
// to them, and so a browser can pay on the fake checkout page.
// Usage: node e2e/fake-services.js <port> <worker origin>
import { createServer } from 'node:http';

import { createFakeSlant } from '../test/fake-slant.js';
import { createFakeStripe } from '../test/fake-stripe.js';

const port = Number(process.argv[2] ?? 4599);
const worker = process.argv[3] ?? 'http://127.0.0.1:8787';
const origin = `http://127.0.0.1:${port}`;
const slant = createFakeSlant({ uploadOrigin: origin, analysisPolls: 0 });
const stripe = createFakeStripe({
  origin,
  onWebhook: (payload, signature) => fetch(`${worker}/api/stripe/webhook`, {
    method: 'POST',
    headers: { 'content-type': 'application/json', 'stripe-signature': signature },
    body: payload,
  }),
});

createServer(async (req, res) => {
  const chunks = [];
  for await (const chunk of req) {
    chunks.push(chunk);
  }
  const body = Buffer.concat(chunks).toString();
  const type = req.headers['content-type'] ?? '';
  const isStripe = req.url.startsWith('/v1/') || req.url.startsWith('/pay/');
  const resp = await (isStripe ? stripe : slant).fetchFn(`${origin}${req.url}`, {
    method: req.method,
    headers: req.headers,
    body: type.includes('json') || type.includes('form-urlencoded') ? body : undefined,
  });
  res.writeHead(resp.status, Object.fromEntries(resp.headers));
  res.end(Buffer.from(await resp.arrayBuffer()));
}).listen(port, '127.0.0.1', () => console.log(`fake Slant 3D and Stripe on ${origin}, webhooks to ${worker}`));
