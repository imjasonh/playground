// Serve test/fake-slant.js over HTTP so `wrangler dev` can talk to it.
// Usage: node e2e/fake-slant-server.js <port>
import { createServer } from 'node:http';

import { createFakeSlant } from '../test/fake-slant.js';

const port = Number(process.argv[2] ?? 4599);
const origin = `http://127.0.0.1:${port}`;
const { fetchFn } = createFakeSlant({ uploadOrigin: origin, analysisPolls: 0 });

createServer(async (req, res) => {
  const chunks = [];
  for await (const chunk of req) {
    chunks.push(chunk);
  }
  const body = Buffer.concat(chunks);
  const isJson = (req.headers['content-type'] ?? '').includes('json');
  const resp = await fetchFn(`${origin}${req.url}`, {
    method: req.method,
    headers: req.headers,
    body: isJson ? body.toString() : undefined,
  });
  res.writeHead(resp.status, Object.fromEntries(resp.headers));
  res.end(Buffer.from(await resp.arrayBuffer()));
}).listen(port, '127.0.0.1', () => console.log(`fake Slant 3D on ${origin}`));
