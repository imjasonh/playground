import assert from 'node:assert/strict';
import {describe, it} from 'node:test';

import {
  decodeValue,
  LtxClient,
  LtxError,
  MIN_TXID_HEADER,
  TXID_HEADER,
} from '../src/index.js';

interface Sent {
  url: string;
  headers: Headers;
  body: {sql: string; branch?: string; idempotency_key?: string};
}

/** Answers each request with the next canned response and records it. */
function fakeNode(responses: Array<() => Response>) {
  const sent: Sent[] = [];
  const fetch = async (request: Request) => {
    sent.push({
      url: request.url,
      headers: request.headers,
      body: (await request.json()) as Sent['body'],
    });
    const next = responses.shift();
    assert.ok(next, 'unexpected request');
    return next();
  };
  return {fetch, sent};
}

function ok(txid: number, rows: unknown[][] = [], branch = 'main') {
  return () =>
    new Response(JSON.stringify({columns: ['x'], rows, changes: 0, txid, branch}), {
      headers: {[TXID_HEADER]: String(txid)},
    });
}

function fail(status: number, code: string, txid?: number) {
  return () =>
    new Response(JSON.stringify({code, message: `${code} happened`}), {
      status,
      headers: txid === undefined ? {} : {[TXID_HEADER]: String(txid)},
    });
}

const noSleep = async () => {};

describe('decodeValue', () => {
  it('decodes every wire form', () => {
    assert.equal(decodeValue(null), null);
    assert.equal(decodeValue(7), 7);
    assert.equal(decodeValue(1.5), 1.5);
    assert.equal(decodeValue('text'), 'text');
    assert.equal(decodeValue({$int: '9007199254740993'}), 9007199254740993n);
    assert.equal(decodeValue({$int: '-9223372036854775808'}), -9223372036854775808n);
    assert.equal(decodeValue({$real: 'inf'}), Infinity);
    assert.equal(decodeValue({$real: '-inf'}), -Infinity);
    assert.ok(Number.isNaN(decodeValue({$real: 'nan'})));
    assert.deepEqual(decodeValue({$hex: '00ffA0'}), new Uint8Array([0, 255, 160]));
    assert.deepEqual(decodeValue({$hex: ''}), new Uint8Array());
  });

  it('rejects values the protocol never sends', () => {
    for (const bad of [{$hex: 'abc'}, {$hex: 'zz'}, {$real: '1'}, {$x: '1'}, {a: 1, b: 2}, true, [1]]) {
      assert.throws(() => decodeValue(bad), TypeError, JSON.stringify(bad));
    }
  });
});

describe('LtxClient', () => {
  it('sends queries to /v1/query and decodes rows', async () => {
    const node = fakeNode([ok(3, [[1, {$hex: '0a'}, null]])]);
    const client = new LtxClient({
      url: 'https://db.test/',
      fetch: node.fetch,
      headers: {authorization: 'Bearer t'},
    });
    const result = await client.query('SELECT 1');
    assert.deepEqual(result.rows, [[1, new Uint8Array([10]), null]]);
    assert.equal(result.txid, 3n);
    assert.equal(node.sent[0].url, 'https://db.test/v1/query');
    const {idempotency_key: key, ...rest} = node.sent[0].body;
    assert.deepEqual(rest, {sql: 'SELECT 1'});
    assert.match(key ?? '', /^[0-9a-f-]{36}$/);
    assert.equal(node.sent[0].headers.get('authorization'), 'Bearer t');
    assert.equal(node.sent[0].headers.get('content-type'), 'application/json');
    assert.equal(node.sent[0].headers.get(MIN_TXID_HEADER), null);
  });

  it('sends the highest txid it has seen on each branch', async () => {
    const node = fakeNode([ok(5), ok(2, [], 'feature'), ok(4), ok(9)]);
    const client = new LtxClient({url: 'https://db.test', fetch: node.fetch});
    await client.query('INSERT INTO t VALUES (1)');
    await client.query('SELECT 1', {branch: 'feature'});
    // A node that answers with an older txid doesn't lower what the client asks for.
    await client.query('SELECT 1');
    await client.query('SELECT 1');
    assert.deepEqual(
      node.sent.map((s) => [s.body.branch ?? 'main', s.headers.get(MIN_TXID_HEADER)]),
      [
        ['main', null],
        ['feature', null],
        ['main', '5'],
        ['main', '5'],
      ],
    );
    assert.equal(client.txid(), 9n);
    assert.equal(client.txid('feature'), 2n);
    assert.equal(client.txid('other'), undefined);
  });

  it('files a txid under the branch the answer names', async () => {
    const node = fakeNode([ok(40, [], 'feature'), ok(3)]);
    const client = new LtxClient({url: 'https://db.test', fetch: node.fetch});
    await client.query("PRAGMA ltx_branch = 'feature'; SELECT 1");
    await client.query('SELECT 1');
    assert.equal(node.sent[1].headers.get(MIN_TXID_HEADER), null);
    assert.equal(client.txid('feature'), 40n);
    assert.equal(client.txid(), 3n);
  });

  it('retries retryable errors with growing backoff', async () => {
    const node = fakeNode([
      fail(503, 'stale_read', 1),
      fail(503, 'not_leader'),
      fail(409, 'conflict'),
      fail(503, 'unavailable'),
      ok(7),
    ]);
    const waits: number[] = [];
    const client = new LtxClient({
      url: 'https://db.test',
      fetch: node.fetch,
      backoffMs: 10,
      maxBackoffMs: 25,
      sleep: async (ms) => {
        waits.push(ms);
      },
    });
    const result = await client.query('UPDATE t SET x = 1');
    assert.equal(result.txid, 7n);
    assert.equal(node.sent.length, 5);
    assert.equal(waits.length, 4);
    [10, 20, 25, 25].forEach((ceiling, i) => {
      assert.ok(waits[i] >= 0 && waits[i] <= ceiling, `wait ${i} was ${waits[i]}`);
    });
  });

  it('repeats one idempotency key across the retries of a query', async () => {
    const lost = () => {
      throw new TypeError('fetch failed');
    };
    const node = fakeNode([lost, fail(503, 'unavailable'), ok(7), ok(8)]);
    const client = new LtxClient({url: 'https://db.test', fetch: node.fetch, sleep: noSleep});
    assert.equal((await client.query('INSERT INTO t VALUES (1)')).txid, 7n);
    await client.query('INSERT INTO t VALUES (1)');
    const keys = node.sent.map((s) => s.body.idempotency_key);
    assert.equal(keys[0], keys[1]);
    assert.equal(keys[1], keys[2]);
    assert.notEqual(keys[2], keys[3], 'a new query gets a new key');
  });

  it('sends the idempotency key it is given', async () => {
    const node = fakeNode([ok(3)]);
    const client = new LtxClient({url: 'https://db.test', fetch: node.fetch});
    await client.query('INSERT INTO t VALUES (1)', {idempotencyKey: 'order-42'});
    assert.equal(node.sent[0].body.idempotency_key, 'order-42');
  });

  it('does not retry a request that the caller aborted', async () => {
    const controller = new AbortController();
    const node = fakeNode([
      () => {
        controller.abort();
        throw new DOMException('aborted', 'AbortError');
      },
    ]);
    const client = new LtxClient({url: 'https://db.test', fetch: node.fetch, sleep: noSleep});
    await assert.rejects(
      client.query('SELECT 1', {signal: controller.signal}),
      {name: 'AbortError'},
    );
    assert.equal(node.sent.length, 1);
  });

  it('gives up after its retries', async () => {
    const node = fakeNode([fail(503, 'not_leader'), fail(503, 'not_leader'), fail(503, 'not_leader')]);
    const client = new LtxClient({url: 'https://db.test', fetch: node.fetch, retries: 2, sleep: noSleep});
    await assert.rejects(client.query('INSERT INTO t VALUES (1)'), (e: unknown) => {
      assert.ok(e instanceof LtxError);
      assert.equal(e.code, 'not_leader');
      assert.equal(e.status, 503);
      assert.ok(e.retryable);
      return true;
    });
    assert.equal(node.sent.length, 3);
  });

  it('does not retry errors that would fail again', async () => {
    for (const [status, code] of [
      [400, 'bad_request'],
      [404, 'not_found'],
      [508, 'loop_detected'],
      [500, 'internal'],
    ] as const) {
      const node = fakeNode([fail(status, code)]);
      const client = new LtxClient({url: 'https://db.test', fetch: node.fetch, sleep: noSleep});
      await assert.rejects(client.query('SELEC 1'), {name: 'LtxError', code});
      assert.equal(node.sent.length, 1);
    }
  });

  it('reports a response that is not an ltx-vfs error', async () => {
    const node = fakeNode([() => new Response('no route', {status: 404})]);
    const client = new LtxClient({url: 'https://db.test', fetch: node.fetch, sleep: noSleep});
    await assert.rejects(client.query('SELECT 1'), (e: unknown) => {
      assert.ok(e instanceof LtxError);
      assert.equal(e.code, 'internal');
      assert.equal(e.status, 404);
      assert.match(e.message, /HTTP 404: no route/);
      return true;
    });
  });
});
