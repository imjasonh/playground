/**
 * @fileoverview Client for the ltx-vfs query protocol (`POST /v1/query`).
 *
 * The client remembers the highest transaction ID it has seen on each branch
 * and sends it as `x-ltx-min-txid`, so a query never sees a branch older than
 * an earlier answer did. It retries the errors that the protocol marks
 * retryable, and requests that failed before a response arrived, with
 * exponential backoff and full jitter. Each query carries an idempotency key
 * that every retry of it repeats, so a write whose response was lost applies
 * once and the retry returns the first response.
 */

/** Path of the query endpoint. */
export const QUERY_PATH = '/v1/query';
/** Request header with the lowest transaction ID the answer must reflect. */
export const MIN_TXID_HEADER = 'x-ltx-min-txid';
/** Response header with the branch's transaction ID after the query. */
export const TXID_HEADER = 'x-ltx-txid';

/**
 * A SQL value. Integers within ±(2^53 − 1) are numbers and larger ones are
 * bigints. Blobs are byte arrays.
 */
export type Value = null | number | bigint | string | Uint8Array;

/** The rows of the last statement in a query. */
export interface QueryResult {
  columns: string[];
  rows: Value[][];
  changes: number;
  /** The branch's transaction ID after the query. */
  txid: bigint;
  branch: string;
}

/** Codes that a node puts in an error response. */
export type ErrorCode =
  | 'bad_request'
  | 'not_found'
  | 'stale_read'
  | 'not_leader'
  | 'loop_detected'
  | 'conflict'
  | 'unavailable'
  | 'internal';

const RETRYABLE_CODES: ReadonlySet<ErrorCode> = new Set([
  'stale_read',
  'not_leader',
  'conflict',
  'unavailable',
]);

/** An error response from a node. */
export class LtxError extends Error {
  constructor(
    readonly code: ErrorCode,
    message: string,
    readonly status: number,
  ) {
    super(`${code}: ${message}`);
    this.name = 'LtxError';
  }

  /** Whether the protocol allows sending the same query again. */
  get retryable(): boolean {
    return RETRYABLE_CODES.has(this.code);
  }
}

/** Options for {@link LtxClient}. */
export interface ClientOptions {
  /** Base URL of a node, such as `https://db.example.com`. */
  url: string;
  /**
   * Sends requests. Defaults to the global `fetch`. Pass a service binding's
   * `fetch` to call a Worker directly.
   */
  fetch?: (request: Request) => Promise<Response>;
  /** Headers to send with every request, such as `authorization`. */
  headers?: Record<string, string>;
  /** Retries after the first attempt. Defaults to 4. */
  retries?: number;
  /**
   * Backoff before the first retry, in milliseconds. Doubles each retry.
   * Defaults to 50.
   */
  backoffMs?: number;
  /** Largest backoff, in milliseconds. Defaults to 2000. */
  maxBackoffMs?: number;
  /** Waits between retries. Tests replace it. */
  sleep?: (ms: number) => Promise<void>;
}

/** Options for one query. */
export interface QueryOptions {
  /** Branch to run on. Defaults to `main`. */
  branch?: string;
  /**
   * Key that names this write for 24 hours: up to 128 letters, digits, and
   * `.`, `_`, `:`, or `-`. Defaults to a random UUID. Pass your own to retry
   * a write after this process restarts.
   */
  idempotencyKey?: string;
  signal?: AbortSignal;
}

const DEFAULT_BRANCH = 'main';

/** Sends queries to one ltx-vfs node. */
export class LtxClient {
  private readonly endpoint: string;
  private readonly send: (request: Request) => Promise<Response>;
  private readonly headers: Record<string, string>;
  private readonly retries: number;
  private readonly backoffMs: number;
  private readonly maxBackoffMs: number;
  private readonly sleep: (ms: number) => Promise<void>;
  private readonly txids = new Map<string, bigint>();

  constructor(options: ClientOptions) {
    this.endpoint = options.url.replace(/\/+$/, '') + QUERY_PATH;
    this.send = options.fetch ?? ((request) => fetch(request));
    this.headers = options.headers ?? {};
    this.retries = options.retries ?? 4;
    this.backoffMs = options.backoffMs ?? 50;
    this.maxBackoffMs = options.maxBackoffMs ?? 2000;
    this.sleep =
      options.sleep ?? ((ms) => new Promise((resolve) => setTimeout(resolve, ms)));
  }

  /** Returns the highest transaction ID seen on `branch`. */
  txid(branch = DEFAULT_BRANCH): bigint | undefined {
    return this.txids.get(branch);
  }

  /** Runs `sql` and returns the rows of its last statement. */
  async query(sql: string, options: QueryOptions = {}): Promise<QueryResult> {
    const branch = options.branch ?? DEFAULT_BRANCH;
    const key = options.idempotencyKey ?? crypto.randomUUID();
    for (let attempt = 0; ; attempt++) {
      try {
        return await this.attempt(sql, branch, key, options.signal);
      } catch (e) {
        if (!(e instanceof LtxError) || !e.retryable || attempt >= this.retries) {
          throw e;
        }
        const ceiling = Math.min(this.maxBackoffMs, this.backoffMs * 2 ** attempt);
        await this.sleep(Math.random() * ceiling);
      }
    }
  }

  private async attempt(
    sql: string,
    branch: string,
    idempotencyKey: string,
    signal: AbortSignal | undefined,
  ): Promise<QueryResult> {
    const headers: Record<string, string> = {
      ...this.headers,
      'content-type': 'application/json',
    };
    const seen = this.txids.get(branch);
    if (seen !== undefined) {
      headers[MIN_TXID_HEADER] = seen.toString();
    }
    const body = JSON.stringify(
      branch === DEFAULT_BRANCH
        ? {sql, idempotency_key: idempotencyKey}
        : {sql, branch, idempotency_key: idempotencyKey},
    );
    let response: Response;
    let text: string;
    try {
      response = await this.send(
        new Request(this.endpoint, {method: 'POST', headers, body, signal}),
      );
      text = await response.text();
    } catch (e) {
      if (signal?.aborted) {
        throw e;
      }
      // The node may have run the query; the idempotency key makes a retry safe.
      throw new LtxError('unavailable', `request failed: ${String(e)}`, 0);
    }
    if (!response.ok) {
      throw errorFromResponse(response.status, text);
    }
    const result = decodeResult(JSON.parse(text), response.headers.get(TXID_HEADER));
    this.remember(result.branch, result.txid);
    return result;
  }

  private remember(branch: string, txid: bigint) {
    const seen = this.txids.get(branch);
    if (seen === undefined || txid > seen) {
      this.txids.set(branch, txid);
    }
  }
}

function errorFromResponse(status: number, text: string): LtxError {
  try {
    const body = JSON.parse(text) as {code?: unknown; message?: unknown};
    if (typeof body.code === 'string' && typeof body.message === 'string') {
      return new LtxError(body.code as ErrorCode, body.message, status);
    }
  } catch {
    // Not an ltx-vfs error body; report the status below.
  }
  return new LtxError('internal', `HTTP ${status}: ${text.slice(0, 200)}`, status);
}

interface WireResult {
  columns: string[];
  rows: unknown[][];
  changes: number;
  txid: number;
  branch: string;
}

function decodeResult(body: WireResult, txidHeader: string | null): QueryResult {
  return {
    columns: body.columns,
    rows: body.rows.map((row) => row.map(decodeValue)),
    changes: body.changes,
    txid: BigInt(txidHeader?.trim() || body.txid),
    branch: body.branch,
  };
}

/** Decodes one SQL value from its JSON form. */
export function decodeValue(value: unknown): Value {
  if (value === null || typeof value === 'number' || typeof value === 'string') {
    return value;
  }
  if (typeof value === 'object') {
    const entries = Object.entries(value);
    if (entries.length === 1 && typeof entries[0][1] === 'string') {
      const [tag, text] = entries[0] as [string, string];
      switch (tag) {
        case '$int':
          return BigInt(text);
        case '$real':
          return decodeReal(text);
        case '$hex':
          return decodeHex(text);
        default:
          break;
      }
    }
  }
  throw new TypeError(`not a SQL value: ${JSON.stringify(value)}`);
}

function decodeReal(text: string): number {
  switch (text) {
    case 'inf':
      return Infinity;
    case '-inf':
      return -Infinity;
    case 'nan':
      return NaN;
    default:
      throw new TypeError(`bad $real ${JSON.stringify(text)}`);
  }
}

function decodeHex(text: string): Uint8Array {
  if (text.length % 2 !== 0 || !/^[0-9a-fA-F]*$/.test(text)) {
    throw new TypeError(`bad $hex ${JSON.stringify(text)}`);
  }
  const bytes = new Uint8Array(text.length / 2);
  for (let i = 0; i < bytes.length; i++) {
    bytes[i] = parseInt(text.slice(2 * i, 2 * i + 2), 16);
  }
  return bytes;
}
