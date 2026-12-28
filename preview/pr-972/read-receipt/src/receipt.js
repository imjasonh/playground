// Builds and checks receipt links. A receipt link carries the doc, how long the
// reading took, when it finished, and a hash of all three with a secret only
// this page knows.
//
// The secret ships in this file, so anyone who reads the source can forge a
// receipt. The hash stops casual edits to the doc or the time, not a
// determined forger.

const SECRET = '48151623429108';

/**
 * The newest receipt format. Version 1 had no finish time; those links still
 * verify.
 */
const VERSION = '2';

/**
 * @param {!Uint8Array} bytes
 * @return {string} Unpadded base64url.
 */
function toBase64Url(bytes) {
  let binary = '';
  // fromCharCode takes its arguments on the stack, so pass them in chunks.
  for (let i = 0; i < bytes.length; i += 0x8000) {
    binary += String.fromCharCode(...bytes.subarray(i, i + 0x8000));
  }
  return btoa(binary)
    .replace(/\+/g, '-')
    .replace(/\//g, '_')
    .replace(/=+$/, '');
}

/**
 * @param {string} text Base64url, padded or not.
 * @return {!Uint8Array}
 * @throws {!Error} When `text` isn't base64url.
 */
function fromBase64Url(text) {
  if (!/^[A-Za-z0-9_-]*={0,2}$/.test(text)) {
    throw new Error('not base64url');
  }
  const binary = atob(text.replace(/-/g, '+').replace(/_/g, '/'));
  return Uint8Array.from(binary, (c) => c.charCodeAt(0));
}

/**
 * @param {!Uint8Array} bytes
 * @param {!CompressionStream|!DecompressionStream} stream
 * @return {!Promise<!Uint8Array>}
 */
async function pipe(bytes, stream) {
  const out = new Blob([bytes]).stream().pipeThrough(stream);
  return new Uint8Array(await new Response(out).arrayBuffer());
}

/**
 * Compresses Markdown into a string that's safe in a URL fragment.
 * @param {string} markdown
 * @return {!Promise<string>}
 */
export async function encodeDoc(markdown) {
  const bytes = new TextEncoder().encode(markdown);
  return toBase64Url(await pipe(bytes, new CompressionStream('deflate-raw')));
}

/**
 * Reverses `encodeDoc`.
 * @param {string} encoded
 * @return {!Promise<string>}
 * @throws {!Error} When `encoded` isn't a doc from `encodeDoc`.
 */
export async function decodeDoc(encoded) {
  const bytes = await pipe(
    fromBase64Url(encoded),
    new DecompressionStream('deflate-raw'),
  );
  return new TextDecoder('utf-8', {fatal: true}).decode(bytes);
}

/**
 * Hashes the secret and `fields`, one per line.
 * @param {!Array<string|number>} fields
 * @return {!Promise<string>} The first 128 bits of the SHA-256, in hex.
 */
async function proof(fields) {
  const message = [SECRET, ...fields].join('\n');
  const digest = await crypto.subtle.digest(
    'SHA-256',
    new TextEncoder().encode(message),
  );
  return Array.from(new Uint8Array(digest).subarray(0, 16), (b) =>
    b.toString(16).padStart(2, '0'),
  ).join('');
}

/**
 * Hashes a doc, its reading time, and its finish time with the secret.
 * @param {string} markdown
 * @param {number} seconds
 * @param {number} finished Seconds since the epoch.
 * @return {!Promise<string>} The first 128 bits of the SHA-256, in hex.
 */
export function sign(markdown, seconds, finished) {
  return proof([VERSION, seconds, finished, markdown]);
}

/**
 * Builds the fragment of a receipt link, without the leading `#`.
 * @param {string} markdown
 * @param {number} seconds
 * @param {number} finished Seconds since the epoch.
 * @return {!Promise<string>}
 */
export async function receiptFragment(markdown, seconds, finished) {
  const params = new URLSearchParams({
    v: VERSION,
    t: String(seconds),
    f: String(finished),
    p: await sign(markdown, seconds, finished),
    d: await encodeDoc(markdown),
  });
  return params.toString();
}

/**
 * The longest receipt link this page makes, so a link still fits in a chat
 * message.
 */
export const MAX_LINK_LENGTH = 32_000;

const MAX_DIGITS = 15;

/**
 * Measures the longest receipt link `markdown` could get, whatever the times
 * in it.
 * @param {string} base The link before its fragment.
 * @param {string} markdown
 * @return {!Promise<number>}
 */
export async function longestLink(base, markdown) {
  const most = 10 ** MAX_DIGITS - 1;
  return base.length + 1 + (await receiptFragment(markdown, most, most)).length;
}

/**
 * @param {?string} text
 * @return {number} `text` as a whole number, or NaN.
 */
function wholeNumber(text) {
  const digits = new RegExp(`^\\d{1,${MAX_DIGITS}}$`);
  return text && digits.test(text) ? Number(text) : NaN;
}

/**
 * How long a verified receipt's reading took and when it finished. `finished`
 * is null for a version 1 receipt.
 * @typedef {{seconds: number, finished: ?Date}} Reading
 */

/**
 * Reads a receipt from a URL fragment.
 * @param {string} hash `location.hash`, with or without the leading `#`.
 * @return {!Promise<?{markdown: string, reading: ?Reading}>} The receipt, or
 *     null when the fragment has no doc in it. `reading` is null when the
 *     proof doesn't match the doc and times. Throws when the fragment has a
 *     doc that can't be read.
 */
export async function readReceipt(hash) {
  const params = new URLSearchParams(hash.replace(/^#/, ''));
  const doc = params.get('d');
  if (!doc) { return null; }
  const markdown = await decodeDoc(doc);
  const seconds = wholeNumber(params.get('t'));
  const finished = wholeNumber(params.get('f'));
  const version = params.get('v');
  let expected = null;
  if (version === VERSION && !isNaN(seconds) && !isNaN(finished)) {
    expected = await sign(markdown, seconds, finished);
  } else if (version === '1' && !isNaN(seconds)) {
    expected = await proof(['1', seconds, markdown]);
  }
  if (expected === null || params.get('p') !== expected) {
    return {markdown, reading: null};
  }
  return {
    markdown,
    reading: {
      seconds,
      finished: version === VERSION ? new Date(finished * 1000) : null,
    },
  };
}
