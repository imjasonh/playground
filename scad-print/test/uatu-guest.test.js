// The uatu guest's stand-ins for crypto.subtle and a zip library.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { test } from 'node:test';
import { crc32 as zlibCrc32 } from 'node:zlib';

import { readZip } from '../public/lib/zip.js';
import { sha256 } from '../uatu/guest/sha256.js';
import { crc32, storedZip } from '../uatu/guest/zip_writer.js';

const bytes = (text) => new TextEncoder().encode(text);
const hex = (data) => Buffer.from(data).toString('hex');

// Bytes with no pattern, in every length that pads differently.
const SAMPLES = Array.from({ length: 200 }, (_, n) => (
  Uint8Array.from({ length: n }, (_, i) => (i * 167 + n * 31) & 0xff)
));

test('sha256 matches the FIPS 180-4 examples', () => {
  const examples = {
    '': 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
    abc: 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad',
    abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq:
      '248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1',
  };
  for (const [text, want] of Object.entries(examples)) {
    assert.equal(hex(sha256(bytes(text))), want);
  }
});

test('sha256 and crc32 match Node for every padding length', () => {
  for (const sample of SAMPLES) {
    assert.equal(hex(sha256(sample)), createHash('sha256').update(sample).digest('hex'));
    assert.equal(crc32(sample), zlibCrc32(sample));
  }
});

test('storedZip writes entries that readZip reads', async () => {
  const entries = [{ path: 'a.scad', data: bytes('cube(1);') }, { path: 'd/é.scad', data: bytes('') }];
  const zip = storedZip(entries, { prefix: bytes('#!'), comment: bytes('hi') });
  assert.deepEqual(await readZip(zip.buffer), entries);
});
