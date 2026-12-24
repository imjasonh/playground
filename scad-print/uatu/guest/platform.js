// The web APIs that the code under test needs and Javy's QuickJS lacks.

import { sha256 } from './sha256.js';

// A run hashes the same few texts many times, and SHA-256 in QuickJS is slow
// enough that hashing each one again would use up the run's fuel.
const digests = new Map();

async function digest(algorithm, bytes) {
  if (algorithm !== 'SHA-256') {
    throw new Error(`the guest has no ${algorithm}`);
  }
  const key = String.fromCharCode(...bytes);
  if (!digests.has(key)) {
    digests.set(key, sha256(bytes).buffer);
  }
  return digests.get(key);
}

export function installPlatform() {
  globalThis.crypto = { subtle: { digest } };
  // readZip starts inflating with `new Blob`. Without this, a deflated entry
  // would throw a ReferenceError, which the zip checks count as a bug.
  globalThis.Blob = class {
    constructor() {
      throw new Error('the guest has no DecompressionStream');
    }
  };
}
