// The uatu guest: a WASI command that reads choices from stdin, runs the
// checks they select, and reports what it found on stdout.

/* global Javy */

import { runChecks } from './checks.js';
import { installPlatform } from './platform.js';

function readStdin() {
  const chunks = [];
  for (;;) {
    const chunk = new Uint8Array(4096);
    const n = Javy.IO.readSync(0, chunk);
    if (n <= 0) {
      return chunks;
    }
    chunks.push(...chunk.subarray(0, n));
  }
}

installPlatform();
const report = await runChecks(Uint8Array.from(readStdin()));
console.log(report.lines().join('\n'));
