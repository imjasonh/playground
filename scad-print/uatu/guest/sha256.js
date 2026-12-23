// SHA-256 for the guest, because QuickJS has no crypto.subtle.
// test/uatu-guest.test.js checks it against node:crypto.

function firstPrimes(count) {
  const primes = [2];
  for (let n = 3; primes.length < count; n += 2) {
    let i = 0;
    while (primes[i] * primes[i] <= n && n % primes[i] !== 0) {
      i++;
    }
    if (primes[i] * primes[i] > n) {
      primes.push(n);
    }
  }
  return primes;
}

// The first 32 bits of the fractional part of x.
const fraction = (x) => ((x - Math.floor(x)) * 2 ** 32) | 0;

const PRIMES = firstPrimes(64);
const K = PRIMES.map((p) => fraction(Math.cbrt(p)));
const INITIAL = PRIMES.slice(0, 8).map((p) => fraction(Math.sqrt(p)));

function pad(bytes) {
  const padded = new Uint8Array((((bytes.length + 8) >> 6) + 1) << 6);
  padded.set(bytes);
  padded[bytes.length] = 0x80;
  const view = new DataView(padded.buffer);
  view.setUint32(padded.length - 8, Math.floor(bytes.length / 2 ** 29));
  view.setUint32(padded.length - 4, bytes.length << 3);
  return view;
}

export function sha256(bytes) {
  const view = pad(bytes);
  const hash = Int32Array.from(INITIAL);
  // A plain array and local names, because this loop is most of what a run
  // executes and QuickJS reads them faster than typed arrays and globals.
  const k = K;
  const w = new Array(64).fill(0);
  for (let block = 0; block < view.byteLength; block += 64) {
    for (let i = 0; i < 16; i++) {
      w[i] = view.getInt32(block + i * 4);
    }
    for (let i = 16; i < 64; i++) {
      const x = w[i - 15];
      const y = w[i - 2];
      w[i] = (w[i - 16] + w[i - 7]
        + (((x >>> 7) | (x << 25)) ^ ((x >>> 18) | (x << 14)) ^ (x >>> 3))
        + (((y >>> 17) | (y << 15)) ^ ((y >>> 19) | (y << 13)) ^ (y >>> 10))) | 0;
    }
    let [a, b, c, d, e, f, g, h] = hash;
    for (let i = 0; i < 64; i++) {
      const t1 = h + k[i] + w[i] + (g ^ (e & (f ^ g)))
        + (((e >>> 6) | (e << 26)) ^ ((e >>> 11) | (e << 21)) ^ ((e >>> 25) | (e << 7)));
      const t2 = ((a & b) | (c & (a | b)))
        + (((a >>> 2) | (a << 30)) ^ ((a >>> 13) | (a << 19)) ^ ((a >>> 22) | (a << 10)));
      h = g;
      g = f;
      f = e;
      e = (d + t1) | 0;
      d = c;
      c = b;
      b = a;
      a = (t1 + t2) | 0;
    }
    [a, b, c, d, e, f, g, h].forEach((v, i) => {
      hash[i] += v;
    });
  }
  const out = new DataView(new ArrayBuffer(32));
  hash.forEach((v, i) => out.setInt32(i * 4, v));
  return new Uint8Array(out.buffer);
}
