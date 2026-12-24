// The web APIs that src/app.js needs and QuickJS lacks, with a virtual
// clock. They cover only what the app uses, and stay in place only while
// `withWeb` runs, so a Node test gets its own globals back.

class Params {
  constructor(query = '') {
    this.pairs = query.split('&').filter(Boolean).map((pair) => pair.split('=').map(decodeURIComponent));
  }

  append(key, value) {
    this.pairs.push([key, value]);
  }

  get(key) {
    return this.pairs.find(([k]) => k === key)?.[1] ?? null;
  }

  toString() {
    return this.pairs.map((pair) => pair.map(encodeURIComponent).join('=')).join('&');
  }
}

class Url {
  constructor(href) {
    const [, origin, pathname, query] = href.match(/^(https?:\/\/[^/?]+)([^?]*)\??(.*)$/);
    this.origin = origin;
    this.pathname = pathname || '/';
    this.searchParams = new Params(query);
  }
}

class Reply {
  constructor(body, { status = 200 } = {}) {
    this.body = body;
    this.status = status;
  }
}

// A keyed checksum in place of HMAC, which would use up the run's fuel. The
// guest signs the webhooks itself, so all it must do is differ between
// messages. Those start with a timestamp and the event's id.
async function sign(algorithm, key, message) {
  let hash = key.length;
  for (let i = 0; i < 40; i++) {
    hash = Math.imul(hash ^ message[i], 0x01000193);
  }
  return new Int32Array([hash]).buffer;
}

export function fakeRequest(method, path, { body, headers = {}, origin = 'https://scad.example' } = {}) {
  const chunks = body === undefined ? [] : [new TextEncoder().encode(body)];
  return {
    method,
    url: `${origin}${path}`,
    headers: { get: (name) => headers[name] ?? null },
    body: { getReader: () => ({ read: async () => ({ done: chunks.length === 0, value: chunks.shift() }) }) },
  };
}

// Runs `use` with the stand-ins. `clock.now` is the time in milliseconds,
// and `clock.sleep(ms, wake)` stands in for setTimeout.
export async function withWeb(clock, use) {
  const RealDate = Date;
  let randoms = 0;
  const standIns = {
    URL: Url,
    URLSearchParams: Params,
    Response: Reply,
    Date: class extends RealDate {
      constructor(...args) {
        super(...(args.length ? args : [clock.now]));
      }

      static now() {
        return clock.now;
      }
    },
    // The scheduler times calls out itself.
    AbortSignal: undefined,
    setTimeout: (wake, ms) => clock.sleep(ms, wake),
    crypto: {
      getRandomValues: (bytes) => bytes.fill(++randoms),
      subtle: { importKey: async (format, key) => key, sign },
    },
    // The app logs what it recovers from; a run reports it as cases.
    console: { ...console, error: () => {} },
  };
  const real = Object.entries(standIns).map(([name, value]) => {
    const was = Object.getOwnPropertyDescriptor(globalThis, name);
    Object.defineProperty(globalThis, name, { value, configurable: true, writable: true });
    return [name, was];
  });
  try {
    return await use();
  } finally {
    for (const [name, was] of real) {
      if (was) {
        Object.defineProperty(globalThis, name, was);
      } else {
        delete globalThis[name];
      }
    }
  }
}
