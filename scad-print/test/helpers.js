import { crc32, deflateRawSync } from 'node:zlib';

// A minimal zip writer for fixtures: one local header + data per entry,
// then the central directory and its end record.
export function makeZip(entries) {
  const encoder = new TextEncoder();
  const locals = [];
  const centrals = [];
  let offset = 0;
  for (const { path, text, store = false } of entries) {
    const name = encoder.encode(path);
    const data = encoder.encode(text);
    const body = store ? data : deflateRawSync(data);
    const crc = crc32(data);
    const local = Buffer.alloc(30);
    local.writeUInt32LE(0x04034b50, 0);
    local.writeUInt16LE(20, 4);
    local.writeUInt16LE(store ? 0 : 8, 8);
    local.writeUInt32LE(crc, 14);
    local.writeUInt32LE(body.length, 18);
    local.writeUInt32LE(data.length, 22);
    local.writeUInt16LE(name.length, 26);
    const central = Buffer.alloc(46);
    central.writeUInt32LE(0x02014b50, 0);
    central.writeUInt16LE(20, 4);
    central.writeUInt16LE(20, 6);
    central.writeUInt16LE(store ? 0 : 8, 10);
    central.writeUInt32LE(crc, 16);
    central.writeUInt32LE(body.length, 20);
    central.writeUInt32LE(data.length, 24);
    central.writeUInt16LE(name.length, 28);
    central.writeUInt32LE(offset, 42);
    locals.push(local, name, body);
    centrals.push(central, name);
    offset += local.length + name.length + body.length;
  }
  const cdir = Buffer.concat(centrals);
  const end = Buffer.alloc(22);
  end.writeUInt32LE(0x06054b50, 0);
  end.writeUInt16LE(entries.length, 8);
  end.writeUInt16LE(entries.length, 10);
  end.writeUInt32LE(cdir.length, 12);
  end.writeUInt32LE(offset, 16);
  return Buffer.concat([...locals, cdir, end]);
}

// The slice of the R2 bucket binding the Worker uses, including conditional
// writes on etags.
export class FakeBucket {
  constructor() {
    this.objects = new Map();
    this.version = 0;
  }

  meta(o) {
    return { size: o.bytes.length, customMetadata: o.customMetadata, etag: o.etag, httpEtag: `"${o.etag}"` };
  }

  async put(key, value, { customMetadata = {}, onlyIf } = {}) {
    const current = this.objects.get(key);
    if (onlyIf?.etagMatches !== undefined && current?.etag !== onlyIf.etagMatches) {
      return null;
    }
    const bytes = typeof value === 'string' ? new TextEncoder().encode(value) : new Uint8Array(value);
    const o = { bytes, customMetadata, etag: `v${++this.version}` };
    this.objects.set(key, o);
    return this.meta(o);
  }

  async head(key) {
    const o = this.objects.get(key);
    return o ? this.meta(o) : null;
  }

  async get(key) {
    const o = this.objects.get(key);
    if (!o) {
      return null;
    }
    return {
      ...this.meta(o),
      get body() {
        return new Blob([o.bytes]).stream();
      },
      arrayBuffer: async () => o.bytes.slice().buffer,
      json: async () => JSON.parse(new TextDecoder().decode(o.bytes)),
    };
  }

  // Pages of two keys, so callers have to follow the cursor, which is the
  // last key of the page.
  async list({ prefix = '', cursor, startAfter = '' } = {}) {
    const after = cursor ?? startAfter;
    const keys = [...this.objects.keys()].filter((k) => k.startsWith(prefix) && k > after).sort();
    const objects = keys.slice(0, 2).map((key) => ({ key, ...this.meta(this.objects.get(key)) }));
    const truncated = keys.length > 2;
    return { objects, truncated, cursor: truncated ? objects.at(-1).key : undefined };
  }
}
