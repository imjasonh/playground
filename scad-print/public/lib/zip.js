// A small zip reader for stored and deflated entries, built on
// DecompressionStream so it runs in the browser and in the Worker alike.
// Zip64 and encrypted archives aren't supported.

const EOCD_SIG = 0x06054b50;
const CDIR_SIG = 0x02014b50;
const LOCAL_SIG = 0x04034b50;

// Inflates at most `limit` bytes, so a small entry that claims to be small
// can't expand to fill memory.
async function inflateRaw(bytes, limit, path) {
  const reader = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('deflate-raw')).getReader();
  const out = new Uint8Array(limit);
  let size = 0;
  for (;;) {
    let step;
    try {
      step = await reader.read();
    } catch {
      throw new Error(`${path}: corrupt compressed data`);
    }
    if (step.done) {
      return out.subarray(0, size);
    }
    if (size + step.value.byteLength > limit) {
      await reader.cancel().catch(() => {});
      throw new Error(`${path}: larger than it says it is`);
    }
    out.set(step.value, size);
    size += step.value.byteLength;
  }
}

function findEndOfCentralDirectory(view) {
  const min = Math.max(0, view.byteLength - 22 - 0xffff);
  for (let i = view.byteLength - 22; i >= min; i--) {
    if (view.getUint32(i, true) === EOCD_SIG) {
      return i;
    }
  }
  throw new Error('not a zip file');
}

// Entries for which `want(path)` is true, as [{ path, data: Uint8Array }].
// Throws once more than `maxEntries` are wanted or they add up to more than
// `maxTotalBytes`.
export async function readZip(buffer, want = () => true, { maxEntryBytes = 1 << 20, maxEntries = 500, maxTotalBytes = 16 << 20 } = {}) {
  const bytes = new Uint8Array(buffer);
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const eocd = findEndOfCentralDirectory(view);
  const count = view.getUint16(eocd + 10, true);
  let p = view.getUint32(eocd + 16, true);
  const decoder = new TextDecoder();
  const out = [];
  const starts = new Set();
  let total = 0;
  for (let n = 0; n < count; n++) {
    if (view.getUint32(p, true) !== CDIR_SIG) {
      throw new Error('corrupt zip central directory');
    }
    const flags = view.getUint16(p + 8, true);
    const method = view.getUint16(p + 10, true);
    const compressedSize = view.getUint32(p + 20, true);
    const size = view.getUint32(p + 24, true);
    const nameLen = view.getUint16(p + 28, true);
    const extraLen = view.getUint16(p + 30, true);
    const commentLen = view.getUint16(p + 32, true);
    const localOffset = view.getUint32(p + 42, true);
    const path = decoder.decode(bytes.subarray(p + 46, p + 46 + nameLen));
    p += 46 + nameLen + extraLen + commentLen;

    if (path.endsWith('/') || !want(path)) {
      continue;
    }
    if (flags & 1) {
      throw new Error(`${path}: encrypted zip entries aren't supported`);
    }
    if (size > maxEntryBytes || compressedSize === 0xffffffff) {
      throw new Error(`${path}: larger than ${maxEntryBytes} bytes`);
    }
    if (out.length === maxEntries) {
      throw new Error(`more than ${maxEntries} files in the zip`);
    }
    total += size;
    if (total > maxTotalBytes) {
      throw new Error(`the zip's files add up to more than ${maxTotalBytes} bytes`);
    }
    // Entries that share their data are how a small zip holds a lot.
    if (starts.has(localOffset)) {
      throw new Error(`${path}: shares its data with another entry`);
    }
    starts.add(localOffset);
    if (view.getUint32(localOffset, true) !== LOCAL_SIG) {
      throw new Error(`${path}: corrupt local header`);
    }
    const start = localOffset + 30 + view.getUint16(localOffset + 26, true) + view.getUint16(localOffset + 28, true);
    const raw = bytes.subarray(start, start + compressedSize);
    let data;
    if (method === 0) {
      data = raw.slice();
    } else if (method === 8) {
      data = await inflateRaw(raw, size, path);
    } else {
      throw new Error(`${path}: unsupported zip compression method ${method}`);
    }
    if (data.length !== size) {
      throw new Error(`${path}: size mismatch after decompression`);
    }
    out.push({ path, data });
  }
  return out;
}
