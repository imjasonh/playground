// A small zip reader for stored and deflated entries, built on
// DecompressionStream so it runs in the browser and in the Worker alike.
// Zip64 and encrypted archives aren't supported.

const EOCD_SIG = 0x06054b50;
const CDIR_SIG = 0x02014b50;
const LOCAL_SIG = 0x04034b50;

async function inflateRaw(bytes) {
  const stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('deflate-raw'));
  return new Uint8Array(await new Response(stream).arrayBuffer());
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
export async function readZip(buffer, want = () => true, { maxEntryBytes = 1 << 20 } = {}) {
  const bytes = new Uint8Array(buffer);
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const eocd = findEndOfCentralDirectory(view);
  const count = view.getUint16(eocd + 10, true);
  let p = view.getUint32(eocd + 16, true);
  const decoder = new TextDecoder();
  const out = [];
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
    if (view.getUint32(localOffset, true) !== LOCAL_SIG) {
      throw new Error(`${path}: corrupt local header`);
    }
    const start = localOffset + 30 + view.getUint16(localOffset + 26, true) + view.getUint16(localOffset + 28, true);
    const raw = bytes.subarray(start, start + compressedSize);
    let data;
    if (method === 0) {
      data = raw.slice();
    } else if (method === 8) {
      data = await inflateRaw(raw);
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
