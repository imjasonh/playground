// Binary wire codec matching `diloco-server/src/quant.rs`:
// - Header (24 bytes): magic[8] + u32 version(1) + u32 step + u64 param_count
// - `DLCOBASE` / `DLCOPTCH`: fp16 little-endian array
// - `DLCODLTA`: block-wise (fp16 scale + 64 × int8) symmetric quantization

export const QUANT_BLOCK_SIZE = 64;
export const QUANT_BLOCK_BYTES = 2 + QUANT_BLOCK_SIZE;
export const HEADER_BYTES = 24;

export const MAGIC_BASE = "DLCOBASE";
export const MAGIC_DELTA = "DLCODLTA";
export const MAGIC_PATCH = "DLCOPTCH";

const textEncoder = new TextEncoder();
const textDecoder = new TextDecoder();

export function f32ToF16(val) {
  const buf = new ArrayBuffer(4);
  const f32 = new Float32Array(buf);
  const u32 = new Uint32Array(buf);
  f32[0] = val;
  const bits = u32[0];
  const sign = (bits >>> 16) & 0x8000;
  const exp = (bits >>> 23) & 0xff;
  const frac = bits & 0x007fffff;

  if (exp === 255) {
    return frac === 0 ? sign | 0x7c00 : sign | 0x7e00 | (frac >>> 13);
  }
  const newExp = exp - 127 + 15;
  if (newExp >= 31) {
    return sign | 0x7c00;
  }
  if (newExp <= 0) {
    if (newExp < -10) {
      return sign;
    }
    const mant = (frac | 0x00800000) >>> (14 - newExp);
    return sign | (mant & 0x03ff);
  }
  const roundedFrac = (frac + 0x00000fff + ((frac >>> 13) & 1)) >>> 13;
  if (roundedFrac >= 0x400) {
    const bumped = newExp + 1;
    return bumped >= 31 ? sign | 0x7c00 : sign | (bumped << 10);
  }
  return sign | (newExp << 10) | roundedFrac;
}

export function f16ToF32(bits) {
  const sign = ((bits & 0x8000) << 16) >>> 0;
  const exp = (bits >>> 10) & 0x1f;
  const frac = bits & 0x03ff;

  let outBits;
  if (exp === 0) {
    if (frac === 0) {
      outBits = sign;
    } else {
      let f = frac;
      let e = -14;
      while ((f & 0x0400) === 0) {
        f <<= 1;
        e -= 1;
      }
      f &= 0x03ff;
      outBits = sign | (((e + 127) << 23) >>> 0) | ((f << 13) >>> 0);
    }
  } else if (exp === 31) {
    outBits = frac === 0 ? sign | 0x7f800000 : sign | 0x7fc00000 | (frac << 13);
  } else {
    outBits = sign | (((exp + 127 - 15) << 23) >>> 0) | ((frac << 13) >>> 0);
  }

  const buf = new ArrayBuffer(4);
  new Uint32Array(buf)[0] = outBits >>> 0;
  return new Float32Array(buf)[0];
}

export function encodeHeader(magic, step, paramCount) {
  const out = new Uint8Array(HEADER_BYTES);
  const view = new DataView(out.buffer);
  out.set(textEncoder.encode(magic).slice(0, 8), 0);
  view.setUint32(8, 1, true);
  view.setUint32(12, step >>> 0, true);
  view.setBigUint64(16, BigInt(paramCount), true);
  return out;
}

export function decodeHeader(bytes, expectedMagic) {
  if (bytes.byteLength < HEADER_BYTES) {
    throw new Error("binary too short for header");
  }
  const magic = textDecoder.decode(bytes.subarray(0, 8));
  if (expectedMagic && magic !== expectedMagic) {
    throw new Error(`unexpected magic: ${magic} (expected ${expectedMagic})`);
  }
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const version = view.getUint32(8, true);
  if (version !== 1) {
    throw new Error(`unsupported format version: ${version}`);
  }
  const step = view.getUint32(12, true);
  const paramCount = Number(view.getBigUint64(16, true));
  return { magic, version, step, paramCount };
}

export function encodeFp16Blob(magic, step, weights) {
  const out = new Uint8Array(HEADER_BYTES + weights.length * 2);
  out.set(encodeHeader(magic, step, weights.length), 0);
  const view = new DataView(out.buffer);
  for (let i = 0; i < weights.length; i++) {
    view.setUint16(HEADER_BYTES + i * 2, f32ToF16(weights[i]), true);
  }
  return out;
}

export function decodeFp16Blob(bytes, expectedMagic) {
  const header = decodeHeader(bytes, expectedMagic);
  const expected = HEADER_BYTES + header.paramCount * 2;
  if (bytes.byteLength !== expected) {
    throw new Error(`fp16 length mismatch: got ${bytes.byteLength}, expected ${expected}`);
  }
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const weights = new Float32Array(header.paramCount);
  for (let i = 0; i < header.paramCount; i++) {
    weights[i] = f16ToF32(view.getUint16(HEADER_BYTES + i * 2, true));
  }
  return { header, weights };
}

export function quantizeDeltaInt8(step, delta, clipSigma = 3.0) {
  const n = delta.length;
  const numBlocks = Math.ceil(n / QUANT_BLOCK_SIZE);
  const out = new Uint8Array(HEADER_BYTES + numBlocks * QUANT_BLOCK_BYTES);
  out.set(encodeHeader(MAGIC_DELTA, step, n), 0);
  const view = new DataView(out.buffer);

  let sumSq = 0;
  for (let i = 0; i < n; i++) sumSq += delta[i] * delta[i];
  const sigma = n > 0 ? Math.sqrt(sumSq / n) : 0;
  const clipBound = sigma > 0 && clipSigma > 0 ? sigma * clipSigma : Infinity;

  for (let b = 0; b < numBlocks; b++) {
    const start = b * QUANT_BLOCK_SIZE;
    const end = Math.min(start + QUANT_BLOCK_SIZE, n);
    let maxAbs = 0;
    for (let i = start; i < end; i++) {
      const c = Math.abs(Math.max(-clipBound, Math.min(clipBound, delta[i])));
      if (c > maxAbs) {
        maxAbs = c;
      }
    }
    const scaleF16 = f32ToF16(maxAbs > 0 ? maxAbs / 127 : 0);
    const effScale = f16ToF32(scaleF16);
    const base = HEADER_BYTES + b * QUANT_BLOCK_BYTES;
    view.setUint16(base, scaleF16, true);
    for (let i = 0; i < QUANT_BLOCK_SIZE; i++) {
      let q = 0;
      if (start + i < end && effScale > 0) {
        const c = Math.max(-clipBound, Math.min(clipBound, delta[start + i]));
        q = Math.max(-127, Math.min(127, Math.round(c / effScale)));
      }
      view.setInt8(base + 2 + i, q);
    }
  }
  return out;
}

export function dequantizeDeltaInt8(bytes) {
  const header = decodeHeader(bytes, MAGIC_DELTA);
  const n = header.paramCount;
  const numBlocks = Math.ceil(n / QUANT_BLOCK_SIZE);
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const out = new Float32Array(n);
  let idx = 0;
  for (let b = 0; b < numBlocks; b++) {
    const base = HEADER_BYTES + b * QUANT_BLOCK_BYTES;
    const scale = f16ToF32(view.getUint16(base, true));
    for (let i = 0; i < QUANT_BLOCK_SIZE && idx < n; i++) {
      out[idx] = view.getInt8(base + 2 + i) * scale;
      idx++;
    }
  }
  return { header, delta: out };
}
