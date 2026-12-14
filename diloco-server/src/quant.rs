//! Binary wire formats and symmetric `int8` block quantization for DiLoCo.
//!
//! All formats use fixed block/chunk layouts so the Cloudflare Worker outer
//! aggregator can stream arbitrary byte slices directly from R2 via HTTP range
//! reads without ever holding a full 130 MB checkpoint or 16 × 65 MB deltas in
//! its 128 MB memory limit.

/// Number of scalar parameters per symmetric `int8` quantization block.
pub const QUANT_BLOCK_SIZE: usize = 64;

/// Bytes per encoded `int8` quantization block: 2-byte `fp16` scale + 64 `i8` values.
pub const QUANT_BLOCK_BYTES: usize = 2 + QUANT_BLOCK_SIZE;

/// Default number of parameters processed per streaming aggregation chunk
/// (262,144 params = 4,096 blocks = 270 KB in `int8`, 512 KB in `fp16`).
pub const DEFAULT_CHUNK_PARAMS: usize = 262_144;

/// Magic header for `base_v1.bin` (`fp16` weights).
pub const MAGIC_BASE: &[u8; 8] = b"DLCOBASE";
/// Magic header for `delta_i.bin` (symmetric block-quantized `int8` pseudo-gradient).
pub const MAGIC_DELTA: &[u8; 8] = b"DLCODLTA";
/// Magic header for `delta_t.bin` (`fp16` cumulative weight patch relative to `base_v1.bin`).
pub const MAGIC_PATCH: &[u8; 8] = b"DLCOPTCH";

/// Fixed 24-byte header shared by base, delta, and patch binaries:
/// - `[0..8]`   magic
/// - `[8..12]`  u32 LE format version (1)
/// - `[12..16]` u32 LE step number
/// - `[16..24]` u64 LE total parameter count
pub const HEADER_BYTES: usize = 24;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BinaryHeader {
    pub magic: [u8; 8],
    pub format_version: u32,
    pub step: u32,
    pub param_count: u64,
}

impl BinaryHeader {
    pub fn new(magic: [u8; 8], step: u32, param_count: usize) -> Self {
        Self {
            magic,
            format_version: 1,
            step,
            param_count: param_count as u64,
        }
    }

    pub fn encode(&self) -> [u8; HEADER_BYTES] {
        let mut out = [0u8; HEADER_BYTES];
        out[0..8].copy_from_slice(&self.magic);
        out[8..12].copy_from_slice(&self.format_version.to_le_bytes());
        out[12..16].copy_from_slice(&self.step.to_le_bytes());
        out[16..24].copy_from_slice(&self.param_count.to_le_bytes());
        out
    }

    pub fn decode(bytes: &[u8], expected_magic: &[u8; 8]) -> Result<Self, String> {
        if bytes.len() < HEADER_BYTES {
            return Err("binary too short for header".into());
        }
        let mut magic = [0u8; 8];
        magic.copy_from_slice(&bytes[0..8]);
        if &magic != expected_magic {
            return Err(format!("unexpected binary magic: {:?}", magic));
        }
        let format_version = u32::from_le_bytes(bytes[8..12].try_into().unwrap());
        if format_version != 1 {
            return Err(format!("unsupported format version: {format_version}"));
        }
        let step = u32::from_le_bytes(bytes[12..16].try_into().unwrap());
        let param_count = u64::from_le_bytes(bytes[16..24].try_into().unwrap());
        Ok(Self {
            magic,
            format_version,
            step,
            param_count,
        })
    }
}

/// IEEE 754 binary16 (fp16) conversion from `f32` (round-to-nearest-even).
pub fn f32_to_f16(val: f32) -> u16 {
    let bits = val.to_bits();
    let sign = ((bits >> 16) & 0x8000) as u16;
    let exp = ((bits >> 23) & 0xff) as i32;
    let frac = bits & 0x007f_ffff;

    if exp == 255 {
        // Inf or NaN
        return if frac == 0 {
            sign | 0x7c00
        } else {
            sign | 0x7e00 | ((frac >> 13) as u16)
        };
    }

    let new_exp = exp - 127 + 15;
    if new_exp >= 31 {
        // Overflow -> Inf
        return sign | 0x7c00;
    }
    if new_exp <= 0 {
        if new_exp < -10 {
            return sign;
        }
        // Subnormal
        let mant = (frac | 0x0080_0000) >> (14 - new_exp);
        return sign | (mant as u16);
    }

    let rounded_frac = (frac + 0x0000_0fff + ((frac >> 13) & 1)) >> 13;
    if rounded_frac >= 0x400 {
        let bumped_exp = new_exp + 1;
        if bumped_exp >= 31 {
            return sign | 0x7c00;
        }
        return sign | ((bumped_exp as u16) << 10);
    }
    sign | ((new_exp as u16) << 10) | (rounded_frac as u16)
}

/// IEEE 754 binary16 (fp16) conversion to `f32`.
pub fn f16_to_f32(bits: u16) -> f32 {
    let sign = ((bits & 0x8000) as u32) << 16;
    let exp = ((bits >> 10) & 0x1f) as u32;
    let frac = (bits & 0x03ff) as u32;

    let out_bits = if exp == 0 {
        if frac == 0 {
            sign
        } else {
            // Subnormal
            let mut f = frac;
            let mut e: i32 = -14;
            while (f & 0x0400) == 0 {
                f <<= 1;
                e -= 1;
            }
            f &= 0x03ff;
            let f32_exp = ((e + 127) as u32) << 23;
            sign | f32_exp | (f << 13)
        }
    } else if exp == 31 {
        if frac == 0 {
            sign | 0x7f80_0000
        } else {
            sign | 0x7fc0_0000 | (frac << 13)
        }
    } else {
        let f32_exp = (exp + 127 - 15) << 23;
        sign | f32_exp | (frac << 13)
    };
    f32::from_bits(out_bits)
}

/// Encode `fp16` weights (`base_v1.bin` or `delta_t.bin`).
pub fn encode_fp16_blob(magic: &[u8; 8], step: u32, weights: &[f32]) -> Vec<u8> {
    let header = BinaryHeader::new(*magic, step, weights.len());
    let mut out = Vec::with_capacity(HEADER_BYTES + weights.len() * 2);
    out.extend_from_slice(&header.encode());
    for &w in weights {
        out.extend_from_slice(&f32_to_f16(w).to_le_bytes());
    }
    out
}

/// Decode a full `fp16` blob (`base_v1.bin` or `delta_t.bin`).
pub fn decode_fp16_blob(
    bytes: &[u8],
    expected_magic: &[u8; 8],
) -> Result<(BinaryHeader, Vec<f32>), String> {
    let header = BinaryHeader::decode(bytes, expected_magic)?;
    let n = header.param_count as usize;
    let expected_len = HEADER_BYTES + n * 2;
    if bytes.len() != expected_len {
        return Err(format!(
            "fp16 blob length mismatch: got {}, expected {}",
            bytes.len(),
            expected_len
        ));
    }
    Ok((header, decode_fp16_slice(&bytes[HEADER_BYTES..])))
}

/// Decode raw little-endian `fp16` bytes into `f32` values.
pub fn decode_fp16_slice(bytes: &[u8]) -> Vec<f32> {
    bytes
        .as_chunks::<2>()
        .0
        .iter()
        .map(|c| f16_to_f32(u16::from_le_bytes(*c)))
        .collect()
}

/// Encode raw `f32` values into little-endian `fp16` bytes (without header).
pub fn encode_fp16_slice(values: &[f32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(values.len() * 2);
    for &v in values {
        out.extend_from_slice(&f32_to_f16(v).to_le_bytes());
    }
    out
}

/// Byte offset and length for parameter range `[start_param, start_param + count)`
/// inside an `fp16` blob (`base_v1.bin` or `delta_t.bin`).
pub fn fp16_byte_range(start_param: usize, count: usize) -> (u64, u64) {
    let offset = (HEADER_BYTES + start_param * 2) as u64;
    let length = (count * 2) as u64;
    (offset, length)
}

/// Quantize a pseudo-gradient `delta = theta_t - theta_t^(i)` symmetrically to
/// `int8` blocks with per-block `fp16` scales and `quant_clip_sigma` outlier clipping.
pub fn quantize_delta_int8(step: u32, delta: &[f32], clip_sigma: f32) -> Vec<u8> {
    let header = BinaryHeader::new(*MAGIC_DELTA, step, delta.len());
    let num_blocks = delta.len().div_ceil(QUANT_BLOCK_SIZE);
    let mut out = Vec::with_capacity(HEADER_BYTES + num_blocks * QUANT_BLOCK_BYTES);
    out.extend_from_slice(&header.encode());

    // Global sigma clipping threshold to suppress single-worker gradient spikes.
    let mean_sq = if delta.is_empty() {
        0.0
    } else {
        delta.iter().map(|&x| (x as f64) * (x as f64)).sum::<f64>() / (delta.len() as f64)
    };
    let sigma = mean_sq.sqrt() as f32;
    let clip_bound = if sigma > 0.0 && clip_sigma > 0.0 {
        sigma * clip_sigma
    } else {
        f32::INFINITY
    };

    for block in delta.chunks(QUANT_BLOCK_SIZE) {
        let mut max_abs = 0.0f32;
        for &v in block {
            let c = v.clamp(-clip_bound, clip_bound).abs();
            if c > max_abs {
                max_abs = c;
            }
        }
        let scale = if max_abs > 0.0 { max_abs / 127.0 } else { 0.0 };
        let scale_f16 = f32_to_f16(scale);
        let eff_scale = f16_to_f32(scale_f16);
        out.extend_from_slice(&scale_f16.to_le_bytes());

        for i in 0..QUANT_BLOCK_SIZE {
            let q = if i < block.len() && eff_scale > 0.0 {
                let c = block[i].clamp(-clip_bound, clip_bound);
                (c / eff_scale).round().clamp(-127.0, 127.0) as i8
            } else {
                0i8
            };
            out.push(q as u8);
        }
    }
    out
}

/// Byte offset and length for a block-aligned parameter range `[start_param, start_param + count)`
/// inside a quantized `int8` delta blob. `start_param` must be a multiple of `QUANT_BLOCK_SIZE`.
pub fn delta_byte_range(start_param: usize, count: usize) -> Result<(u64, u64), String> {
    if !start_param.is_multiple_of(QUANT_BLOCK_SIZE) {
        return Err(format!(
            "start_param ({start_param}) must be aligned to QUANT_BLOCK_SIZE ({QUANT_BLOCK_SIZE})"
        ));
    }
    let start_block = start_param / QUANT_BLOCK_SIZE;
    let num_blocks = count.div_ceil(QUANT_BLOCK_SIZE);
    let offset = (HEADER_BYTES + start_block * QUANT_BLOCK_BYTES) as u64;
    let length = (num_blocks * QUANT_BLOCK_BYTES) as u64;
    Ok((offset, length))
}

/// Dequantize raw `int8` block bytes (as fetched by an R2 range read) into `count` `f32` values.
pub fn dequantize_delta_chunk(bytes: &[u8], count: usize) -> Result<Vec<f32>, String> {
    let expected_blocks = count.div_ceil(QUANT_BLOCK_SIZE);
    let expected_bytes = expected_blocks * QUANT_BLOCK_BYTES;
    if bytes.len() < expected_bytes {
        return Err(format!(
            "delta chunk too short: got {} bytes, expected {}",
            bytes.len(),
            expected_bytes
        ));
    }
    let mut out = Vec::with_capacity(count);
    for b in 0..expected_blocks {
        let base = b * QUANT_BLOCK_BYTES;
        let scale = f16_to_f32(u16::from_le_bytes([bytes[base], bytes[base + 1]]));
        let remaining = (count - out.len()).min(QUANT_BLOCK_SIZE);
        for i in 0..remaining {
            let q = bytes[base + 2 + i] as i8;
            out.push((q as f32) * scale);
        }
    }
    Ok(out)
}

/// Dequantize a full `delta_i.bin` blob.
pub fn dequantize_delta_int8(bytes: &[u8]) -> Result<(BinaryHeader, Vec<f32>), String> {
    let header = BinaryHeader::decode(bytes, MAGIC_DELTA)?;
    let vals = dequantize_delta_chunk(&bytes[HEADER_BYTES..], header.param_count as usize)?;
    Ok((header, vals))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fp16_roundtrip_preserves_typical_weights() {
        let samples = [0.0f32, -0.0, 1.0, -1.0, 0.015_625, -0.375, 12.5, 1e-4];
        for s in samples {
            let rt = f16_to_f32(f32_to_f16(s));
            assert!((rt - s).abs() <= 1e-2, "s={s} rt={rt}");
        }
    }

    #[test]
    fn int8_delta_roundtrip_and_chunked_range_read() {
        let delta: Vec<f32> = (0..150).map(|i| ((i as f32) - 75.0) * 0.002).collect();
        let encoded = quantize_delta_int8(7, &delta, 4.0);
        let (hdr, decoded) = dequantize_delta_int8(&encoded).unwrap();
        assert_eq!(hdr.step, 7);
        assert_eq!(decoded.len(), delta.len());
        for (a, b) in delta.iter().zip(decoded.iter()) {
            assert!((a - b).abs() < 0.005, "a={a} b={b}");
        }

        // Verify R2-style range read on chunk starting at block boundary 64.
        let (off, len) = delta_byte_range(64, 86).unwrap();
        let slice = &encoded[off as usize..(off + len) as usize];
        let chunk = dequantize_delta_chunk(slice, 86).unwrap();
        assert_eq!(chunk, decoded[64..150]);
    }
}
