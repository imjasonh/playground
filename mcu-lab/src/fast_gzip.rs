//! High-throughput RV32IMC-optimized DEFLATE / GZIP decompressor and Slice-by-4 CRC32.
//!
//! Designed for ESP32-C3 (160 MHz RV32IMC, 400 KiB internal SRAM, 16 KiB flash cache):
//! - IRAM execution (`#[cfg_attr(target_os = "espidf", link_section = ".iram1")]`)
//!   keeps the hot decode loop and tree builder out of the 16 KiB SPI flash cache.
//! - Branchless 64-bit bit-buffer refill using unaligned 64-bit loads.
//! - 10-bit packed primary Huffman lookup tables (4 KiB each in DRAM) with flat
//!   secondary subtables for 11..=15-bit codes and branchless double-literal SWAR
//!   packing (`len1 + len2 <= 10`).
//! - Word-wide LZ77 match copy (`distance >= 4`), `distance == 1` RLE blast, and
//!   `distance == 2`/`3` SWAR pattern fills.
//! - Slice-by-4 CRC32 (4 KiB table in DRAM).

#![allow(clippy::missing_safety_doc)]

/// Primary Huffman table bit width (10 bits = 1024 entries = 4 KiB per table).
const TABLE_BITS: u32 = 10;
const TABLE_SIZE: usize = 1 << TABLE_BITS;
const TABLE_MASK: u64 = (TABLE_SIZE as u64) - 1;

/// Maximum subtable entries needed for 15-bit canonical DEFLATE codes with a 10-bit root.
const MAX_SUBTABLE_ENTRIES: usize = 512;

/// Required readable zero-padding at the end of `input` so unaligned 64-bit refills never fault.
pub const INPUT_PADDING: usize = 8;
/// Required writable scratch padding at the end of `output` so unaligned word-wide copies never overflow.
pub const OUTPUT_PADDING: usize = 16;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InflateError {
    InvalidHeader,
    UnsupportedCompression,
    CorruptStream,
    OutputBufferTooSmall,
    InputTruncated,
    ChecksumMismatch,
    LengthMismatch,
}

/// Entry encoding in `u32`:
/// - Bits `0..=15`:
///   - `FLAG_LITERAL` (single): literal byte in `0..=7`, `0` in `8..=15`
///   - `FLAG_LITERAL | FLAG_DOUBLE_LIT`: `lit0 | (lit1 << 8)`
///   - `FLAG_SUBTABLE`: subtable start index
///   - length/distance: base length or base distance
/// - Bits `16..=20`: bit length consumed (1..=15; for double-lit, `l1 + l2 <= 10`; for subtable ptr, `TABLE_BITS`)
/// - Bits `21..=24`: extra bits count (0..=13; for subtable ptr, subtable bit width)
/// - Bit `25`: `1` = Literal symbol (single or double)
/// - Bit `26`: `1` = End-of-block (symbol 256)
/// - Bit `27`: `1` = Subtable pointer
/// - Bit `28`: `1` = Double literal (paired with `FLAG_LITERAL`; emits 2 bytes)
const FLAG_LITERAL: u32 = 1 << 25;
const FLAG_EOB: u32 = 1 << 26;
const FLAG_SUBTABLE: u32 = 1 << 27;
const FLAG_DOUBLE_LIT: u32 = 1 << 28;

/// Precomputed Slice-by-4 CRC32 tables (4 KiB total, placed in DRAM on ESP-IDF).
#[cfg_attr(target_os = "espidf", link_section = ".dram1")]
static CRC32_TABLES: [[u32; 256]; 4] = {
    let mut tables = [[0u32; 256]; 4];
    let mut i = 0;
    while i < 256 {
        let mut crc = i as u32;
        let mut k = 0;
        while k < 8 {
            crc = if (crc & 1) != 0 {
                (crc >> 1) ^ 0xEDB8_8320
            } else {
                crc >> 1
            };
            k += 1;
        }
        tables[0][i] = crc;
        i += 1;
    }
    let mut t = 1;
    while t < 4 {
        let mut i = 0;
        while i < 256 {
            let prev = tables[t - 1][i];
            tables[t][i] = (prev >> 8) ^ tables[0][(prev & 0xFF) as usize];
            i += 1;
        }
        t += 1;
    }
    tables
};

/// Fast Slice-by-4 CRC32 pinned to IRAM (~0.8 cycles/byte on RV32IMC).
#[inline(always)]
#[cfg_attr(target_os = "espidf", link_section = ".iram1")]
pub unsafe fn crc32_fast(mut crc: u32, mut ptr: *const u8, len: usize) -> u32 {
    crc = !crc;
    let end = ptr.add(len);
    let end4 = ptr.add(len & !3);

    while ptr < end4 {
        let word = (ptr as *const u32).read_unaligned().to_le() ^ crc;
        crc = CRC32_TABLES[3][(word & 0xFF) as usize]
            ^ CRC32_TABLES[2][((word >> 8) & 0xFF) as usize]
            ^ CRC32_TABLES[1][((word >> 16) & 0xFF) as usize]
            ^ CRC32_TABLES[0][(word >> 24) as usize];
        ptr = ptr.add(4);
    }

    while ptr < end {
        let idx = ((crc ^ (*ptr as u32)) & 0xFF) as usize;
        crc = (crc >> 8) ^ CRC32_TABLES[0][idx];
        ptr = ptr.add(1);
    }

    !crc
}

/// Safe Slice-by-4 CRC32 wrapper.
#[inline]
pub fn crc32_slice4(data: &[u8]) -> u32 {
    // SAFETY: `data.as_ptr()` is valid for `data.len()` bytes.
    unsafe { crc32_fast(0, data.as_ptr(), data.len()) }
}

/// Reusable workspace (~12 KiB) to avoid stack overflow or repeated allocation.
/// Allocate on the heap (`Box::new`) or in a DRAM static for single-cycle lookups.
#[repr(C, align(4))]
pub struct InflateWorkspace {
    litlen_table: [u32; TABLE_SIZE + MAX_SUBTABLE_ENTRIES],
    dist_table: [u32; TABLE_SIZE + MAX_SUBTABLE_ENTRIES],
}

impl InflateWorkspace {
    pub const fn new() -> Self {
        Self {
            litlen_table: [0; TABLE_SIZE + MAX_SUBTABLE_ENTRIES],
            dist_table: [0; TABLE_SIZE + MAX_SUBTABLE_ENTRIES],
        }
    }
}

impl Default for InflateWorkspace {
    fn default() -> Self {
        Self::new()
    }
}

/// Length base and extra bits tables (symbols 257..=285).
#[cfg_attr(target_os = "espidf", link_section = ".dram1")]
static LENGTH_BASE: [u16; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
#[cfg_attr(target_os = "espidf", link_section = ".dram1")]
static LENGTH_EXTRA: [u8; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];

/// Distance base and extra bits tables (codes 0..=29).
#[cfg_attr(target_os = "espidf", link_section = ".dram1")]
static DIST_BASE: [u16; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];
#[cfg_attr(target_os = "espidf", link_section = ".dram1")]
static DIST_EXTRA: [u8; 30] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];

/// Order of code length alphabet symbols in dynamic Huffman headers.
#[cfg_attr(target_os = "espidf", link_section = ".dram1")]
static CL_ORDER: [usize; 19] = [
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
];

/// Pure-register SWAR bit-reversal (compensates for lack of RV32B `brev8` without DRAM LUT loads).
#[inline(always)]
fn reverse_bits_swar(mut x: u32, len: u32) -> u32 {
    x = ((x & 0x5555_5555) << 1) | ((x >> 1) & 0x5555_5555);
    x = ((x & 0x3333_3333) << 2) | ((x >> 2) & 0x3333_3333);
    x = ((x & 0x0F0F_0F0F) << 4) | ((x >> 4) & 0x0F0F_0F0F);
    x = ((x & 0x00FF_00FF) << 8) | ((x >> 8) & 0x00FF_00FF);
    x >> (16 - len)
}

/// Builds a 10-bit root + flat subtable canonical Huffman decoder using counting sort.
///
/// When `enable_double_lit` is true, also packs pairs of short literals (`l1 + l2 <= TABLE_BITS`)
/// into single root table entries with `FLAG_LITERAL | FLAG_DOUBLE_LIT`.
#[cfg_attr(target_os = "espidf", link_section = ".iram1")]
fn build_huffman_table(
    lengths: &[u8],
    is_litlen: bool,
    enable_double_lit: bool,
    table: &mut [u32; TABLE_SIZE + MAX_SUBTABLE_ENTRIES],
) -> Result<(), InflateError> {
    let mut count = [0u16; 16];
    let mut max_len = 0usize;

    for &len in lengths {
        if len > 0 {
            let l = len as usize;
            if l > 15 {
                return Err(InflateError::CorruptStream);
            }
            count[l] += 1;
            if l > max_len {
                max_len = l;
            }
        }
    }

    // Handle empty table (e.g. dynamic block with 0 distance codes).
    if max_len == 0 {
        table[..TABLE_SIZE].fill(FLAG_EOB | (1 << 16));
        return Ok(());
    }

    let mut next_code = [0u32; 16];
    let mut code = 0u32;
    let mut left = 1i32;
    for bits in 1..=15 {
        code = (code + count[bits - 1] as u32) << 1;
        next_code[bits] = code;
        left = (left << 1) - (count[bits] as i32);
        if left < 0 {
            return Err(InflateError::CorruptStream);
        }
    }

    let mut subtable_offset = TABLE_SIZE;

    // Pre-allocate subtables for root prefixes that overflow TABLE_BITS.
    if max_len > TABLE_BITS as usize {
        let mut prefix_max_len = [0u8; TABLE_SIZE];
        let mut temp_next_code = next_code;

        for &len in lengths {
            let l = len as usize;
            if l > TABLE_BITS as usize {
                let c = temp_next_code[l];
                temp_next_code[l] += 1;
                let rev = reverse_bits_swar(c, l as u32) as usize;
                let root_idx = rev & (TABLE_SIZE - 1);
                if len > prefix_max_len[root_idx] {
                    prefix_max_len[root_idx] = len;
                }
            }
        }

        for (root_idx, &m) in prefix_max_len.iter().enumerate() {
            if m > 0 {
                let sub_bits = (m as u32) - TABLE_BITS;
                let sub_size = 1usize << sub_bits;
                if subtable_offset + sub_size > table.len() {
                    return Err(InflateError::CorruptStream);
                }
                table[root_idx] = FLAG_SUBTABLE
                    | (subtable_offset as u32)
                    | (TABLE_BITS << 16)
                    | (sub_bits << 21);
                subtable_offset += sub_size;
            }
        }
    }

    // Collect short literals for optional double-literal SWAR packing.
    let mut short_lits = [(0u8, 0u8, 0u16); 256];
    let mut short_lit_count = 0usize;
    let mut min_lit_len = 16u8;

    // Populate root and subtable entries.
    for (sym, &len) in lengths.iter().enumerate() {
        if len == 0 {
            continue;
        }
        let l = len as u32;
        let c = next_code[l as usize];
        next_code[l as usize] += 1;
        let rev = reverse_bits_swar(c, l) as usize;

        let packed_val = if is_litlen {
            if sym < 256 {
                if enable_double_lit && l < TABLE_BITS {
                    short_lits[short_lit_count] = (sym as u8, len, rev as u16);
                    short_lit_count += 1;
                    if len < min_lit_len {
                        min_lit_len = len;
                    }
                }
                FLAG_LITERAL | (sym as u32)
            } else if sym == 256 {
                FLAG_EOB
            } else if sym <= 285 {
                let idx = sym - 257;
                (LENGTH_BASE[idx] as u32) | ((LENGTH_EXTRA[idx] as u32) << 21)
            } else if sym <= 287 {
                // RFC 1951 §3.2.6: symbols 286-287 participate in canonical code
                // assignment for Fixed Huffman blocks, though never emitted.
                continue;
            } else {
                return Err(InflateError::CorruptStream);
            }
        } else if sym < 30 {
            (DIST_BASE[sym] as u32) | ((DIST_EXTRA[sym] as u32) << 21)
        } else if sym < 32 {
            // Distance codes 30-31 are reserved in RFC 1951.
            continue;
        } else {
            return Err(InflateError::CorruptStream);
        };

        if l <= TABLE_BITS {
            let entry = packed_val | (l << 16);
            let step = 1usize << l;
            let mut idx = rev;
            while idx < TABLE_SIZE {
                table[idx] = entry;
                idx += step;
            }
        } else {
            let root_idx = rev & (TABLE_SIZE - 1);
            let root_entry = table[root_idx];
            let sub_base = (root_entry & 0xFFFF) as usize;
            let sub_bits = (root_entry >> 21) & 0xF;
            let sub_len = l - TABLE_BITS;
            let entry = packed_val | (sub_len << 16);

            let step = 1usize << sub_len;
            let mut idx = rev >> TABLE_BITS;
            let limit = 1usize << sub_bits;
            while idx < limit {
                table[sub_base + idx] = entry;
                idx += step;
            }
        }
    }

    // Pack pairs of short literals (l1 + l2 <= TABLE_BITS) into single root entries.
    if enable_double_lit && short_lit_count > 0 && (min_lit_len as u32) * 2 <= TABLE_BITS {
        let max_pair_len = TABLE_BITS as u8;
        let max_first_len = max_pair_len - min_lit_len;
        let lits = &short_lits[..short_lit_count];
        for &(sym1, l1, rev1) in lits {
            if l1 > max_first_len {
                continue;
            }
            let max_l2 = max_pair_len - l1;
            let rev1_usize = rev1 as usize;
            for &(sym2, l2, rev2) in lits {
                if l2 > max_l2 {
                    continue;
                }
                let comb_len = (l1 + l2) as u32;
                let entry = FLAG_LITERAL
                    | FLAG_DOUBLE_LIT
                    | (sym1 as u32)
                    | ((sym2 as u32) << 8)
                    | (comb_len << 16);
                let step = 1usize << comb_len;
                let mut idx = rev1_usize | ((rev2 as usize) << l1);
                while idx < TABLE_SIZE {
                    table[idx] = entry;
                    idx += step;
                }
            }
        }
    }

    Ok(())
}

/// Core raw DEFLATE (RFC 1951) decompressor returning `(bytes_written, bytes_consumed)`.
#[cfg_attr(target_os = "espidf", link_section = ".iram1")]
unsafe fn inflate_deflate_raw(
    input: *const u8,
    input_len: usize,
    out: *mut u8,
    out_cap: usize,
    ws: &mut InflateWorkspace,
) -> Result<(usize, usize), InflateError> {
    let mut in_ptr = input;
    let in_end = input.add(input_len);

    let mut bitbuf: u64 = 0;
    let mut bitsleft: u32 = 0;
    let mut out_ptr = out;
    let out_end = out.add(out_cap);

    // Safe margin where fast unrolled loops run without per-token bounds checks:
    // max match length (258) + max SWAR overwrite (11 for dist==3) < 280.
    let out_fast_end = if out_cap > 280 {
        out.add(out_cap - 280)
    } else {
        out
    };
    let in_fast_end = if input_len > 16 {
        in_end.sub(16)
    } else {
        in_ptr
    };

    // Branchless 64-bit refill: loads 8 bytes unaligned and advances by floor((63 - bitsleft) / 8)
    // bytes, leaving `56 <= bitsleft <= 63`.
    macro_rules! refill_fast {
        () => {
            let word = (in_ptr as *const u64).read_unaligned().to_le();
            bitbuf |= word << bitsleft;
            in_ptr = in_ptr.add(((63 - bitsleft) >> 3) as usize);
            bitsleft |= 56;
        };
    }

    // Safe refill for header parsing and tail loop: fills up to `$n` bits without
    // failing if fewer than `$n` bits remain before `in_end`.
    macro_rules! fill_bits_safe {
        ($n:expr) => {
            while bitsleft < ($n) && in_ptr < in_end {
                bitbuf |= (*in_ptr as u64) << bitsleft;
                in_ptr = in_ptr.add(1);
                bitsleft += 8;
            }
        };
    }

    macro_rules! ensure_bits {
        ($n:expr) => {
            fill_bits_safe!($n);
            if bitsleft < ($n) {
                return Err(InflateError::InputTruncated);
            }
        };
    }

    macro_rules! consume_bits {
        ($n:expr) => {
            bitbuf >>= ($n);
            bitsleft -= ($n);
        };
    }

    let mut is_final = false;

    while !is_final {
        ensure_bits!(3);
        is_final = (bitbuf & 1) != 0;
        let btype = ((bitbuf >> 1) & 3) as u8;
        consume_bits!(3);

        match btype {
            // BTYPE = 00: Uncompressed Stored Block (Unrolled 32-bit word copy)
            0 => {
                in_ptr = in_ptr.sub((bitsleft >> 3) as usize);
                bitbuf = 0;
                bitsleft = 0;

                if in_end.offset_from(in_ptr) < 4 {
                    return Err(InflateError::InputTruncated);
                }
                let len = (in_ptr as *const u16).read_unaligned().to_le() as usize;
                let nlen = (in_ptr.add(2) as *const u16).read_unaligned().to_le();
                if (len as u16) != !nlen {
                    return Err(InflateError::CorruptStream);
                }
                in_ptr = in_ptr.add(4);

                if (in_end.offset_from(in_ptr) as usize) < len {
                    return Err(InflateError::InputTruncated);
                }
                if (out_end.offset_from(out_ptr) as usize) < len {
                    return Err(InflateError::OutputBufferTooSmall);
                }

                let mut rem = len;
                while rem >= 16 {
                    let s = in_ptr as *const u32;
                    let d = out_ptr as *mut u32;
                    d.write_unaligned(s.read_unaligned());
                    d.add(1).write_unaligned(s.add(1).read_unaligned());
                    d.add(2).write_unaligned(s.add(2).read_unaligned());
                    d.add(3).write_unaligned(s.add(3).read_unaligned());
                    in_ptr = in_ptr.add(16);
                    out_ptr = out_ptr.add(16);
                    rem -= 16;
                }
                while rem >= 4 {
                    (out_ptr as *mut u32).write_unaligned((in_ptr as *const u32).read_unaligned());
                    in_ptr = in_ptr.add(4);
                    out_ptr = out_ptr.add(4);
                    rem -= 4;
                }
                while rem > 0 {
                    *out_ptr = *in_ptr;
                    in_ptr = in_ptr.add(1);
                    out_ptr = out_ptr.add(1);
                    rem -= 1;
                }
            }

            // BTYPE = 01 (Fixed) or BTYPE = 10 (Dynamic Huffman)
            1 | 2 => {
                if btype == 1 {
                    let mut lit_lens = [0u8; 288];
                    lit_lens[0..=143].fill(8);
                    lit_lens[144..=255].fill(9);
                    lit_lens[256..=279].fill(7);
                    lit_lens[280..=287].fill(8);
                    let dist_lens = [5u8; 30];

                    build_huffman_table(&lit_lens, true, true, &mut ws.litlen_table)?;
                    build_huffman_table(&dist_lens, false, false, &mut ws.dist_table)?;
                } else {
                    ensure_bits!(14);
                    let hlit = ((bitbuf & 0x1F) as usize) + 257;
                    let hdist = (((bitbuf >> 5) & 0x1F) as usize) + 1;
                    let hclen = (((bitbuf >> 10) & 0x0F) as usize) + 4;
                    consume_bits!(14);

                    if hlit > 286 || hdist > 30 {
                        return Err(InflateError::CorruptStream);
                    }

                    let mut cl_lens = [0u8; 19];
                    for &slot in CL_ORDER.iter().take(hclen) {
                        ensure_bits!(3);
                        cl_lens[slot] = (bitbuf & 7) as u8;
                        consume_bits!(3);
                    }

                    // Reuse `dist_table` temporarily to decode the code-length alphabet.
                    build_huffman_table(&cl_lens, true, false, &mut ws.dist_table)?;

                    let total_codes = hlit + hdist;
                    let mut code_lens = [0u8; 320];
                    let mut idx = 0;

                    while idx < total_codes {
                        fill_bits_safe!(15);
                        let mut entry = ws.dist_table[(bitbuf & TABLE_MASK) as usize];
                        if (entry & FLAG_SUBTABLE) != 0 {
                            if bitsleft < TABLE_BITS {
                                return Err(InflateError::InputTruncated);
                            }
                            let sub_base = (entry & 0xFFFF) as usize;
                            let sub_bits = (entry >> 21) & 0xF;
                            consume_bits!(TABLE_BITS);
                            let sub_mask = (1u64 << sub_bits) - 1;
                            entry = ws.dist_table[sub_base + ((bitbuf & sub_mask) as usize)];
                        }
                        let cl_bits = (entry >> 16) & 0x1F;
                        if cl_bits == 0 || bitsleft < cl_bits {
                            return Err(InflateError::InputTruncated);
                        }
                        let sym = (entry & 0xFFFF) as u8;
                        consume_bits!(cl_bits);

                        if sym < 16 {
                            code_lens[idx] = sym;
                            idx += 1;
                        } else if sym == 16 {
                            if idx == 0 {
                                return Err(InflateError::CorruptStream);
                            }
                            ensure_bits!(2);
                            let rep = ((bitbuf & 3) as usize) + 3;
                            consume_bits!(2);
                            if idx + rep > total_codes {
                                return Err(InflateError::CorruptStream);
                            }
                            let prev = code_lens[idx - 1];
                            code_lens[idx..idx + rep].fill(prev);
                            idx += rep;
                        } else if sym == 17 {
                            ensure_bits!(3);
                            let rep = ((bitbuf & 7) as usize) + 3;
                            consume_bits!(3);
                            if idx + rep > total_codes {
                                return Err(InflateError::CorruptStream);
                            }
                            code_lens[idx..idx + rep].fill(0);
                            idx += rep;
                        } else if sym == 18 {
                            ensure_bits!(7);
                            let rep = ((bitbuf & 0x7F) as usize) + 11;
                            consume_bits!(7);
                            if idx + rep > total_codes {
                                return Err(InflateError::CorruptStream);
                            }
                            code_lens[idx..idx + rep].fill(0);
                            idx += rep;
                        } else {
                            return Err(InflateError::CorruptStream);
                        }
                    }

                    build_huffman_table(&code_lens[..hlit], true, true, &mut ws.litlen_table)?;
                    build_huffman_table(
                        &code_lens[hlit..hlit + hdist],
                        false,
                        false,
                        &mut ws.dist_table,
                    )?;
                }

                // =====================================================================
                // HOT INNER LOOP (Zero bounds checks while inside fast margins)
                // =====================================================================
                let litlen_ptr = ws.litlen_table.as_ptr();
                let dist_ptr = ws.dist_table.as_ptr();
                let mut block_done = false;

                'fast_loop: while in_ptr < in_fast_end && out_ptr < out_fast_end {
                    refill_fast!();

                    let mut entry = *litlen_ptr.add((bitbuf & TABLE_MASK) as usize);
                    if (entry & FLAG_SUBTABLE) != 0 {
                        let sub_base = (entry & 0xFFFF) as usize;
                        let sub_bits = (entry >> 21) & 0xF;
                        consume_bits!(TABLE_BITS);
                        let sub_mask = (1u64 << sub_bits) - 1;
                        entry = *litlen_ptr.add(sub_base + ((bitbuf & sub_mask) as usize));
                    }

                    let code_bits = (entry >> 16) & 0x1F;
                    consume_bits!(code_bits);

                    // Branchless single + double literal emit:
                    // - Single literal: writes [lit0, 0], advances out_ptr by 1.
                    // - Double literal: writes [lit0, lit1], advances out_ptr by 2.
                    if (entry & FLAG_LITERAL) != 0 {
                        (out_ptr as *mut u16).write_unaligned((entry as u16).to_le());
                        out_ptr = out_ptr.add(1 + (((entry >> 28) & 1) as usize));
                        continue 'fast_loop;
                    }

                    if (entry & FLAG_EOB) != 0 {
                        block_done = true;
                        break 'fast_loop;
                    }

                    // Decode Match Length (max 15 + 5 = 20 bits; 56 - 20 = 36 bits still left)
                    let extra_len_bits = (entry >> 21) & 0xF;
                    let length = ((entry & 0xFFFF) as usize)
                        + ((bitbuf & ((1u64 << extra_len_bits) - 1)) as usize);
                    consume_bits!(extra_len_bits);

                    // Refill before distance lookup (max distance + extra = 28 bits)
                    if bitsleft < 28 {
                        refill_fast!();
                    }

                    let mut d_entry = *dist_ptr.add((bitbuf & TABLE_MASK) as usize);
                    if (d_entry & FLAG_SUBTABLE) != 0 {
                        let sub_base = (d_entry & 0xFFFF) as usize;
                        let sub_bits = (d_entry >> 21) & 0xF;
                        consume_bits!(TABLE_BITS);
                        let sub_mask = (1u64 << sub_bits) - 1;
                        d_entry = *dist_ptr.add(sub_base + ((bitbuf & sub_mask) as usize));
                    }

                    let d_code_bits = (d_entry >> 16) & 0x1F;
                    consume_bits!(d_code_bits);

                    let extra_dist_bits = (d_entry >> 21) & 0xF;
                    let distance = ((d_entry & 0xFFFF) as usize)
                        + ((bitbuf & ((1u64 << extra_dist_bits) - 1)) as usize);
                    consume_bits!(extra_dist_bits);

                    if distance > (out_ptr as usize) - (out as usize) {
                        return Err(InflateError::CorruptStream);
                    }
                    let src = out_ptr.sub(distance);

                    // High-speed SWAR LZ77 Match Copy
                    let target = out_ptr.add(length);
                    if distance >= 4 {
                        let mut d = out_ptr as *mut u32;
                        let mut s = src as *const u32;
                        while (d as *mut u8) < target {
                            d.write_unaligned(s.read_unaligned());
                            d = d.add(1);
                            s = s.add(1);
                        }
                        out_ptr = target;
                    } else if distance == 1 {
                        // RLE Blast (e.g., E-Paper white/black runs)
                        let pattern = (*src as u32).wrapping_mul(0x0101_0101);
                        let mut d = out_ptr as *mut u32;
                        while (d as *mut u8) < target {
                            d.write_unaligned(pattern);
                            d = d.add(1);
                        }
                        out_ptr = target;
                    } else if distance == 2 {
                        // 2-byte SWAR pattern broadcast (e.g., checkerboard / 16-bit runs)
                        let pair = (src as *const u16).read_unaligned().to_le() as u32;
                        let pattern = (pair | (pair << 16)).to_le();
                        let mut d = out_ptr as *mut u32;
                        while (d as *mut u8) < target {
                            d.write_unaligned(pattern);
                            d = d.add(1);
                        }
                        out_ptr = target;
                    } else {
                        // distance == 3: 3-word rotated 12-byte SWAR fill
                        let b0 = *src as u32;
                        let b1 = *src.add(1) as u32;
                        let b2 = *src.add(2) as u32;
                        let w0 = (b0 | (b1 << 8) | (b2 << 16) | (b0 << 24)).to_le();
                        let w1 = (b1 | (b2 << 8) | (b0 << 16) | (b1 << 24)).to_le();
                        let w2 = (b2 | (b0 << 8) | (b1 << 16) | (b2 << 24)).to_le();
                        let mut d = out_ptr as *mut u32;
                        while (d as *mut u8) < target {
                            d.write_unaligned(w0);
                            d.add(1).write_unaligned(w1);
                            d.add(2).write_unaligned(w2);
                            d = d.add(3);
                        }
                        out_ptr = target;
                    }
                }

                // =====================================================================
                // SAFE TAIL LOOP (Handles final ~280 bytes near EOF/end-of-buffer)
                // =====================================================================
                if !block_done {
                    loop {
                        fill_bits_safe!(15);
                        let mut entry = *litlen_ptr.add((bitbuf & TABLE_MASK) as usize);
                        if (entry & FLAG_SUBTABLE) != 0 {
                            if bitsleft < TABLE_BITS {
                                return Err(InflateError::InputTruncated);
                            }
                            let sub_base = (entry & 0xFFFF) as usize;
                            let sub_bits = (entry >> 21) & 0xF;
                            consume_bits!(TABLE_BITS);
                            let sub_mask = (1u64 << sub_bits) - 1;
                            entry = *litlen_ptr.add(sub_base + ((bitbuf & sub_mask) as usize));
                        }

                        let code_bits = (entry >> 16) & 0x1F;
                        if code_bits == 0 || bitsleft < code_bits {
                            return Err(InflateError::InputTruncated);
                        }
                        consume_bits!(code_bits);

                        if (entry & FLAG_LITERAL) != 0 {
                            if (entry & FLAG_DOUBLE_LIT) != 0 {
                                if out_end.offset_from(out_ptr) < 2 {
                                    return Err(InflateError::OutputBufferTooSmall);
                                }
                                *out_ptr = (entry & 0xFF) as u8;
                                *out_ptr.add(1) = ((entry >> 8) & 0xFF) as u8;
                                out_ptr = out_ptr.add(2);
                            } else {
                                if out_ptr >= out_end {
                                    return Err(InflateError::OutputBufferTooSmall);
                                }
                                *out_ptr = (entry & 0xFF) as u8;
                                out_ptr = out_ptr.add(1);
                            }
                            continue;
                        }

                        if (entry & FLAG_EOB) != 0 {
                            break;
                        }

                        let extra_len_bits = (entry >> 21) & 0xF;
                        ensure_bits!(extra_len_bits);
                        let length = ((entry & 0xFFFF) as usize)
                            + ((bitbuf & ((1u64 << extra_len_bits) - 1)) as usize);
                        consume_bits!(extra_len_bits);

                        fill_bits_safe!(15);
                        let mut d_entry = *dist_ptr.add((bitbuf & TABLE_MASK) as usize);
                        if (d_entry & FLAG_SUBTABLE) != 0 {
                            if bitsleft < TABLE_BITS {
                                return Err(InflateError::InputTruncated);
                            }
                            let sub_base = (d_entry & 0xFFFF) as usize;
                            let sub_bits = (d_entry >> 21) & 0xF;
                            consume_bits!(TABLE_BITS);
                            let sub_mask = (1u64 << sub_bits) - 1;
                            d_entry = *dist_ptr.add(sub_base + ((bitbuf & sub_mask) as usize));
                        }

                        let d_code_bits = (d_entry >> 16) & 0x1F;
                        if d_code_bits == 0 || bitsleft < d_code_bits {
                            return Err(InflateError::InputTruncated);
                        }
                        consume_bits!(d_code_bits);

                        let extra_dist_bits = (d_entry >> 21) & 0xF;
                        ensure_bits!(extra_dist_bits);
                        let distance = ((d_entry & 0xFFFF) as usize)
                            + ((bitbuf & ((1u64 << extra_dist_bits) - 1)) as usize);
                        consume_bits!(extra_dist_bits);

                        if (out_end.offset_from(out_ptr) as usize) < length {
                            return Err(InflateError::OutputBufferTooSmall);
                        }
                        if distance == 0 || distance > (out_ptr as usize) - (out as usize) {
                            return Err(InflateError::CorruptStream);
                        }
                        let src = out_ptr.sub(distance);
                        for i in 0..length {
                            *out_ptr.add(i) = *src.add(i);
                        }
                        out_ptr = out_ptr.add(length);
                    }
                }
            }

            _ => return Err(InflateError::CorruptStream),
        }
    }

    // Rewind whole buffered bytes that were read ahead of the stream end.
    in_ptr = in_ptr.sub((bitsleft >> 3) as usize);

    let total_out = (out_ptr as usize) - (out as usize);
    let total_in = (in_ptr as usize) - (input as usize);
    Ok((total_out, total_in))
}

/// Decompresses a raw DEFLATE (RFC 1951) stream into `out`.
///
/// # Safety
/// - `input` MUST have at least `INPUT_PADDING` (8) readable bytes beyond `input_len`.
/// - `out` MUST have at least `OUTPUT_PADDING` (16) writable scratch bytes beyond `out_cap`.
/// - `ws` should live in internal DRAM for single-cycle table lookups.
#[cfg_attr(target_os = "espidf", link_section = ".iram1")]
pub unsafe fn inflate_fast(
    input: *const u8,
    input_len: usize,
    out: *mut u8,
    out_cap: usize,
    ws: &mut InflateWorkspace,
) -> Result<usize, InflateError> {
    let (written, _) = inflate_deflate_raw(input, input_len, out, out_cap, ws)?;
    Ok(written)
}

/// Decompresses a complete RFC 1952 `gzip` stream into `out` and verifies ISIZE + Slice-by-4 CRC32.
///
/// # Safety
/// - `input` MUST have at least `INPUT_PADDING` (8) readable bytes beyond `input_len`.
/// - `out` MUST have at least `OUTPUT_PADDING` (16) writable scratch bytes beyond `out_cap`.
/// - `ws` should live in internal DRAM for single-cycle table lookups.
#[cfg_attr(target_os = "espidf", link_section = ".iram1")]
pub unsafe fn gunzip_fast(
    input: *const u8,
    input_len: usize,
    out: *mut u8,
    out_cap: usize,
    ws: &mut InflateWorkspace,
) -> Result<usize, InflateError> {
    if input_len < 18 {
        return Err(InflateError::InputTruncated);
    }

    // 1. Parse GZIP Header (RFC 1952)
    if *input != 0x1F || *input.add(1) != 0x8B {
        return Err(InflateError::InvalidHeader);
    }
    if *input.add(2) != 8 {
        return Err(InflateError::UnsupportedCompression);
    }
    let flg = *input.add(3);
    if (flg & 0xE0) != 0 {
        return Err(InflateError::InvalidHeader);
    }

    let mut in_ptr = input.add(10);
    let trailer_limit = input.add(input_len - 8);

    if (flg & 0x04) != 0 {
        if trailer_limit.offset_from(in_ptr) < 2 {
            return Err(InflateError::InputTruncated);
        }
        let xlen = (in_ptr as *const u16).read_unaligned().to_le() as usize;
        in_ptr = in_ptr.add(2);
        if (trailer_limit.offset_from(in_ptr) as usize) < xlen {
            return Err(InflateError::InputTruncated);
        }
        in_ptr = in_ptr.add(xlen);
    }
    if (flg & 0x08) != 0 {
        while in_ptr < trailer_limit && *in_ptr != 0 {
            in_ptr = in_ptr.add(1);
        }
        if in_ptr >= trailer_limit {
            return Err(InflateError::InputTruncated);
        }
        in_ptr = in_ptr.add(1);
    }
    if (flg & 0x10) != 0 {
        while in_ptr < trailer_limit && *in_ptr != 0 {
            in_ptr = in_ptr.add(1);
        }
        if in_ptr >= trailer_limit {
            return Err(InflateError::InputTruncated);
        }
        in_ptr = in_ptr.add(1);
    }
    if (flg & 0x02) != 0 {
        if trailer_limit.offset_from(in_ptr) < 2 {
            return Err(InflateError::InputTruncated);
        }
        in_ptr = in_ptr.add(2);
    }

    let deflate_len = (trailer_limit as usize) - (in_ptr as usize);
    let (total_out, consumed) = inflate_deflate_raw(in_ptr, deflate_len, out, out_cap, ws)?;

    let footer_ptr = in_ptr.add(consumed);
    if footer_ptr.add(8) > input.add(input_len) {
        return Err(InflateError::InputTruncated);
    }

    let expected_crc = (footer_ptr as *const u32).read_unaligned().to_le();
    let expected_isize = (footer_ptr.add(4) as *const u32).read_unaligned().to_le();

    if (total_out as u32) != expected_isize {
        return Err(InflateError::LengthMismatch);
    }

    let actual_crc = crc32_fast(0, out, total_out);
    if actual_crc != expected_crc {
        return Err(InflateError::ChecksumMismatch);
    }

    Ok(total_out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gzip_bench::{encode_gzip_frame, inflate_miniz_oxide, parse_gzip_frame, CORPORA};
    use crate::protocol::crc32 as bit_crc32;
    use miniz_oxide::inflate::core::DecompressorOxide;

    fn padded_in(src: &[u8]) -> Vec<u8> {
        let mut v = Vec::with_capacity(src.len() + INPUT_PADDING);
        v.extend_from_slice(src);
        v.resize(src.len() + INPUT_PADDING, 0);
        v
    }

    #[test]
    fn crc32_slice4_matches_reference() {
        let cases: &[&[u8]] = &[
            b"",
            b"a",
            b"ab",
            b"abc",
            b"abcd",
            b"abcde",
            b"123456789",
            b"The quick brown fox jumps over the lazy dog",
        ];
        for &c in cases {
            assert_eq!(crc32_slice4(c), bit_crc32(c), "len={}", c.len());
        }
        // Check unaligned pointers (offsets 1, 2, 3)
        let buf: Vec<u8> = (0u8..=255).cycle().take(1027).collect();
        for off in 0..4 {
            assert_eq!(crc32_slice4(&buf[off..]), bit_crc32(&buf[off..]));
        }
    }

    #[test]
    fn fast_gzip_matches_miniz_oxide_on_all_corpora() {
        let mut ws = Box::new(InflateWorkspace::new());
        let mut decomp = Box::new(DecompressorOxide::new());
        let mut expected = vec![0u8; 8192];
        let mut out = vec![0u8; 8192 + OUTPUT_PADDING];

        for corpus in CORPORA {
            let frame = parse_gzip_frame(corpus.gz_bytes).expect("valid gzip");
            let exp_len = inflate_miniz_oxide(&mut decomp, frame.deflate_payload, &mut expected)
                .expect("miniz_oxide inflate");
            assert_eq!(exp_len, corpus.raw_len);

            // 1. Test raw DEFLATE inflate_fast
            let def_in = padded_in(frame.deflate_payload);
            out.fill(0xCC);
            let n_raw = unsafe {
                inflate_fast(
                    def_in.as_ptr(),
                    frame.deflate_payload.len(),
                    out.as_mut_ptr(),
                    corpus.raw_len,
                    &mut ws,
                )
            }
            .unwrap_or_else(|e| panic!("inflate_fast failed on {}: {:?}", corpus.name, e));
            assert_eq!(n_raw, corpus.raw_len, "corpus {}", corpus.name);
            assert_eq!(
                &out[..n_raw],
                &expected[..exp_len],
                "raw mismatch on {}",
                corpus.name
            );

            // 2. Test full RFC 1952 gunzip_fast (including header + Slice-by-4 CRC32)
            let gz_in = padded_in(corpus.gz_bytes);
            out.fill(0xAA);
            let n_gz = unsafe {
                gunzip_fast(
                    gz_in.as_ptr(),
                    corpus.gz_bytes.len(),
                    out.as_mut_ptr(),
                    corpus.raw_len,
                    &mut ws,
                )
            }
            .unwrap_or_else(|e| panic!("gunzip_fast failed on {}: {:?}", corpus.name, e));
            assert_eq!(n_gz, corpus.raw_len, "corpus {}", corpus.name);
            assert_eq!(
                &out[..n_gz],
                &expected[..exp_len],
                "gunzip mismatch on {}",
                corpus.name
            );
        }
    }

    #[test]
    fn fast_gzip_exercises_distance_1_2_3_and_long_matches() {
        let mut ws = Box::new(InflateWorkspace::new());

        // Construct patterns targeting distance 1 (RLE), distance 2 (checkerboard),
        // distance 3 (RGB triplet), distance >= 4, and mixed ASCII (double-literal).
        let mut raw = Vec::new();
        raw.extend(core::iter::repeat_n(0xFFu8, 600)); // dist == 1
        for _ in 0..300 {
            raw.extend_from_slice(&[0xAA, 0x55]); // dist == 2
        }
        for _ in 0..250 {
            raw.extend_from_slice(&[0x12, 0x34, 0x56]); // dist == 3
        }
        for i in 0..200 {
            raw.extend_from_slice(
                format!("{{\"id\":{},\"ok\":true,\"msg\":\"hello\"}}\n", i % 7).as_bytes(),
            );
        }

        for level in [0u8, 1, 6, 9] {
            let def = miniz_oxide::deflate::compress_to_vec(&raw, level);
            let gz = encode_gzip_frame(&raw, &def);
            let gz_in = padded_in(&gz);
            let mut out = vec![0u8; raw.len() + OUTPUT_PADDING];
            let n = unsafe {
                gunzip_fast(
                    gz_in.as_ptr(),
                    gz.len(),
                    out.as_mut_ptr(),
                    raw.len(),
                    &mut ws,
                )
            }
            .unwrap_or_else(|e| panic!("level {level} failed: {e:?}"));
            assert_eq!(n, raw.len());
            assert_eq!(&out[..n], raw.as_slice(), "level {level} content mismatch");
        }
    }

    #[test]
    fn fast_gzip_handles_small_buffers_and_error_cases() {
        let mut ws = Box::new(InflateWorkspace::new());
        let raw = b"tiny";
        let def = miniz_oxide::deflate::compress_to_vec(raw, 6);
        let mut gz = encode_gzip_frame(raw, &def);

        // Valid small buffer (exercises safe tail loop directly)
        let gz_in = padded_in(&gz);
        let mut out = vec![0u8; raw.len() + OUTPUT_PADDING];
        let n = unsafe {
            gunzip_fast(
                gz_in.as_ptr(),
                gz.len(),
                out.as_mut_ptr(),
                raw.len(),
                &mut ws,
            )
        }
        .expect("tiny gzip");
        assert_eq!(&out[..n], raw);

        // Corrupt CRC32
        let crc_idx = gz.len() - 8;
        gz[crc_idx] ^= 0x01;
        let bad_in = padded_in(&gz);
        let err = unsafe {
            gunzip_fast(
                bad_in.as_ptr(),
                gz.len(),
                out.as_mut_ptr(),
                raw.len(),
                &mut ws,
            )
        };
        assert_eq!(err, Err(InflateError::ChecksumMismatch));
    }
}
