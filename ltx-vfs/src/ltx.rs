//! LTX v2 immutable segment encoder, decoder, and CRC64-ECMA checksums.
//!
//! Layout of an `.ltx` segment file:
//! - 64-byte header (`LTX2\0\0\0\0`, version, page size, `min_txid`, `max_txid`,
//!   `epoch`, `db_size_pages`, `page_count`, `index_offset`, `header_crc64`)
//! - `page_count` raw page frames sorted ascending by `pgno`
//! - Sorted page index starting at `index_offset`: 8-byte count prefix,
//!   `page_count * 32`-byte entries `(pgno, page_kind, frame_offset, frame_len,
//!   frame_crc64)`, and `index_crc64`
//! - 16-byte trailer (`LTX2END\0` + `file_crc64`)

use serde::Deserialize;
use serde::Serialize;
use std::collections::BTreeMap;
use std::fmt;

pub const LTX_MAGIC: [u8; 8] = *b"LTX2\0\0\0\0";
pub const LTX_TRAILER_MAGIC: [u8; 8] = *b"LTX2END\0";
pub const LTX_VERSION: u16 = 2;
pub const LTX_HEADER_LEN: usize = 64;
pub const LTX_INDEX_ENTRY_LEN: usize = 32;
pub const LTX_TRAILER_LEN: usize = 16;
pub const DEFAULT_PAGE_SIZE: u32 = 4096;

/// Reflected CRC64-ECMA-182 polynomial (`0xC96C5795D7870F42`).
const CRC64_POLY: u64 = 0xC96C_5795_D787_0F42;

const fn build_crc64_table() -> [u64; 256] {
    let mut table = [0u64; 256];
    let mut i = 0usize;
    while i < 256 {
        let mut crc = i as u64;
        let mut bit = 0;
        while bit < 8 {
            if (crc & 1) != 0 {
                crc = (crc >> 1) ^ CRC64_POLY;
            } else {
                crc >>= 1;
            }
            bit += 1;
        }
        table[i] = crc;
        i += 1;
    }
    table
}

const CRC64_TABLE: [u64; 256] = build_crc64_table();

/// Computes CRC64-ECMA-182 over `bytes`.
pub fn crc64(bytes: &[u8]) -> u64 {
    let mut crc = Crc64::new();
    crc.update(bytes);
    crc.finish()
}

/// Computes [`crc64`] over bytes that arrive in pieces.
#[derive(Debug, Clone, Copy)]
pub struct Crc64(u64);

impl Crc64 {
    pub fn new() -> Self {
        Self(!0u64)
    }

    pub fn update(&mut self, bytes: &[u8]) {
        let mut crc = self.0;
        for &b in bytes {
            let idx = ((crc ^ (b as u64)) & 0xff) as usize;
            crc = (crc >> 8) ^ CRC64_TABLE[idx];
        }
        self.0 = crc;
    }

    pub fn finish(self) -> u64 {
        !self.0
    }
}

impl Default for Crc64 {
    fn default() -> Self {
        Self::new()
    }
}

/// B-tree page role used for two-tier cache prioritization and telemetry.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum PageKind {
    /// Page 1 (`sqlite_schema` root + 100-byte SQLite database header).
    Header = 1,
    /// B-tree interior index (`0x02`) or interior table (`0x05`) page.
    Interior = 2,
    /// B-tree leaf (`0x0a`, `0x0d`), overflow, or freelist page.
    Leaf = 3,
}

impl PageKind {
    /// Classifies a SQLite page from its 1-based page number and payload bytes.
    pub fn classify(pgno: u32, data: &[u8]) -> Self {
        if pgno == 1 {
            return Self::Header;
        }
        match data.first().copied() {
            Some(0x02 | 0x05) => Self::Interior,
            _ => Self::Leaf,
        }
    }

    pub fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            1 => Some(Self::Header),
            2 => Some(Self::Interior),
            3 => Some(Self::Leaf),
            _ => None,
        }
    }

    pub fn is_high_priority(self) -> bool {
        matches!(self, Self::Header | Self::Interior)
    }
}

/// Errors returned while encoding, decoding, or verifying `.ltx` segments.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LtxError {
    InvalidPageSize(u32),
    InvalidTxRange {
        min_txid: u64,
        max_txid: u64,
    },
    InvalidPageNumber(u32),
    PageSizeMismatch {
        pgno: u32,
        expected: usize,
        actual: usize,
    },
    Truncated {
        context: &'static str,
        needed: usize,
        actual: usize,
    },
    BadMagic(&'static str),
    UnsupportedVersion(u16),
    ChecksumMismatch {
        context: &'static str,
        expected: u64,
        actual: u64,
    },
    UnsortedOrDuplicateIndex {
        prev_pgno: u32,
        pgno: u32,
    },
    /// A field the encoder always writes one way holds another value, so the
    /// bytes would not re-encode to themselves.
    NonCanonical(&'static str),
}

impl fmt::Display for LtxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidPageSize(sz) => write!(f, "invalid SQLite page size {sz}"),
            Self::InvalidTxRange { min_txid, max_txid } => {
                write!(f, "invalid txid range {min_txid}..={max_txid}")
            }
            Self::InvalidPageNumber(pgno) => write!(f, "invalid page number {pgno}"),
            Self::PageSizeMismatch {
                pgno,
                expected,
                actual,
            } => write!(
                f,
                "page {pgno} byte length {actual} does not match page_size {expected}"
            ),
            Self::Truncated {
                context,
                needed,
                actual,
            } => write!(
                f,
                "truncated {context}: needed {needed} bytes, got {actual}"
            ),
            Self::BadMagic(ctx) => write!(f, "bad magic in {ctx}"),
            Self::UnsupportedVersion(v) => write!(f, "unsupported LTX version {v}"),
            Self::ChecksumMismatch {
                context,
                expected,
                actual,
            } => write!(
                f,
                "CRC64 mismatch in {context}: expected {expected:#018x}, got {actual:#018x}"
            ),
            Self::UnsortedOrDuplicateIndex { prev_pgno, pgno } => {
                write!(
                    f,
                    "page index not strictly ascending: {prev_pgno} -> {pgno}"
                )
            }
            Self::NonCanonical(field) => write!(f, "non-canonical {field}"),
        }
    }
}

impl std::error::Error for LtxError {}

/// Parsed 64-byte LTX v2 header.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LtxHeader {
    pub version: u16,
    pub flags: u16,
    pub page_size: u32,
    pub min_txid: u64,
    pub max_txid: u64,
    pub epoch: u64,
    pub db_size_pages: u32,
    pub page_count: u32,
    pub index_offset: u64,
    pub header_crc64: u64,
}

/// One entry in an LTX segment's sorted page index.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct LtxIndexEntry {
    pub pgno: u32,
    pub page_kind: PageKind,
    pub frame_offset: u64,
    pub frame_len: u32,
    pub frame_crc64: u64,
}

/// Result of encoding a batch of pages into an `.ltx` segment.
#[derive(Debug, Clone)]
pub struct EncodedSegment {
    pub bytes: Vec<u8>,
    pub header: LtxHeader,
    pub index: Vec<LtxIndexEntry>,
}

/// Fully decoded and verified `.ltx` segment.
#[derive(Debug, Clone)]
pub struct DecodedSegment {
    pub header: LtxHeader,
    pub index: Vec<LtxIndexEntry>,
    pub pages: BTreeMap<u32, Vec<u8>>,
}

pub fn is_valid_page_size(page_size: u32) -> bool {
    page_size.is_power_of_two() && (512..=65536).contains(&page_size)
}

/// Byte offset of frame `slot`; frame `page_count` is where the index starts.
fn frame_offset(slot: u32, page_size: u32) -> u64 {
    LTX_HEADER_LEN as u64 + slot as u64 * page_size as u64
}

/// Encodes a sorted map of `(pgno -> page_bytes)` into an immutable LTX v2 segment.
pub fn encode_ltx_segment(
    page_size: u32,
    min_txid: u64,
    max_txid: u64,
    epoch: u64,
    db_size_pages: u32,
    pages: &BTreeMap<u32, Vec<u8>>,
) -> Result<EncodedSegment, LtxError> {
    if !is_valid_page_size(page_size) {
        return Err(LtxError::InvalidPageSize(page_size));
    }
    if min_txid == 0 || max_txid < min_txid {
        return Err(LtxError::InvalidTxRange { min_txid, max_txid });
    }
    let page_len = page_size as usize;
    for (&pgno, buf) in pages {
        if pgno == 0 {
            return Err(LtxError::InvalidPageNumber(0));
        }
        if buf.len() != page_len {
            return Err(LtxError::PageSizeMismatch {
                pgno,
                expected: page_len,
                actual: buf.len(),
            });
        }
    }

    let page_count = pages.len() as u32;
    let frames_bytes = pages.len() * page_len;
    let index_offset = (LTX_HEADER_LEN + frames_bytes) as u64;
    let index_section_bytes = 8 + pages.len() * LTX_INDEX_ENTRY_LEN + 8;
    let total_bytes = LTX_HEADER_LEN + frames_bytes + index_section_bytes + LTX_TRAILER_LEN;

    let mut header = LtxHeader {
        version: LTX_VERSION,
        flags: 0,
        page_size,
        min_txid,
        max_txid,
        epoch,
        db_size_pages,
        page_count,
        index_offset,
        header_crc64: 0,
    };
    let header_bytes = encode_ltx_header(&header);
    header.header_crc64 = u64::from_le_bytes(header_bytes[56..].try_into().expect("8 bytes"));
    let mut out = Vec::with_capacity(total_bytes);
    out.extend_from_slice(&header_bytes);

    let mut index = Vec::with_capacity(pages.len());
    for (&pgno, buf) in pages {
        let frame_offset = out.len() as u64;
        let frame_crc64 = crc64(buf);
        let page_kind = PageKind::classify(pgno, buf);
        out.extend_from_slice(buf);
        index.push(LtxIndexEntry {
            pgno,
            page_kind,
            frame_offset,
            frame_len: page_size,
            frame_crc64,
        });
    }
    debug_assert_eq!(out.len() as u64, index_offset);

    out.extend_from_slice(&encode_ltx_index(&index));
    out.extend_from_slice(&LTX_TRAILER_MAGIC);
    let file_crc64 = crc64(&out);
    out.extend_from_slice(&file_crc64.to_le_bytes());
    debug_assert_eq!(out.len(), total_bytes);

    Ok(EncodedSegment {
        bytes: out,
        header,
        index,
    })
}

/// Encodes the 64-byte LTX v2 header, computing its CRC64 and ignoring
/// `header.header_crc64` and `header.version`.
pub fn encode_ltx_header(header: &LtxHeader) -> [u8; LTX_HEADER_LEN] {
    let mut out = [0u8; LTX_HEADER_LEN];
    out[..8].copy_from_slice(&LTX_MAGIC);
    out[8..10].copy_from_slice(&LTX_VERSION.to_le_bytes());
    out[10..12].copy_from_slice(&header.flags.to_le_bytes());
    out[12..16].copy_from_slice(&header.page_size.to_le_bytes());
    out[16..24].copy_from_slice(&header.min_txid.to_le_bytes());
    out[24..32].copy_from_slice(&header.max_txid.to_le_bytes());
    out[32..40].copy_from_slice(&header.epoch.to_le_bytes());
    out[40..44].copy_from_slice(&header.db_size_pages.to_le_bytes());
    out[44..48].copy_from_slice(&header.page_count.to_le_bytes());
    out[48..56].copy_from_slice(&header.index_offset.to_le_bytes());
    let crc = crc64(&out[..56]);
    out[56..].copy_from_slice(&crc.to_le_bytes());
    out
}

/// Encodes an LTX v2 index section: the entry count, the entries, and the
/// index CRC64. The trailer follows it in a segment.
pub fn encode_ltx_index(index: &[LtxIndexEntry]) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 + index.len() * LTX_INDEX_ENTRY_LEN + 8);
    out.extend_from_slice(&(index.len() as u32).to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    for entry in index {
        out.extend_from_slice(&entry.pgno.to_le_bytes());
        out.extend_from_slice(&[entry.page_kind as u8, 0, 0, 0]);
        out.extend_from_slice(&entry.frame_offset.to_le_bytes());
        out.extend_from_slice(&entry.frame_len.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&entry.frame_crc64.to_le_bytes());
    }
    let index_crc64 = crc64(&out);
    out.extend_from_slice(&index_crc64.to_le_bytes());
    out
}

/// Decodes and verifies the 64-byte LTX v2 header.
pub fn decode_ltx_header(bytes: &[u8]) -> Result<LtxHeader, LtxError> {
    if bytes.len() < LTX_HEADER_LEN {
        return Err(LtxError::Truncated {
            context: "header",
            needed: LTX_HEADER_LEN,
            actual: bytes.len(),
        });
    }
    if bytes[..8] != LTX_MAGIC {
        return Err(LtxError::BadMagic("header"));
    }
    let version = u16::from_le_bytes(bytes[8..10].try_into().expect("2-byte slice"));
    if version != LTX_VERSION {
        return Err(LtxError::UnsupportedVersion(version));
    }
    let flags = u16::from_le_bytes(bytes[10..12].try_into().expect("2-byte slice"));
    let page_size = u32::from_le_bytes(bytes[12..16].try_into().expect("4-byte slice"));
    if !is_valid_page_size(page_size) {
        return Err(LtxError::InvalidPageSize(page_size));
    }
    let min_txid = u64::from_le_bytes(bytes[16..24].try_into().expect("8-byte slice"));
    let max_txid = u64::from_le_bytes(bytes[24..32].try_into().expect("8-byte slice"));
    if min_txid == 0 || max_txid < min_txid {
        return Err(LtxError::InvalidTxRange { min_txid, max_txid });
    }
    let epoch = u64::from_le_bytes(bytes[32..40].try_into().expect("8-byte slice"));
    let db_size_pages = u32::from_le_bytes(bytes[40..44].try_into().expect("4-byte slice"));
    let page_count = u32::from_le_bytes(bytes[44..48].try_into().expect("4-byte slice"));
    let index_offset = u64::from_le_bytes(bytes[48..56].try_into().expect("8-byte slice"));
    let expected_crc = u64::from_le_bytes(bytes[56..64].try_into().expect("8-byte slice"));
    let actual_crc = crc64(&bytes[..56]);
    if expected_crc != actual_crc {
        return Err(LtxError::ChecksumMismatch {
            context: "header",
            expected: expected_crc,
            actual: actual_crc,
        });
    }
    if flags != 0 {
        return Err(LtxError::NonCanonical("header flags"));
    }
    if index_offset != frame_offset(page_count, page_size) {
        return Err(LtxError::NonCanonical("index_offset"));
    }
    Ok(LtxHeader {
        version,
        flags,
        page_size,
        min_txid,
        max_txid,
        epoch,
        db_size_pages,
        page_count,
        index_offset,
        header_crc64: expected_crc,
    })
}

/// Decodes and verifies the trailing slice `segment[index_offset..]` fetched by a cold reader.
pub fn decode_ltx_index_tail(
    tail: &[u8],
    index_offset: u64,
    page_size: u32,
) -> Result<Vec<LtxIndexEntry>, LtxError> {
    if !is_valid_page_size(page_size) {
        return Err(LtxError::InvalidPageSize(page_size));
    }
    let min_tail = 8 + 8 + LTX_TRAILER_LEN;
    if tail.len() < min_tail {
        return Err(LtxError::Truncated {
            context: "index_tail",
            needed: min_tail,
            actual: tail.len(),
        });
    }
    let trailer_start = tail.len() - LTX_TRAILER_LEN;
    if tail[trailer_start..trailer_start + 8] != LTX_TRAILER_MAGIC {
        return Err(LtxError::BadMagic("trailer"));
    }
    let count = u32::from_le_bytes(tail[0..4].try_into().expect("4-byte slice")) as usize;
    let Some(entries_bytes) = count.checked_mul(LTX_INDEX_ENTRY_LEN) else {
        return Err(LtxError::Truncated {
            context: "index_entries_overflow",
            needed: usize::MAX,
            actual: tail.len(),
        });
    };
    let Some(needed) = entries_bytes.checked_add(min_tail) else {
        return Err(LtxError::Truncated {
            context: "index_total_overflow",
            needed: usize::MAX,
            actual: tail.len(),
        });
    };
    if tail.len() != needed {
        return Err(LtxError::Truncated {
            context: "index_tail_exact",
            needed,
            actual: tail.len(),
        });
    }

    let index_body_end = 8 + entries_bytes;
    let expected_index_crc = u64::from_le_bytes(
        tail[index_body_end..index_body_end + 8]
            .try_into()
            .expect("8-byte slice"),
    );
    let actual_index_crc = crc64(&tail[..index_body_end]);
    if expected_index_crc != actual_index_crc {
        return Err(LtxError::ChecksumMismatch {
            context: "index",
            expected: expected_index_crc,
            actual: actual_index_crc,
        });
    }

    if tail[4..8] != [0; 4] {
        return Err(LtxError::NonCanonical("index reserved bytes"));
    }
    if index_offset != frame_offset(count as u32, page_size) {
        return Err(LtxError::NonCanonical("index_offset"));
    }

    let mut entries = Vec::with_capacity(count);
    let mut prev_pgno = 0u32;
    for i in 0..count {
        let off = 8 + i * LTX_INDEX_ENTRY_LEN;
        let rec = &tail[off..off + LTX_INDEX_ENTRY_LEN];
        let pgno = u32::from_le_bytes(rec[0..4].try_into().expect("4-byte slice"));
        if pgno == 0 {
            return Err(LtxError::InvalidPageNumber(0));
        }
        if pgno <= prev_pgno {
            return Err(LtxError::UnsortedOrDuplicateIndex { prev_pgno, pgno });
        }
        prev_pgno = pgno;
        let page_kind =
            PageKind::from_u8(rec[4]).ok_or(LtxError::NonCanonical("index page_kind"))?;
        if rec[5..8] != [0; 3] || rec[20..24] != [0; 4] {
            return Err(LtxError::NonCanonical("index entry padding"));
        }
        let frame_offset_raw = u64::from_le_bytes(rec[8..16].try_into().expect("8-byte slice"));
        let frame_len = u32::from_le_bytes(rec[16..20].try_into().expect("4-byte slice"));
        if frame_len != page_size {
            return Err(LtxError::PageSizeMismatch {
                pgno,
                expected: page_size as usize,
                actual: frame_len as usize,
            });
        }
        if frame_offset_raw != frame_offset(i as u32, page_size) {
            return Err(LtxError::NonCanonical("index frame_offset"));
        }
        let frame_crc64 = u64::from_le_bytes(rec[24..32].try_into().expect("8-byte slice"));
        entries.push(LtxIndexEntry {
            pgno,
            page_kind,
            frame_offset: frame_offset_raw,
            frame_len,
            frame_crc64,
        });
    }
    Ok(entries)
}

/// Verifies a single fetched page frame against its indexed `frame_crc64`.
pub fn verify_frame_checksum(frame: &[u8], expected_crc64: u64) -> Result<(), LtxError> {
    let actual = crc64(frame);
    if actual != expected_crc64 {
        return Err(LtxError::ChecksumMismatch {
            context: "page_frame",
            expected: expected_crc64,
            actual,
        });
    }
    Ok(())
}

/// Decodes and verifies an entire `.ltx` segment buffer from header through file CRC64.
pub fn decode_ltx_segment(bytes: &[u8]) -> Result<DecodedSegment, LtxError> {
    let header = decode_ltx_header(bytes)?;
    if bytes.len() < LTX_HEADER_LEN + LTX_TRAILER_LEN + 16 {
        return Err(LtxError::Truncated {
            context: "segment",
            needed: LTX_HEADER_LEN + LTX_TRAILER_LEN + 16,
            actual: bytes.len(),
        });
    }
    let trailer_start = bytes.len() - LTX_TRAILER_LEN;
    if bytes[trailer_start..trailer_start + 8] != LTX_TRAILER_MAGIC {
        return Err(LtxError::BadMagic("trailer"));
    }
    let expected_file_crc = u64::from_le_bytes(
        bytes[trailer_start + 8..trailer_start + 16]
            .try_into()
            .expect("8-byte slice"),
    );
    let actual_file_crc = crc64(&bytes[..trailer_start + 8]);
    if expected_file_crc != actual_file_crc {
        return Err(LtxError::ChecksumMismatch {
            context: "file_trailer",
            expected: expected_file_crc,
            actual: actual_file_crc,
        });
    }
    let index_start = usize::try_from(header.index_offset)
        .ok()
        .filter(|&start| start <= trailer_start)
        .ok_or(LtxError::Truncated {
            context: "index_offset_oob",
            needed: usize::try_from(header.index_offset).unwrap_or(usize::MAX),
            actual: bytes.len(),
        })?;
    let index =
        decode_ltx_index_tail(&bytes[index_start..], header.index_offset, header.page_size)?;
    if index.len() != header.page_count as usize {
        return Err(LtxError::Truncated {
            context: "page_count_mismatch",
            needed: header.page_count as usize,
            actual: index.len(),
        });
    }

    let mut pages = BTreeMap::new();
    for entry in &index {
        let start = entry.frame_offset as usize;
        let end = start + entry.frame_len as usize;
        let slice = &bytes[start..end];
        verify_frame_checksum(slice, entry.frame_crc64)?;
        if entry.page_kind != PageKind::classify(entry.pgno, slice) {
            return Err(LtxError::NonCanonical("index page_kind"));
        }
        pages.insert(entry.pgno, slice.to_vec());
    }
    Ok(DecodedSegment {
        header,
        index,
        pages,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encode_decode_roundtrip_and_tail_slice() {
        let mut pages = BTreeMap::new();
        let mut p1 = vec![0u8; 4096];
        p1[..16].copy_from_slice(b"SQLite format 3\0");
        let mut p2 = vec![0xabu8; 4096];
        p2[0] = 0x05; // table interior
        let mut p7 = vec![0xcd; 4096];
        p7[0] = 0x0d; // table leaf
        pages.insert(1, p1.clone());
        pages.insert(2, p2.clone());
        pages.insert(7, p7.clone());

        let enc = encode_ltx_segment(4096, 10, 15, 3, 7, &pages).unwrap();
        assert_eq!(enc.header.page_count, 3);
        assert_eq!(enc.index[0].page_kind, PageKind::Header);
        assert_eq!(enc.index[1].page_kind, PageKind::Interior);
        assert_eq!(enc.index[2].page_kind, PageKind::Leaf);

        let tail = &enc.bytes[enc.header.index_offset as usize..];
        let idx_only = decode_ltx_index_tail(tail, enc.header.index_offset, 4096).unwrap();
        assert_eq!(idx_only, enc.index);

        let dec = decode_ltx_segment(&enc.bytes).unwrap();
        assert_eq!(dec.header, enc.header);
        assert_eq!(dec.pages, pages);
    }

    #[test]
    fn incremental_crc64_matches_one_shot() {
        let bytes: Vec<u8> = (0..10_000u32).map(|i| (i * 31 % 251) as u8).collect();
        let mut crc = Crc64::new();
        for piece in bytes.chunks(777) {
            crc.update(piece);
        }
        assert_eq!(crc.finish(), crc64(&bytes));
        assert_eq!(crc64(b"123456789"), 0x995d_c9bb_df19_39fa);
    }

    #[test]
    fn bitflip_anywhere_in_segment_is_detected_without_panic() {
        let mut pages = BTreeMap::new();
        pages.insert(1, vec![0x11; 4096]);
        pages.insert(3, vec![0x22; 4096]);
        let enc = encode_ltx_segment(4096, 1, 2, 1, 3, &pages).unwrap();

        // Flip bits at representative positions across header, frames, index, and trailer.
        for pos in (0..enc.bytes.len()).step_by(37) {
            let mut mutated = enc.bytes.clone();
            mutated[pos] ^= 0x01;
            assert!(
                decode_ltx_segment(&mutated).is_err(),
                "expected checksum or format error for bitflip at byte {pos}"
            );
        }

        // Fuzz arbitrary malformed buffers of varying lengths to verify zero panics.
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        for len in 0..300 {
            let mut junk = vec![0u8; len];
            for b in &mut junk {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                *b = (state & 0xff) as u8;
            }
            let _ = decode_ltx_header(&junk);
            let _ = decode_ltx_index_tail(&junk, 64, 4096);
            let _ = decode_ltx_segment(&junk);
        }
    }

    /// Recomputes the header, index, and file checksums so that a test edit
    /// reaches the structural checks behind them.
    fn reseal(bytes: &mut [u8]) {
        let header_crc = crc64(&bytes[..56]);
        bytes[56..64].copy_from_slice(&header_crc.to_le_bytes());
        let index_offset = u64::from_le_bytes(bytes[48..56].try_into().unwrap()) as usize;
        let index_crc_at = bytes.len() - LTX_TRAILER_LEN - 8;
        let index_crc = crc64(&bytes[index_offset..index_crc_at]);
        bytes[index_crc_at..index_crc_at + 8].copy_from_slice(&index_crc.to_le_bytes());
        let file_crc_at = bytes.len() - 8;
        let file_crc = crc64(&bytes[..file_crc_at]);
        bytes[file_crc_at..].copy_from_slice(&file_crc.to_le_bytes());
    }

    fn two_page_segment() -> EncodedSegment {
        let mut pages = BTreeMap::new();
        let mut interior = vec![0x33; 512];
        interior[0] = 0x05;
        pages.insert(2, interior);
        pages.insert(4, vec![0x0d; 512]);
        encode_ltx_segment(512, 3, 4, 1, 4, &pages).unwrap()
    }

    fn assert_non_canonical(bytes: &[u8], field: &str) {
        match decode_ltx_segment(bytes) {
            Err(LtxError::NonCanonical(got)) => assert_eq!(got, field),
            other => panic!("expected NonCanonical({field}), got {other:?}"),
        }
    }

    #[test]
    fn resealed_segment_still_decodes() {
        let enc = two_page_segment();
        let mut bytes = enc.bytes.clone();
        reseal(&mut bytes);
        assert_eq!(bytes, enc.bytes);
        decode_ltx_segment(&bytes).unwrap();
    }

    #[test]
    fn nonzero_header_flags_are_rejected() {
        let mut bytes = two_page_segment().bytes;
        bytes[10] = 1;
        reseal(&mut bytes);
        assert_non_canonical(&bytes, "header flags");
    }

    #[test]
    fn index_offset_must_follow_the_last_frame() {
        let enc = two_page_segment();
        // Moves the index one frame later, leaving a gap the index never names.
        let mut bytes = enc.bytes[..enc.header.index_offset as usize].to_vec();
        bytes.extend_from_slice(&[0x0d; 512]);
        bytes.extend_from_slice(&enc.bytes[enc.header.index_offset as usize..]);
        let moved = enc.header.index_offset + 512;
        bytes[48..56].copy_from_slice(&moved.to_le_bytes());
        reseal(&mut bytes);
        assert_non_canonical(&bytes, "index_offset");
    }

    #[test]
    fn index_reserved_and_padding_bytes_must_be_zero() {
        let enc = two_page_segment();
        let idx = enc.header.index_offset as usize;
        for (pos, field) in [
            (idx + 4, "index reserved bytes"),
            (idx + 8 + 5, "index entry padding"),
            (idx + 8 + 21, "index entry padding"),
        ] {
            let mut bytes = enc.bytes.clone();
            bytes[pos] = 0xff;
            reseal(&mut bytes);
            assert_non_canonical(&bytes, field);
        }
    }

    #[test]
    fn unknown_or_wrong_page_kind_is_rejected() {
        let enc = two_page_segment();
        let kind_at = enc.header.index_offset as usize + 8 + 4;
        for kind in [0u8, 4, 0xff, PageKind::Leaf as u8, PageKind::Header as u8] {
            let mut bytes = enc.bytes.clone();
            bytes[kind_at] = kind;
            reseal(&mut bytes);
            assert_non_canonical(&bytes, "index page_kind");
        }
    }

    #[test]
    fn frames_out_of_slot_order_are_rejected() {
        let enc = two_page_segment();
        let idx = enc.header.index_offset as usize;
        // Swaps the two frame offsets: both frames stay in bounds, but the
        // first index entry no longer names the first slot.
        let first = idx + 8 + 8;
        let second = first + LTX_INDEX_ENTRY_LEN;
        let mut bytes = enc.bytes.clone();
        let a: [u8; 8] = bytes[first..first + 8].try_into().unwrap();
        let b: [u8; 8] = bytes[second..second + 8].try_into().unwrap();
        bytes[first..first + 8].copy_from_slice(&b);
        bytes[second..second + 8].copy_from_slice(&a);
        reseal(&mut bytes);
        assert_non_canonical(&bytes, "index frame_offset");
    }

    #[test]
    fn huge_index_offset_is_rejected_without_truncating_casts() {
        let mut bytes = two_page_segment().bytes;
        bytes[48..56].copy_from_slice(&(u64::MAX - 7).to_le_bytes());
        reseal_header_and_file(&mut bytes);
        assert!(decode_ltx_segment(&bytes).is_err());
    }

    fn reseal_header_and_file(bytes: &mut [u8]) {
        let header_crc = crc64(&bytes[..56]);
        bytes[56..64].copy_from_slice(&header_crc.to_le_bytes());
        let file_crc_at = bytes.len() - 8;
        let file_crc = crc64(&bytes[..file_crc_at]);
        bytes[file_crc_at..].copy_from_slice(&file_crc.to_le_bytes());
    }
}
