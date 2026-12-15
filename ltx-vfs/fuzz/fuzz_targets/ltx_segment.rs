//! Fuzzes the LTX v2 decoders. The first byte picks a mode:
//!
//! - 0: the rest is a whole segment, decoded as is.
//! - 1: the rest is a whole segment whose checksums are recomputed first, so
//!   mutations reach the structural checks behind them.
//! - 2: the rest is `index_offset` (8 bytes), `page_size` (4 bytes), and the
//!   index tail that a cold reader fetches, with its index checksum
//!   recomputed.
//!
//! Anything a decoder accepts must re-encode to the same bytes.

#![no_main]

use libfuzzer_sys::fuzz_target;
use ltx_vfs::ltx::crc64;
use ltx_vfs::ltx::decode_ltx_header;
use ltx_vfs::ltx::decode_ltx_index_tail;
use ltx_vfs::ltx::decode_ltx_segment;
use ltx_vfs::ltx::encode_ltx_segment;
use ltx_vfs::ltx::LtxIndexEntry;
use ltx_vfs::ltx::LTX_HEADER_LEN;
use ltx_vfs::ltx::LTX_TRAILER_LEN;

const MIN_TAIL: usize = 8 + 8 + LTX_TRAILER_LEN;

fuzz_target!(|data: &[u8]| {
    let Some((&mode, rest)) = data.split_first() else {
        return;
    };
    match mode % 3 {
        0 => check_segment(rest),
        1 => {
            let mut bytes = rest.to_vec();
            reseal_segment(&mut bytes);
            check_segment(&bytes);
        }
        _ => {
            let Some((offset, rest)) = rest.split_first_chunk::<8>() else {
                return;
            };
            let Some((page_size, tail)) = rest.split_first_chunk::<4>() else {
                return;
            };
            let mut tail = tail.to_vec();
            reseal_index(&mut tail, 0);
            check_index_tail(
                &tail,
                u64::from_le_bytes(*offset),
                u32::from_le_bytes(*page_size),
            );
        }
    }
});

fn check_segment(bytes: &[u8]) {
    let header = decode_ltx_header(bytes);
    let Ok(seg) = decode_ltx_segment(bytes) else {
        return;
    };
    assert_eq!(header.as_ref(), Ok(&seg.header));
    let again = encode_ltx_segment(
        seg.header.page_size,
        seg.header.min_txid,
        seg.header.max_txid,
        seg.header.epoch,
        seg.header.db_size_pages,
        &seg.pages,
    )
    .expect("an accepted segment's fields re-encode");
    assert_eq!(again.bytes, bytes, "accepted segment is not canonical");
    assert_eq!(again.index, seg.index);
    let tail = &bytes[seg.header.index_offset as usize..];
    let entries = decode_ltx_index_tail(tail, seg.header.index_offset, seg.header.page_size)
        .expect("an accepted segment's tail decodes");
    assert_eq!(entries, seg.index);
}

fn check_index_tail(tail: &[u8], index_offset: u64, page_size: u32) {
    let Ok(entries) = decode_ltx_index_tail(tail, index_offset, page_size) else {
        return;
    };
    let body = encode_index_body(&entries);
    let crc_at = tail.len() - LTX_TRAILER_LEN - 8;
    assert_eq!(
        &tail[..crc_at],
        &body[..],
        "accepted index tail is not canonical"
    );
}

fn encode_index_body(entries: &[LtxIndexEntry]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&(entries.len() as u32).to_le_bytes());
    out.extend_from_slice(&[0; 4]);
    for e in entries {
        out.extend_from_slice(&e.pgno.to_le_bytes());
        out.extend_from_slice(&[e.page_kind as u8, 0, 0, 0]);
        out.extend_from_slice(&e.frame_offset.to_le_bytes());
        out.extend_from_slice(&e.frame_len.to_le_bytes());
        out.extend_from_slice(&[0; 4]);
        out.extend_from_slice(&e.frame_crc64.to_le_bytes());
    }
    out
}

/// Recomputes the header, index, and file checksums where the bytes are long
/// enough to hold them.
fn reseal_segment(bytes: &mut [u8]) {
    if bytes.len() < LTX_HEADER_LEN + MIN_TAIL {
        return;
    }
    let header_crc = crc64(&bytes[..56]);
    bytes[56..64].copy_from_slice(&header_crc.to_le_bytes());
    let index_offset = u64::from_le_bytes(bytes[48..56].try_into().expect("8-byte slice"));
    if let Ok(start) = usize::try_from(index_offset) {
        if start >= LTX_HEADER_LEN {
            reseal_index(bytes, start);
        }
    }
    let file_crc_at = bytes.len() - 8;
    let file_crc = crc64(&bytes[..file_crc_at]);
    bytes[file_crc_at..].copy_from_slice(&file_crc.to_le_bytes());
}

fn reseal_index(bytes: &mut [u8], start: usize) {
    if start
        .checked_add(MIN_TAIL)
        .is_none_or(|end| end > bytes.len())
    {
        return;
    }
    let crc_at = bytes.len() - LTX_TRAILER_LEN - 8;
    let crc = crc64(&bytes[start..crc_at]);
    bytes[crc_at..crc_at + 8].copy_from_slice(&crc.to_le_bytes());
}
