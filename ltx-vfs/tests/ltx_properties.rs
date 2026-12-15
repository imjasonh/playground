//! Property tests for the LTX v2 segment codec and the metadata envelope.
//!
//! Random valid inputs must round-trip byte for byte. Every single-bit flip,
//! every truncation, and every change to a length field must be rejected,
//! including when the checksums are recomputed so that only the structural
//! checks stand between the change and a successful decode.

use ltx_vfs::ltx::crc64;
use ltx_vfs::ltx::decode_ltx_header;
use ltx_vfs::ltx::decode_ltx_index_tail;
use ltx_vfs::ltx::decode_ltx_segment;
use ltx_vfs::ltx::encode_ltx_segment;
use ltx_vfs::ltx::EncodedSegment;
use ltx_vfs::ltx::LTX_INDEX_ENTRY_LEN;
use ltx_vfs::ltx::LTX_TRAILER_LEN;
use ltx_vfs::pagemap::decode_metadata;
use ltx_vfs::pagemap::encode_metadata;
use ltx_vfs::pagemap::BranchRef;
use ltx_vfs::pagemap::LeaseDoc;
use ltx_vfs::pagemap::Manifest;
use ltx_vfs::pagemap::RefState;
use ltx_vfs::pagemap::SegmentMeta;
use proptest::prelude::*;
use std::collections::BTreeMap;

const PAGE_TYPE_BYTES: [u8; 6] = [0x00, 0x02, 0x05, 0x0a, 0x0d, 0xff];

fn page_bytes(page_size: u32, first: u8, seed: u64) -> Vec<u8> {
    let mut state = seed | 1;
    let mut page = Vec::with_capacity(page_size as usize);
    page.push(first);
    while page.len() < page_size as usize {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        page.push(state as u8);
    }
    page
}

#[derive(Debug, Clone)]
struct SegmentInput {
    page_size: u32,
    min_txid: u64,
    max_txid: u64,
    epoch: u64,
    db_size_pages: u32,
    pages: BTreeMap<u32, Vec<u8>>,
}

impl SegmentInput {
    fn encode(&self) -> EncodedSegment {
        encode_ltx_segment(
            self.page_size,
            self.min_txid,
            self.max_txid,
            self.epoch,
            self.db_size_pages,
            &self.pages,
        )
        .expect("generated inputs are valid")
    }
}

fn segment_input(
    page_sizes: &'static [u32],
    pages: std::ops::RangeInclusive<usize>,
) -> impl Strategy<Value = SegmentInput> {
    (
        prop::sample::select(page_sizes),
        1u64..u64::MAX / 2,
        0u64..1_000,
        any::<u64>(),
        any::<u32>(),
        prop::collection::btree_map(
            1u32..=u32::MAX,
            (prop::sample::select(&PAGE_TYPE_BYTES[..]), any::<u64>()),
            pages,
        ),
    )
        .prop_map(|(page_size, min_txid, span, epoch, db_size_pages, specs)| {
            let pages = specs
                .into_iter()
                .map(|(pgno, (first, seed))| (pgno, page_bytes(page_size, first, seed)))
                .collect();
            SegmentInput {
                page_size,
                min_txid,
                max_txid: min_txid + span,
                epoch,
                db_size_pages,
                pages,
            }
        })
}

/// Recomputes the header, index, and file checksums. `index_offset` is where
/// the index really starts, which a test may have overwritten in the header.
fn reseal(bytes: &mut [u8], index_offset: usize) {
    let header_crc = crc64(&bytes[..56]);
    bytes[56..64].copy_from_slice(&header_crc.to_le_bytes());
    let index_crc_at = bytes.len() - LTX_TRAILER_LEN - 8;
    let index_crc = crc64(&bytes[index_offset..index_crc_at]);
    bytes[index_crc_at..index_crc_at + 8].copy_from_slice(&index_crc.to_le_bytes());
    let file_crc_at = bytes.len() - 8;
    let file_crc = crc64(&bytes[..file_crc_at]);
    bytes[file_crc_at..].copy_from_slice(&file_crc.to_le_bytes());
}

/// Overwrites a little-endian length field, reseals, and checks that both the
/// full decoder and the cold reader's index decoder reject the result.
fn assert_length_change_rejected(enc: &EncodedSegment, at: usize, width: usize, value: u64) {
    let original = &enc.bytes[at..at + width];
    let replacement = &value.to_le_bytes()[..width];
    if original == replacement {
        return;
    }
    let mut bytes = enc.bytes.clone();
    bytes[at..at + width].copy_from_slice(replacement);
    let index_offset = enc.header.index_offset as usize;
    reseal(&mut bytes, index_offset);
    assert!(
        decode_ltx_segment(&bytes).is_err(),
        "segment decoded with field at {at} set to {value}"
    );
    let header_ok = decode_ltx_header(&bytes).ok();
    if let Some(header) = header_ok {
        let tail_ok = decode_ltx_index_tail(
            &bytes[index_offset..],
            header.index_offset,
            header.page_size,
        )
        .is_ok_and(|entries| entries.len() == header.page_count as usize);
        assert!(
            !tail_ok,
            "header and index tail both decoded with field at {at} set to {value}"
        );
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    #[test]
    fn valid_segments_round_trip(input in segment_input(&[512, 1024, 4096, 65536], 0..=6)) {
        let enc = input.encode();
        let dec = decode_ltx_segment(&enc.bytes).expect("encoder output decodes");
        prop_assert_eq!(&dec.header, &enc.header);
        prop_assert_eq!(&dec.index, &enc.index);
        prop_assert_eq!(&dec.pages, &input.pages);
        let tail = &enc.bytes[enc.header.index_offset as usize..];
        let entries = decode_ltx_index_tail(tail, enc.header.index_offset, input.page_size)
            .expect("encoder tail decodes");
        prop_assert_eq!(&entries, &enc.index);
        let again = encode_ltx_segment(
            dec.header.page_size,
            dec.header.min_txid,
            dec.header.max_txid,
            dec.header.epoch,
            dec.header.db_size_pages,
            &dec.pages,
        )
        .expect("decoded fields re-encode");
        prop_assert_eq!(again.bytes, enc.bytes);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(12))]

    #[test]
    fn every_single_bit_flip_is_rejected(input in segment_input(&[512], 0..=2)) {
        let enc = input.encode();
        let index_offset = enc.header.index_offset as usize;
        for bit in 0..enc.bytes.len() * 8 {
            let mut bytes = enc.bytes.clone();
            bytes[bit / 8] ^= 1 << (bit % 8);
            prop_assert!(decode_ltx_segment(&bytes).is_err(), "bit {} flip decoded", bit);
            // The cold reader checks the index checksum, not the file
            // checksum, which covers the frames it fetches separately.
            if bit / 8 >= index_offset && bit / 8 < enc.bytes.len() - 8 {
                prop_assert!(
                    decode_ltx_index_tail(&bytes[index_offset..], enc.header.index_offset, 512)
                        .is_err(),
                    "bit {} flip decoded as an index tail",
                    bit
                );
            }
        }
    }

    #[test]
    fn every_truncation_is_rejected(input in segment_input(&[512], 0..=2)) {
        let enc = input.encode();
        for len in 0..enc.bytes.len() {
            prop_assert!(decode_ltx_segment(&enc.bytes[..len]).is_err(), "prefix of {} decoded", len);
        }
        let index_offset = enc.header.index_offset as usize;
        let tail = &enc.bytes[index_offset..];
        for len in 0..tail.len() {
            prop_assert!(
                decode_ltx_index_tail(&tail[..len], enc.header.index_offset, 512).is_err(),
                "index tail prefix of {} decoded",
                len
            );
            prop_assert!(
                decode_ltx_index_tail(&tail[tail.len() - len..], enc.header.index_offset, 512)
                    .is_err(),
                "index tail suffix of {} decoded",
                len
            );
        }
        let mut longer = enc.bytes.clone();
        longer.push(0);
        prop_assert!(decode_ltx_segment(&longer).is_err());
    }

    #[test]
    fn every_length_field_change_is_rejected(
        input in segment_input(&[512, 1024], 1..=3),
        noise in any::<u64>(),
    ) {
        let enc = input.encode();
        let page_size = u64::from(input.page_size);
        let page_count = u64::from(enc.header.page_count);
        let index_offset = enc.header.index_offset;

        for value in [256, 512, 1024, 2048, 4096, 65536, 131072, page_size + 1, noise & 0xffff_ffff] {
            assert_length_change_rejected(&enc, 12, 4, value);
        }
        for value in [page_count + 1, page_count.wrapping_sub(1) & 0xffff_ffff, noise & 0xffff_ffff] {
            assert_length_change_rejected(&enc, 44, 4, value);
        }
        for value in [
            index_offset + 1,
            index_offset - 1,
            index_offset + page_size,
            index_offset.wrapping_sub(page_size),
            0,
            u64::MAX,
            noise,
        ] {
            assert_length_change_rejected(&enc, 48, 8, value);
        }
        let idx = index_offset as usize;
        for value in [page_count + 1, page_count.wrapping_sub(1) & 0xffff_ffff, noise & 0xffff_ffff] {
            assert_length_change_rejected(&enc, idx, 4, value);
        }
        for slot in 0..enc.index.len() {
            let frame_len_at = idx + 8 + slot * LTX_INDEX_ENTRY_LEN + 16;
            for value in [page_size / 2, page_size * 2, page_size + 1, 0, noise & 0xffff_ffff] {
                assert_length_change_rejected(&enc, frame_len_at, 4, value);
            }
            let frame_offset_at = idx + 8 + slot * LTX_INDEX_ENTRY_LEN + 8;
            let frame_offset = enc.index[slot].frame_offset;
            for value in [frame_offset + 1, frame_offset - 1, frame_offset + page_size, noise] {
                assert_length_change_rejected(&enc, frame_offset_at, 8, value);
            }
        }
    }
}

fn label() -> impl Strategy<Value = String> {
    "[a-zA-Z0-9._-]{1,24}"
}

fn manifest() -> impl Strategy<Value = Manifest> {
    let segment = (
        any::<u8>(),
        any::<u64>(),
        any::<u64>(),
        label(),
        any::<u64>(),
        any::<u64>(),
    )
        .prop_map(
            |(level, min_txid, max_txid, key, bytes, index_offset)| SegmentMeta {
                level,
                min_txid,
                max_txid,
                key,
                bytes,
                index_offset,
            },
        );
    (
        label(),
        any::<u64>(),
        any::<u64>(),
        any::<u64>(),
        any::<u32>(),
        any::<u32>(),
        prop::option::of(label()),
        prop::collection::vec(segment, 0..4),
    )
        .prop_map(
            |(
                branch,
                epoch,
                tip_txid,
                base_txid,
                page_size,
                db_size_pages,
                pre_deploy_manifest,
                segments,
            )| {
                Manifest {
                    branch,
                    epoch,
                    tip_txid,
                    base_txid,
                    page_size,
                    db_size_pages,
                    pre_deploy_manifest,
                    segments,
                }
            },
        )
}

fn branch_ref() -> impl Strategy<Value = BranchRef> {
    let state = prop_oneof![
        Just(RefState::Live),
        any::<i64>().prop_map(|until_ms| RefState::Forking { until_ms }),
        Just(RefState::Abandoned),
    ];
    (
        label(),
        prop::option::of(label()),
        any::<u64>(),
        prop::option::of(label()),
        (label(), label()),
        any::<bool>(),
        any::<i64>(),
        prop::option::of(any::<i64>()),
        state,
    )
        .prop_map(
            |(
                branch,
                parent_branch,
                fork_txid,
                fork_manifest,
                (head_manifest, lease_key),
                protected,
                created_at_ms,
                expires_at_ms,
                state,
            )| {
                BranchRef {
                    branch,
                    parent_branch,
                    fork_txid,
                    fork_manifest,
                    head_manifest,
                    lease_key,
                    protected,
                    created_at_ms,
                    expires_at_ms,
                    state,
                }
            },
        )
}

fn assert_envelope_damage_rejected<T>(encoded: &[u8])
where
    T: serde::de::DeserializeOwned + std::fmt::Debug,
{
    for bit in 0..encoded.len() * 8 {
        let mut bytes = encoded.to_vec();
        bytes[bit / 8] ^= 1 << (bit % 8);
        assert!(
            decode_metadata::<T>(&bytes).is_err(),
            "bit {bit} flip decoded"
        );
    }
    for len in 0..encoded.len() {
        assert!(
            decode_metadata::<T>(&encoded[..len]).is_err(),
            "prefix of {len} decoded"
        );
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn manifests_round_trip_and_reject_damage(doc in manifest()) {
        let encoded = encode_metadata(&doc);
        prop_assert_eq!(decode_metadata::<Manifest>(&encoded), Ok(doc));
        assert_envelope_damage_rejected::<Manifest>(&encoded);
    }

    #[test]
    fn refs_round_trip_and_reject_damage(doc in branch_ref()) {
        let encoded = encode_metadata(&doc);
        prop_assert_eq!(decode_metadata::<BranchRef>(&encoded), Ok(doc));
        assert_envelope_damage_rejected::<BranchRef>(&encoded);
    }

    #[test]
    fn leases_round_trip_and_reject_damage(
        leader_id in label(),
        epoch in any::<u64>(),
        expires_at_ms in any::<i64>(),
        leader_url in prop::option::of("https://[a-z]{1,12}\\.example/[a-z0-9/]{0,12}"),
    ) {
        let doc = LeaseDoc { leader_id, epoch, expires_at_ms, leader_url };
        let encoded = encode_metadata(&doc);
        prop_assert_eq!(decode_metadata::<LeaseDoc>(&encoded), Ok(doc));
        assert_envelope_damage_rejected::<LeaseDoc>(&encoded);
    }
}
