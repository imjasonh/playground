//! Packfile machinery (gitformat-pack(5)).
//!
//! Packs are the only object storage this server uses — there are no loose
//! objects. Every push streams its pack into R2 *unmodified* (so the client's
//! compression work is reused, and ingest is O(1) memory), and an index is
//! built alongside it. Reads use ranged R2 reads guided by the index; clones
//! reuse the compressed bytes verbatim wherever possible.
//!
//! * [`scan`] — incremental, chunk-at-a-time scanner that finds entry
//!   boundaries and hashes non-delta objects while the push is still
//!   streaming in.
//! * [`delta`] — the delta encoding: varints, apply, and header parsing
//!   shared by scan/read paths.
//! * [`index`] — resolves delta chains to assign every entry its final object
//!   id and type, and serializes the result as our `GSIX` index format.
//! * [`write`] — pack generation for fetch responses and repacking, with
//!   verbatim reuse of already-compressed entries.

pub mod delta;
pub mod index;
pub mod scan;
pub mod write;

pub use index::{EntryRecord, PackIndex};
pub use scan::{PackScanner, ScanEntry, ScannedPack};

/// Pack entry storage types (the on-disk header values).
pub const TYPE_OFS_DELTA: u8 = 6;
pub const TYPE_REF_DELTA: u8 = 7;

/// Delta chains longer than this are treated as corrupt (git's own packs
/// keep chains around 50; this bound only guards against malicious or
/// damaged input). Shared by push-time resolution and read-time
/// materialization.
pub const MAX_DELTA_CHAIN: usize = 10_000;

#[cfg(test)]
mod adversarial_tests {
    use super::*;
    use crate::object::{
        encode_tree, hash_object, parse_commit, parse_tree, ObjType, Oid, TreeEntry,
    };
    use crate::pack::delta::{apply_delta, encode_entry_header, literal_delta};
    use crate::pack::index::{resolve_pack, NoExternalBases};
    use crate::pack::write::{deflate, PackWriter};
    use crate::storage::MemStore;
    use futures::executor::block_on;
    use sha1::{Digest, Sha1};

    fn encode_ofs_offset(mut n: u64) -> Vec<u8> {
        let mut buf = vec![(n & 0x7f) as u8];
        while n >= 128 {
            n = (n >> 7) - 1;
            buf.push(0x80 | (n & 0x7f) as u8);
        }
        buf.reverse();
        buf
    }

    fn finalize_pack(mut body: Vec<u8>) -> Vec<u8> {
        let sum: [u8; 20] = Sha1::digest(&body).into();
        body.extend_from_slice(&sum);
        body
    }

    fn scan_and_resolve(pack: &[u8]) -> Result<Vec<EntryRecord>, String> {
        let mut scanner = PackScanner::new();
        scanner.feed(pack)?;
        let scanned = scanner.finish()?;
        let store = MemStore::new();
        block_on(resolve_pack(
            &store,
            "p",
            &scanned,
            &NoExternalBases,
            Some(pack),
        ))
    }

    #[test]
    fn rejects_inflated_size_lie_without_oom() {
        // Claim a 512 MiB blob in the entry header, but only provide a 5-byte
        // deflated payload. Scanner must reject on size mismatch without
        // allocating 512 MiB!
        let mut raw = Vec::new();
        raw.extend_from_slice(b"PACK");
        raw.extend_from_slice(&2u32.to_be_bytes());
        raw.extend_from_slice(&1u32.to_be_bytes());
        raw.extend_from_slice(&encode_entry_header(
            ObjType::Blob.pack_type(),
            512 * 1024 * 1024,
        ));
        raw.extend_from_slice(&deflate(b"tiny!"));
        let pack = finalize_pack(raw);

        let err = scan_and_resolve(&pack).unwrap_err();
        assert!(!err.is_empty());
    }

    #[test]
    fn rejects_delta_result_size_lie_without_oom() {
        // Regression test: a tiny delta claiming a multi-terabyte result_size
        // must fail cleanly without attempting a huge Vec::with_capacity.
        let base = b"hello";
        let mut delta = crate::pack::delta::encode_size_varint(base.len() as u64);
        delta.extend_from_slice(&crate::pack::delta::encode_size_varint(3_000_000_000_000));
        // Followed by a 1-byte literal insert, leaving result_size unmet.
        delta.push(1);
        delta.push(b'x');

        let err = apply_delta(base, &delta).unwrap_err();
        assert!(err.contains("result size mismatch"), "{err}");
    }

    #[test]
    fn rejects_cyclic_and_self_referencing_ref_deltas() {
        // 1) Self-referencing REF_DELTA (A -> A)
        let a_oid = hash_object(ObjType::Blob, b"self-cycle");
        let mut pw = PackWriter::new(1);
        let d = literal_delta(10, b"self-cycle");
        pw.add_ref_delta_precompressed(a_oid, d.len() as u64, &deflate(&d));
        let (pack, _) = pw.finish();
        assert!(scan_and_resolve(&pack).is_err());

        // 2) Two-node REF_DELTA cycle (A -> B, B -> A)
        let b_oid = hash_object(ObjType::Blob, b"node-b");
        let mut pw2 = PackWriter::new(2);
        let d_ab = literal_delta(6, b"self-cycle");
        let d_ba = literal_delta(10, b"node-b");
        pw2.add_ref_delta_precompressed(b_oid, d_ab.len() as u64, &deflate(&d_ab));
        pw2.add_ref_delta_precompressed(a_oid, d_ba.len() as u64, &deflate(&d_ba));
        let (pack2, _) = pw2.finish();
        assert!(scan_and_resolve(&pack2).is_err());
    }

    #[test]
    fn rejects_invalid_ofs_delta_offsets() {
        let base = b"hello ofs base";
        let delta = literal_delta(base.len(), b"hello ofs target");
        let z_base = deflate(base);
        let z_delta = deflate(&delta);

        // Case A: offset = 0 (points to self!)
        // Case B: offset larger than delta_offset (underflow before pack start!)
        // Case C: offset pointing into the middle of base entry (not an entry header!)
        for bad_rel in [0u64, 9999u64, 1u64] {
            let mut raw = Vec::new();
            raw.extend_from_slice(b"PACK");
            raw.extend_from_slice(&2u32.to_be_bytes());
            raw.extend_from_slice(&2u32.to_be_bytes());
            raw.extend_from_slice(&encode_entry_header(
                ObjType::Blob.pack_type(),
                base.len() as u64,
            ));
            raw.extend_from_slice(&z_base);
            raw.extend_from_slice(&encode_entry_header(TYPE_OFS_DELTA, delta.len() as u64));
            raw.extend_from_slice(&encode_ofs_offset(bad_rel));
            raw.extend_from_slice(&z_delta);
            let pack = finalize_pack(raw);

            assert!(
                scan_and_resolve(&pack).is_err(),
                "expected invalid OFS_DELTA rel={bad_rel} to be rejected"
            );
        }
    }

    #[test]
    fn rejects_wrong_entry_count_and_trailing_garbage() {
        // Header claims 5 entries, pack only contains 1.
        let mut raw = Vec::new();
        raw.extend_from_slice(b"PACK");
        raw.extend_from_slice(&2u32.to_be_bytes());
        raw.extend_from_slice(&5u32.to_be_bytes());
        raw.extend_from_slice(&encode_entry_header(ObjType::Blob.pack_type(), 3));
        raw.extend_from_slice(&deflate(b"abc"));
        let pack = finalize_pack(raw);
        assert!(scan_and_resolve(&pack).is_err());

        // Header claims 1 entry, but extra garbage bytes sit before trailer.
        let mut raw2 = Vec::new();
        raw2.extend_from_slice(b"PACK");
        raw2.extend_from_slice(&2u32.to_be_bytes());
        raw2.extend_from_slice(&1u32.to_be_bytes());
        raw2.extend_from_slice(&encode_entry_header(ObjType::Blob.pack_type(), 3));
        raw2.extend_from_slice(&deflate(b"abc"));
        raw2.extend_from_slice(b"EXTRA_TRAILING_BYTES");
        let pack2 = finalize_pack(raw2);
        assert!(scan_and_resolve(&pack2).is_err());
    }

    #[test]
    fn handles_unusual_valid_git_objects_symlinks_gitlinks_merges_empty_tree() {
        let exec_blob = b"#!/bin/sh\necho hi\n".to_vec();
        let link_blob = b"../target.txt".to_vec();
        let exec_oid = hash_object(ObjType::Blob, &exec_blob);
        let link_oid = hash_object(ObjType::Blob, &link_blob);
        let submod_oid = Oid::from_hex("1111111111111111111111111111111111111111").unwrap();

        let empty_tree: Vec<u8> = Vec::new();
        let empty_tree_oid = hash_object(ObjType::Tree, &empty_tree);

        let entries = vec![
            TreeEntry {
                mode: "120000".into(),
                name: "link".into(),
                oid: link_oid,
            },
            TreeEntry {
                mode: "100755".into(),
                name: "run.sh".into(),
                oid: exec_oid,
            },
            TreeEntry {
                mode: "160000".into(),
                name: "submod".into(),
                oid: submod_oid,
            },
        ];
        let tree_bytes = encode_tree(&entries);
        let tree_oid = hash_object(ObjType::Tree, &tree_bytes);

        let p1 = Oid::from_hex("2222222222222222222222222222222222222222").unwrap();
        let p2 = Oid::from_hex("3333333333333333333333333333333333333333").unwrap();
        let merge_commit = format!(
            "tree {}\nparent {}\nparent {}\nauthor A <a@b> 1700000000 +0000\ncommitter A <a@b> 1700000000 +0000\n\nmerge\n",
            tree_oid.to_hex(),
            p1.to_hex(),
            p2.to_hex(),
        )
        .into_bytes();
        let merge_oid = hash_object(ObjType::Commit, &merge_commit);

        let mut pw = PackWriter::new(5);
        pw.add_full(ObjType::Blob, &exec_blob);
        pw.add_full(ObjType::Blob, &link_blob);
        pw.add_full(ObjType::Tree, &empty_tree);
        pw.add_full(ObjType::Tree, &tree_bytes);
        pw.add_full(ObjType::Commit, &merge_commit);
        let (pack, _) = pw.finish();

        let recs = scan_and_resolve(&pack).expect("unusual valid pack must resolve");
        let idx = PackIndex::new(recs);
        assert!(idx.lookup(exec_oid).is_some());
        assert!(idx.lookup(link_oid).is_some());
        assert!(idx.lookup(empty_tree_oid).is_some());
        assert!(idx.lookup(tree_oid).is_some());
        assert!(idx.lookup(merge_oid).is_some());

        let parsed_tree = parse_tree(&tree_bytes).unwrap();
        assert_eq!(parsed_tree, entries);
        assert!(parse_tree(&empty_tree).unwrap().is_empty());

        let parsed_commit = parse_commit(&merge_commit).unwrap();
        assert_eq!(parsed_commit.parents, vec![p1, p2]);
    }

    #[test]
    fn byte_mutation_fuzz_pack_scanner_resolver_delta_tree_commit_never_panic() {
        // Simple deterministic xorshift64 PRNG.
        struct Rng(u64);
        impl Rng {
            fn next(&mut self) -> u64 {
                let mut x = self.0;
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                self.0 = x;
                x
            }
            fn range(&mut self, n: usize) -> usize {
                (self.next() as usize) % n.max(1)
            }
        }

        // Seed corpus of valid packs (full, REF_DELTA, OFS_DELTA, empty).
        let base = b"hello adversarial packfile testing\n".to_vec();
        let target = b"hello adversarial packfile testing\nline2\n".to_vec();
        let base_oid = hash_object(ObjType::Blob, &base);
        let delta = literal_delta(base.len(), &target);

        let mut pw1 = PackWriter::new(2);
        pw1.add_full(ObjType::Blob, &base);
        pw1.add_ref_delta_precompressed(base_oid, delta.len() as u64, &deflate(&delta));
        let (ref_pack, _) = pw1.finish();

        let mut ofs_raw = Vec::new();
        ofs_raw.extend_from_slice(b"PACK");
        ofs_raw.extend_from_slice(&2u32.to_be_bytes());
        ofs_raw.extend_from_slice(&2u32.to_be_bytes());
        let base_off = ofs_raw.len() as u64;
        ofs_raw.extend_from_slice(&encode_entry_header(
            ObjType::Blob.pack_type(),
            base.len() as u64,
        ));
        ofs_raw.extend_from_slice(&deflate(&base));
        let delta_off = ofs_raw.len() as u64;
        ofs_raw.extend_from_slice(&encode_entry_header(TYPE_OFS_DELTA, delta.len() as u64));
        ofs_raw.extend_from_slice(&encode_ofs_offset(delta_off - base_off));
        ofs_raw.extend_from_slice(&deflate(&delta));
        let ofs_pack = finalize_pack(ofs_raw);

        let (empty_pack, _) = PackWriter::new(0).finish();
        let corpus = [ref_pack, ofs_pack, empty_pack];

        let mut rng = Rng(0xbadc_0ffe_e123_4567);
        for iter in 0..1_500 {
            let mut mutated = corpus[rng.range(corpus.len())].clone();
            let op = rng.range(6);
            match op {
                0 if !mutated.is_empty() => {
                    // Single bit flip
                    let pos = rng.range(mutated.len());
                    mutated[pos] ^= 1 << (rng.next() & 7);
                }
                1 if mutated.len() > 20 => {
                    // Corrupt body byte AND recompute valid SHA-1 trailer so
                    // PackScanner actually parses past checksum validation!
                    let body_len = mutated.len() - 20;
                    let pos = rng.range(body_len);
                    mutated[pos] ^= (rng.next() as u8).max(1);
                    let sum: [u8; 20] = Sha1::digest(&mutated[..body_len]).into();
                    mutated[body_len..].copy_from_slice(&sum);
                }
                2 if !mutated.is_empty() => {
                    // Truncate at arbitrary byte boundary
                    let cut = rng.range(mutated.len());
                    mutated.truncate(cut);
                }
                3 => {
                    // Insert random bytes
                    let pos = rng.range(mutated.len() + 1);
                    let byte = rng.next() as u8;
                    mutated.insert(pos, byte);
                }
                4 if !mutated.is_empty() => {
                    // Delete a byte
                    let pos = rng.range(mutated.len());
                    mutated.remove(pos);
                }
                _ => {
                    // Completely random bytes (0..64B)
                    let len = rng.range(64);
                    mutated = (0..len).map(|_| rng.next() as u8).collect();
                }
            }

            // Stream in varied chunk sizes (including 1-byte chunks) through
            // PackScanner + resolve_pack — must never panic!
            let chunk_size = [1, 3, 7, 19, 64][iter % 5];
            let mut scanner = PackScanner::new();
            let mut feed_ok = true;
            for chunk in mutated.chunks(chunk_size) {
                if scanner.feed(chunk).is_err() {
                    feed_ok = false;
                    break;
                }
            }
            if feed_ok {
                if let Ok(scanned) = scanner.finish() {
                    let store = MemStore::new();
                    let _ = block_on(resolve_pack(
                        &store,
                        "fuzz",
                        &scanned,
                        &NoExternalBases,
                        Some(&mutated),
                    ));
                }
            }

            // Also fuzz apply_delta, parse_tree, and parse_commit on the same mutated bytes.
            let _ = apply_delta(&base, &mutated);
            let _ = parse_tree(&mutated);
            let _ = parse_commit(&mutated);
        }
    }
}
