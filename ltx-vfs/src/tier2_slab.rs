//! File-backed Tier 2 cache: a memory-mapped ring of fixed-size page slots.
//!
//! The file (conventionally `tier2.slab`, on local NVMe) starts with a
//! 4096-byte header that records the slot size and count, followed by the
//! slots. Each slot has a 64-byte header and room for one page:
//!
//! | Offset | Field |
//! | --- | --- |
//! | 0 | `seq`: even when the slot is stable, odd while it is being written |
//! | 8 | `generation`: the write number, which grows by one for each write |
//! | 16 | `key_hash`: a 64-bit hash of the segment key and page number |
//! | 24 | page length in the low 32 bits, `SLOT_MAGIC` in the high 32 bits |
//! | 32 | CRC64 of the page |
//! | 40 | CRC64 of the four fields at offsets 8 through 39 |
//!
//! Writes go to slots in ring order, so the slot after the one with the
//! highest generation holds the oldest page. One writer at a time fills a
//! slot under a sequence lock. Readers don't lock: they find a slot through
//! an in-memory open-addressing index of atomics, copy the page, and keep it
//! only when the sequence number didn't move, the key hash matches, and the
//! page's CRC64 matches both the slot header and the CRC64 the segment index
//! expects. Anything else is a miss, and the caller reads object storage.
//!
//! The index lives only in memory. [`Tier2RingSlab::open`] rebuilds it by
//! scanning the slots, and leaves out a slot that a crash tore or that later
//! bytes corrupted.

use crate::cache::FrameKey;
use crate::cache::Tier2Cache;
use crate::ltx::crc64;
use memmap2::MmapRaw;
use std::fmt;
use std::fs::File;
use std::fs::OpenOptions;
use std::io;
use std::os::unix::fs::FileExt;
use std::path::Path;
use std::path::PathBuf;
use std::sync::atomic::fence;
use std::sync::atomic::AtomicU64;
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering;
use std::sync::Mutex;

const FILE_MAGIC: &[u8; 8] = b"LTXSLAB1";
const FILE_VERSION: u32 = 1;
const FILE_HEADER_BYTES: usize = 4096;
const SLOT_HEADER_BYTES: usize = 64;
const SLOT_MAGIC: u32 = 0x544f_4c53;
const MAX_PROBE: usize = 32;

const W_SEQ: usize = 0;
const W_GENERATION: usize = 1;
const W_KEY_HASH: usize = 2;
const W_LEN_MAGIC: usize = 3;
const W_PAGE_CRC: usize = 4;
const W_HEADER_CRC: usize = 5;

/// A memory-mapped ring slab that implements [`Tier2Cache`].
///
/// The slab takes an exclusive advisory lock on its file, so two processes
/// can't share one.
pub struct Tier2RingSlab {
    path: PathBuf,
    map: MmapRaw,
    _file: File,
    slot_count: usize,
    slot_bytes: usize,
    page_capacity: usize,
    index: Box<[AtomicU64]>,
    index_mask: usize,
    len: AtomicUsize,
    writer: Mutex<RingCursor>,
}

#[derive(Debug)]
struct RingCursor {
    next_slot: usize,
    next_generation: u64,
}

/// Where a reopened slab's pages came from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SlabRecovery {
    /// Slots whose header and page checked out and went into the index.
    pub recovered: usize,
    /// Written slots left out of the index because a write was torn or a
    /// checksum failed.
    pub discarded: usize,
}

impl Tier2RingSlab {
    /// Opens the slab at `path`, or creates it. The slab holds as many slots
    /// of `page_capacity` bytes as fit in `max_bytes`, and at least one.
    ///
    /// A file written with another slot size or count starts over empty.
    pub fn open(
        path: impl AsRef<Path>,
        max_bytes: usize,
        page_capacity: usize,
    ) -> io::Result<Self> {
        Self::open_with_recovery(path, max_bytes, page_capacity).map(|(slab, _)| slab)
    }

    /// Like [`Tier2RingSlab::open`], and also reports what the scan found.
    pub fn open_with_recovery(
        path: impl AsRef<Path>,
        max_bytes: usize,
        page_capacity: usize,
    ) -> io::Result<(Self, SlabRecovery)> {
        let path = path.as_ref().to_path_buf();
        if page_capacity == 0 || page_capacity > u32::MAX as usize {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "page capacity must be between 1 and u32::MAX bytes",
            ));
        }
        let slot_bytes = (SLOT_HEADER_BYTES + page_capacity).next_multiple_of(SLOT_HEADER_BYTES);
        let slot_count = (max_bytes / slot_bytes).clamp(1, u32::MAX as usize - 1);
        let file_bytes = FILE_HEADER_BYTES + slot_count * slot_bytes;

        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(&path)?;
        file.try_lock().map_err(|err| {
            io::Error::new(
                io::ErrorKind::WouldBlock,
                format!("{} is in use by another slab: {err}", path.display()),
            )
        })?;
        let header = file_header(slot_count, page_capacity);
        let reuse = file.metadata()?.len() == file_bytes as u64 && read_header(&file)? == header;
        if !reuse {
            file.set_len(0)?;
            file.set_len(file_bytes as u64)?;
            write_header(&file, &header)?;
        }

        let map = MmapRaw::map_raw(&file)?;
        let index_len = (slot_count * 2).next_power_of_two().max(64);
        let slab = Self {
            path,
            map,
            _file: file,
            slot_count,
            slot_bytes,
            page_capacity,
            index: (0..index_len).map(|_| AtomicU64::new(0)).collect(),
            index_mask: index_len - 1,
            len: AtomicUsize::new(0),
            writer: Mutex::new(RingCursor {
                next_slot: 0,
                next_generation: 1,
            }),
        };
        let recovery = slab.rebuild_index();
        Ok((slab, recovery))
    }

    /// Returns the number of slots in the ring.
    pub fn slot_count(&self) -> usize {
        self.slot_count
    }

    /// Returns the largest page the slab caches.
    pub fn page_capacity(&self) -> usize {
        self.page_capacity
    }

    fn rebuild_index(&self) -> SlabRecovery {
        let mut valid = Vec::new();
        let mut discarded = 0;
        for slot in 0..self.slot_count {
            let words = self.slot_words(slot);
            if words[W_SEQ].load(Ordering::Relaxed) == 0 {
                continue;
            }
            match self.read_slot(slot) {
                Some((generation, key_hash, _)) => valid.push((generation, slot, key_hash)),
                None => discarded += 1,
            }
        }
        valid.sort_unstable();
        let mut cursor = self.writer.lock().expect("slab writer mutex");
        if let Some(&(generation, slot, _)) = valid.last() {
            cursor.next_slot = (slot + 1) % self.slot_count;
            cursor.next_generation = generation + 1;
        }
        let mut recovered = 0;
        for &(_, slot, key_hash) in &valid {
            if self.find(key_hash).is_none() && self.index_insert(key_hash, slot) {
                recovered += 1;
            }
        }
        SlabRecovery {
            recovered,
            discarded: discarded + valid.len() - recovered,
        }
    }

    fn slot_offset(&self, slot: usize) -> usize {
        FILE_HEADER_BYTES + slot * self.slot_bytes
    }

    fn slot_words(&self, slot: usize) -> &[AtomicU64] {
        debug_assert!(slot < self.slot_count);
        // SAFETY: the mapping covers every slot and lives as long as `self`.
        // A slot starts at a multiple of 64 bytes from the page-aligned base,
        // so its header words are aligned for `AtomicU64`, and every access
        // to mapped bytes goes through atomics.
        unsafe {
            std::slice::from_raw_parts(
                self.map.as_mut_ptr().add(self.slot_offset(slot)) as *const AtomicU64,
                SLOT_HEADER_BYTES / 8,
            )
        }
    }

    fn page_words(&self, slot: usize) -> &[AtomicU64] {
        // SAFETY: as in `slot_words`. The page area follows the 64-byte slot
        // header and is a whole number of words, because `slot_bytes` is a
        // multiple of 64.
        unsafe {
            std::slice::from_raw_parts(
                self.map
                    .as_mut_ptr()
                    .add(self.slot_offset(slot) + SLOT_HEADER_BYTES)
                    as *const AtomicU64,
                (self.slot_bytes - SLOT_HEADER_BYTES) / 8,
            )
        }
    }

    /// Reads one slot under its sequence lock. Returns its generation, key
    /// hash, and page when the slot is stable and both checksums pass.
    fn read_slot(&self, slot: usize) -> Option<(u64, u64, Vec<u8>)> {
        let words = self.slot_words(slot);
        let seq = words[W_SEQ].load(Ordering::Acquire);
        if seq == 0 || seq & 1 == 1 {
            return None;
        }
        let generation = words[W_GENERATION].load(Ordering::Relaxed);
        let key_hash = words[W_KEY_HASH].load(Ordering::Relaxed);
        let len_magic = words[W_LEN_MAGIC].load(Ordering::Relaxed);
        let page_crc = words[W_PAGE_CRC].load(Ordering::Relaxed);
        let header_crc = words[W_HEADER_CRC].load(Ordering::Relaxed);
        let len = (len_magic & 0xffff_ffff) as usize;
        if (len_magic >> 32) as u32 != SLOT_MAGIC || len > self.page_capacity {
            return None;
        }
        let mut page = vec![0u8; len.next_multiple_of(8)];
        for (chunk, word) in page
            .as_chunks_mut::<8>()
            .0
            .iter_mut()
            .zip(self.page_words(slot))
        {
            *chunk = word.load(Ordering::Relaxed).to_le_bytes();
        }
        page.truncate(len);
        fence(Ordering::Acquire);
        if words[W_SEQ].load(Ordering::Relaxed) != seq {
            return None;
        }
        if slot_header_crc(generation, key_hash, len_magic, page_crc) != header_crc
            || crc64(&page) != page_crc
        {
            return None;
        }
        Some((generation, key_hash, page))
    }

    fn probe(&self, key_hash: u64) -> impl Iterator<Item = &AtomicU64> {
        let home = key_hash as usize;
        (0..MAX_PROBE).map(move |i| &self.index[(home.wrapping_add(i)) & self.index_mask])
    }

    /// Returns the slot that the index maps `key_hash` to. The caller still
    /// checks the slot's header, because it can change at any time.
    fn find(&self, key_hash: u64) -> Option<usize> {
        let tag = key_hash >> 32;
        self.probe(key_hash).find_map(|entry| {
            let value = entry.load(Ordering::Acquire);
            if value == 0 || value >> 32 != tag {
                return None;
            }
            let slot = (value & 0xffff_ffff) as usize - 1;
            (self.slot_words(slot)[W_KEY_HASH].load(Ordering::Relaxed) == key_hash).then_some(slot)
        })
    }

    fn index_insert(&self, key_hash: u64, slot: usize) -> bool {
        let value = ((key_hash >> 32) << 32) | (slot as u64 + 1);
        for entry in self.probe(key_hash) {
            if entry.load(Ordering::Relaxed) == 0 {
                entry.store(value, Ordering::Release);
                self.len.fetch_add(1, Ordering::Relaxed);
                return true;
            }
        }
        false
    }

    fn index_remove(&self, key_hash: u64, slot: usize) {
        let value = ((key_hash >> 32) << 32) | (slot as u64 + 1);
        for entry in self.probe(key_hash) {
            if entry.load(Ordering::Relaxed) == value {
                entry.store(0, Ordering::Release);
                self.len.fetch_sub(1, Ordering::Relaxed);
                return;
            }
        }
    }
}

impl Tier2Cache for Tier2RingSlab {
    fn get(&self, key: &FrameKey, expected_crc64: u64) -> Option<Vec<u8>> {
        let key_hash = frame_key_hash(key);
        let slot = self.find(key_hash)?;
        let (_, slot_key_hash, page) = self.read_slot(slot)?;
        (slot_key_hash == key_hash && crc64(&page) == expected_crc64).then_some(page)
    }

    fn put(&self, key: &FrameKey, data: &[u8], frame_crc64: u64) {
        if data.len() > self.page_capacity {
            return;
        }
        let key_hash = frame_key_hash(key);
        let mut cursor = self.writer.lock().expect("slab writer mutex");
        if self.find(key_hash).is_some() {
            return;
        }
        let slot = cursor.next_slot;
        let generation = cursor.next_generation;
        cursor.next_slot = (slot + 1) % self.slot_count;
        cursor.next_generation += 1;

        let words = self.slot_words(slot);
        let old_key_hash = words[W_KEY_HASH].load(Ordering::Relaxed);
        self.index_remove(old_key_hash, slot);

        let seq = words[W_SEQ].load(Ordering::Relaxed);
        let seq = seq + (seq & 1);
        words[W_SEQ].store(seq + 1, Ordering::Relaxed);
        fence(Ordering::Release);
        for (word, chunk) in self.page_words(slot).iter().zip(data.chunks(8)) {
            let mut bytes = [0u8; 8];
            bytes[..chunk.len()].copy_from_slice(chunk);
            word.store(u64::from_le_bytes(bytes), Ordering::Relaxed);
        }
        let len_magic = (u64::from(SLOT_MAGIC) << 32) | data.len() as u64;
        words[W_GENERATION].store(generation, Ordering::Relaxed);
        words[W_KEY_HASH].store(key_hash, Ordering::Relaxed);
        words[W_LEN_MAGIC].store(len_magic, Ordering::Relaxed);
        words[W_PAGE_CRC].store(frame_crc64, Ordering::Relaxed);
        words[W_HEADER_CRC].store(
            slot_header_crc(generation, key_hash, len_magic, frame_crc64),
            Ordering::Relaxed,
        );
        words[W_SEQ].store(seq + 2, Ordering::Release);
        self.index_insert(key_hash, slot);
    }

    fn len(&self) -> usize {
        self.len.load(Ordering::Relaxed)
    }

    fn corrupt_tail_entry_for_test(&self) -> bool {
        let cursor = self.writer.lock().expect("slab writer mutex");
        if cursor.next_generation == 1 {
            return false;
        }
        let slot = (cursor.next_slot + self.slot_count - 1) % self.slot_count;
        self.page_words(slot)[0].fetch_xor(0xff, Ordering::Relaxed);
        true
    }
}

impl fmt::Debug for Tier2RingSlab {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Tier2RingSlab")
            .field("path", &self.path)
            .field("slot_count", &self.slot_count)
            .field("page_capacity", &self.page_capacity)
            .field("len", &self.len())
            .finish()
    }
}

fn file_header(slot_count: usize, page_capacity: usize) -> [u8; 32] {
    let mut header = [0u8; 32];
    header[..8].copy_from_slice(FILE_MAGIC);
    header[8..12].copy_from_slice(&FILE_VERSION.to_le_bytes());
    header[12..16].copy_from_slice(&(page_capacity as u32).to_le_bytes());
    header[16..24].copy_from_slice(&(slot_count as u64).to_le_bytes());
    let crc = crc64(&header[..24]);
    header[24..].copy_from_slice(&crc.to_le_bytes());
    header
}

fn read_header(file: &File) -> io::Result<[u8; 32]> {
    let mut header = [0u8; 32];
    file.read_exact_at(&mut header, 0)?;
    Ok(header)
}

fn write_header(file: &File, header: &[u8; 32]) -> io::Result<()> {
    file.write_all_at(header, 0)
}

fn slot_header_crc(generation: u64, key_hash: u64, len_magic: u64, page_crc: u64) -> u64 {
    let mut bytes = [0u8; 32];
    for (i, word) in [generation, key_hash, len_magic, page_crc]
        .iter()
        .enumerate()
    {
        bytes[i * 8..i * 8 + 8].copy_from_slice(&word.to_le_bytes());
    }
    crc64(&bytes)
}

/// Hashes a frame key with 64-bit FNV-1a and a SplitMix64 finish, so that
/// both the low bits (the index slot) and the high bits (the tag) spread.
fn frame_key_hash(key: &FrameKey) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for &byte in key
        .segment_key
        .as_bytes()
        .iter()
        .chain(&[0xff])
        .chain(&key.pgno.to_le_bytes())
    {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash ^= hash >> 30;
    hash = hash.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    hash ^= hash >> 27;
    hash = hash.wrapping_mul(0x94d0_49bb_1331_11eb);
    hash ^ (hash >> 31)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::LtxDatabase;
    use crate::engine::SqlValue;
    use crate::sequencer::NodeConfig;
    use crate::store::MemObjectStore;
    use crate::store::SyncObjectStore;
    use std::sync::Arc;

    const PAGE: usize = 512;

    fn key(pgno: u32) -> FrameKey {
        FrameKey::new(Arc::from("main/l0/0000000000000001.ltx"), pgno)
    }

    fn page(pgno: u32) -> Vec<u8> {
        (0..PAGE)
            .map(|i| (i as u32 ^ pgno.wrapping_mul(31)) as u8)
            .collect()
    }

    fn put(slab: &Tier2RingSlab, pgno: u32) {
        let data = page(pgno);
        slab.put(&key(pgno), &data, crc64(&data));
    }

    fn hit(slab: &Tier2RingSlab, pgno: u32) -> bool {
        let data = page(pgno);
        match slab.get(&key(pgno), crc64(&data)) {
            Some(got) => {
                assert_eq!(got, data, "page {pgno}");
                true
            }
            None => false,
        }
    }

    fn slab_bytes(slots: usize) -> usize {
        slots * (SLOT_HEADER_BYTES + PAGE)
    }

    fn flip_byte(path: &Path, offset: usize) {
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .open(path)
            .unwrap();
        let mut byte = [0u8; 1];
        file.read_exact_at(&mut byte, offset as u64).unwrap();
        byte[0] ^= 0x01;
        file.write_all_at(&byte, offset as u64).unwrap();
    }

    fn slot_offset(slot: usize) -> usize {
        FILE_HEADER_BYTES + slot * (SLOT_HEADER_BYTES + PAGE)
    }

    #[test]
    fn pages_survive_reopen() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tier2.slab");
        {
            let slab = Tier2RingSlab::open(&path, slab_bytes(8), PAGE).unwrap();
            for pgno in 1..=5 {
                put(&slab, pgno);
            }
            assert_eq!(slab.len(), 5);
            assert!(hit(&slab, 3));
            assert!(!hit(&slab, 6));
        }
        let (slab, recovery) =
            Tier2RingSlab::open_with_recovery(&path, slab_bytes(8), PAGE).unwrap();
        assert_eq!(
            recovery,
            SlabRecovery {
                recovered: 5,
                discarded: 0
            }
        );
        for pgno in 1..=5 {
            assert!(hit(&slab, pgno));
        }
    }

    #[test]
    fn get_rejects_wrong_expected_crc() {
        let dir = tempfile::tempdir().unwrap();
        let slab = Tier2RingSlab::open(dir.path().join("tier2.slab"), slab_bytes(4), PAGE).unwrap();
        put(&slab, 1);
        assert!(slab.get(&key(1), 0x1234).is_none());
        assert!(hit(&slab, 1));
    }

    #[test]
    fn short_and_oversized_pages() {
        let dir = tempfile::tempdir().unwrap();
        let slab = Tier2RingSlab::open(dir.path().join("tier2.slab"), slab_bytes(4), PAGE).unwrap();
        let short = vec![7u8; 13];
        slab.put(&key(1), &short, crc64(&short));
        assert_eq!(slab.get(&key(1), crc64(&short)), Some(short));
        let big = vec![1u8; PAGE + 1];
        slab.put(&key(2), &big, crc64(&big));
        assert!(slab.get(&key(2), crc64(&big)).is_none());
    }

    #[test]
    fn corrupt_page_falls_back_after_reopen() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tier2.slab");
        {
            let slab = Tier2RingSlab::open(&path, slab_bytes(4), PAGE).unwrap();
            for pgno in 1..=3 {
                put(&slab, pgno);
            }
        }
        flip_byte(&path, slot_offset(1) + SLOT_HEADER_BYTES + 100);
        let (slab, recovery) =
            Tier2RingSlab::open_with_recovery(&path, slab_bytes(4), PAGE).unwrap();
        assert_eq!(recovery.recovered, 2);
        assert_eq!(recovery.discarded, 1);
        assert!(hit(&slab, 1));
        assert!(!hit(&slab, 2));
        assert!(hit(&slab, 3));
    }

    #[test]
    fn corrupt_header_and_torn_write_are_not_indexed() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tier2.slab");
        {
            let slab = Tier2RingSlab::open(&path, slab_bytes(4), PAGE).unwrap();
            for pgno in 1..=4 {
                put(&slab, pgno);
            }
        }
        // Key hash of slot 0, then an odd sequence number in slot 2, as a
        // crash in the middle of a write leaves it.
        flip_byte(&path, slot_offset(0) + 8 * W_KEY_HASH);
        flip_byte(&path, slot_offset(2) + 8 * W_SEQ);
        let (slab, recovery) =
            Tier2RingSlab::open_with_recovery(&path, slab_bytes(4), PAGE).unwrap();
        assert_eq!(
            recovery,
            SlabRecovery {
                recovered: 2,
                discarded: 2
            }
        );
        assert!(!hit(&slab, 1));
        assert!(hit(&slab, 2));
        assert!(!hit(&slab, 3));
        assert!(hit(&slab, 4));

        // The torn slot is rewritten cleanly when the ring comes back to it.
        put(&slab, 9);
        put(&slab, 10);
        put(&slab, 11);
        assert!(hit(&slab, 11));
        drop(slab);
        let slab = Tier2RingSlab::open(&path, slab_bytes(4), PAGE).unwrap();
        assert!(hit(&slab, 9) && hit(&slab, 10) && hit(&slab, 11));
    }

    #[test]
    fn ring_wraps_and_reopen_resumes_at_the_oldest_slot() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tier2.slab");
        {
            let slab = Tier2RingSlab::open(&path, slab_bytes(4), PAGE).unwrap();
            assert_eq!(slab.slot_count(), 4);
            for pgno in 1..=10 {
                put(&slab, pgno);
            }
            assert_eq!(slab.len(), 4);
            assert!((1..=6).all(|pgno| !hit(&slab, pgno)));
            assert!((7..=10).all(|pgno| hit(&slab, pgno)));
        }
        let slab = Tier2RingSlab::open(&path, slab_bytes(4), PAGE).unwrap();
        assert!((7..=10).all(|pgno| hit(&slab, pgno)));
        put(&slab, 11);
        assert!(
            !hit(&slab, 7),
            "page 7 was the oldest and should be evicted"
        );
        assert!((8..=11).all(|pgno| hit(&slab, pgno)));
    }

    #[test]
    fn changed_geometry_starts_empty() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tier2.slab");
        {
            let slab = Tier2RingSlab::open(&path, slab_bytes(4), PAGE).unwrap();
            put(&slab, 1);
        }
        let slab = Tier2RingSlab::open(&path, slab_bytes(8), PAGE).unwrap();
        assert_eq!(slab.len(), 0);
        assert!(!hit(&slab, 1));
    }

    #[test]
    fn second_open_of_the_same_file_is_refused() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tier2.slab");
        let _slab = Tier2RingSlab::open(&path, slab_bytes(4), PAGE).unwrap();
        let err = Tier2RingSlab::open(&path, slab_bytes(4), PAGE).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::WouldBlock);
    }

    #[test]
    fn corrupt_tail_entry_for_test_misses() {
        let dir = tempfile::tempdir().unwrap();
        let slab = Tier2RingSlab::open(dir.path().join("tier2.slab"), slab_bytes(4), PAGE).unwrap();
        assert!(!slab.corrupt_tail_entry_for_test());
        put(&slab, 1);
        put(&slab, 2);
        assert!(slab.corrupt_tail_entry_for_test());
        assert!(hit(&slab, 1));
        assert!(!hit(&slab, 2));
    }

    #[test]
    fn reopened_database_reads_pages_from_the_slab() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tier2.slab");
        let store: Arc<dyn SyncObjectStore> = Arc::new(MemObjectStore::default());
        let cfg = |node_id: &str, slab: Arc<Tier2RingSlab>| NodeConfig {
            node_id: node_id.to_string(),
            db_id: "slabdb".to_string(),
            tier1_frames: 64,
            tier2_cache: Some(slab),
            ..NodeConfig::default()
        };
        {
            let slab = Arc::new(Tier2RingSlab::open(&path, 1 << 20, 4096).unwrap());
            let mut db = LtxDatabase::open_sync(
                "slab-writer.db",
                cfg("w", slab.clone()),
                store.clone(),
                "main",
                1_000,
            )
            .unwrap();
            db.execute_sync("CREATE TABLE t(id INTEGER PRIMARY KEY, v TEXT)", 1_000)
                .unwrap();
            db.execute_sync(
                "WITH RECURSIVE n(i) AS (SELECT 1 UNION ALL SELECT i + 1 FROM n WHERE i < 500) \
                 INSERT INTO t SELECT i, printf('%0200d', i) FROM n",
                1_001,
            )
            .unwrap();
            assert!(slab.len() > 2);
        }
        let slab = Arc::new(Tier2RingSlab::open(&path, 1 << 20, 4096).unwrap());
        assert!(slab.len() > 2);
        let mut db =
            LtxDatabase::open_sync("slab-reader.db", cfg("r", slab), store, "main", 10_000)
                .unwrap();
        let res = db
            .execute_sync("SELECT count(*), sum(id) FROM t", 10_000)
            .unwrap();
        assert_eq!(
            res.rows,
            vec![vec![SqlValue::Integer(500), SqlValue::Integer(125_250)]]
        );
        assert!(db.metrics().vfs_reads_t2_warm > 0);
    }

    #[test]
    fn readers_never_see_a_torn_page() {
        let dir = tempfile::tempdir().unwrap();
        let slab = Arc::new(
            Tier2RingSlab::open(dir.path().join("tier2.slab"), slab_bytes(8), PAGE).unwrap(),
        );
        let done = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let readers: Vec<_> = (0..4)
            .map(|_| {
                let slab = Arc::clone(&slab);
                let done = Arc::clone(&done);
                std::thread::spawn(move || {
                    let mut hits = 0u64;
                    while !done.load(Ordering::Relaxed) {
                        for pgno in 0..64 {
                            if hit(&slab, pgno) {
                                hits += 1;
                            }
                        }
                    }
                    hits
                })
            })
            .collect();
        for round in 0..2000u32 {
            put(&slab, round % 64);
        }
        done.store(true, Ordering::Relaxed);
        let hits: u64 = readers.into_iter().map(|r| r.join().unwrap()).sum();
        assert!(hits > 0);
    }
}
