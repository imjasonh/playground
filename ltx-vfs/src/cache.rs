//! Tier 1 S3-FIFO zero-copy `FrameSlot` arena (`xFetch` / `xUnfetch`), Tier 2
//! warm local slab cache, and zero-allocation engine telemetry counters.

use crate::ltx::PageKind;
use crate::metrics::LatencyHistogram;
use crate::metrics::StoreRequestCounts;
use serde::Deserialize;
use serde::Serialize;
use std::alloc::alloc_zeroed;
use std::alloc::dealloc;
use std::alloc::Layout;
use std::collections::BTreeMap;
use std::collections::HashMap;
use std::collections::VecDeque;
use std::fmt;
use std::ptr::NonNull;
use std::sync::atomic::AtomicU32;
use std::sync::atomic::Ordering;
use std::sync::Arc;
use std::sync::Mutex;

/// Content-addressed page cache key shared across CoW branches (`(segment_key, pgno)`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FrameKey {
    pub segment_key: Arc<str>,
    pub pgno: u32,
}

impl FrameKey {
    pub fn new(segment_key: Arc<str>, pgno: u32) -> Self {
        Self { segment_key, pgno }
    }
}

/// Page-aligned heap allocation whose pointer remains stable across `Vec` moves.
struct AlignedFrameBuf {
    ptr: NonNull<u8>,
    layout: Layout,
}

// SAFETY: `AlignedFrameBuf` owns an independent heap buffer and is only mutated
// when its slot's `borrow_count == 0` under `&mut Tier1Arena`.
unsafe impl Send for AlignedFrameBuf {}
// SAFETY: Shared references only read immutable frame bytes.
unsafe impl Sync for AlignedFrameBuf {}

impl AlignedFrameBuf {
    fn new(page_size: usize) -> Self {
        let align = 4096usize;
        let size = page_size.max(512);
        let layout = Layout::from_size_align(size, align).expect("valid page layout");
        // SAFETY: `layout.size() >= 512` and `align` is a power of two.
        let raw = unsafe { alloc_zeroed(layout) };
        let ptr = NonNull::new(raw).unwrap_or_else(|| std::alloc::handle_alloc_error(layout));
        Self { ptr, layout }
    }

    fn as_ptr(&self) -> *const u8 {
        self.ptr.as_ptr()
    }

    fn as_slice(&self) -> &[u8] {
        // SAFETY: `self.ptr` points to `self.layout.size()` initialized bytes.
        unsafe { std::slice::from_raw_parts(self.ptr.as_ptr(), self.layout.size()) }
    }

    fn copy_from(&mut self, src: &[u8]) {
        assert_eq!(src.len(), self.layout.size());
        // SAFETY: Exclusive `&mut self` is only called when `borrow_count == 0`.
        unsafe {
            std::ptr::copy_nonoverlapping(src.as_ptr(), self.ptr.as_ptr(), src.len());
        }
    }
}

impl Drop for AlignedFrameBuf {
    fn drop(&mut self) {
        // SAFETY: `self.ptr` was allocated with `self.layout` in `AlignedFrameBuf::new`.
        unsafe {
            dealloc(self.ptr.as_ptr(), self.layout);
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum QueueTag {
    Free,
    Small,
    Main,
}

struct FrameSlot {
    buf: AlignedFrameBuf,
    key: Option<FrameKey>,
    page_kind: PageKind,
    freq: AtomicU32,
    borrow_count: AtomicU32,
    queue: QueueTag,
}

/// Fixed-capacity Tier 1 RAM arena managed by S3-FIFO with two-tier B-tree priority
/// and atomic `xFetch` / `xUnfetch` borrow tracking.
pub struct Tier1Arena {
    page_size: usize,
    slots: Vec<FrameSlot>,
    index: HashMap<FrameKey, usize>,
    ptr_to_slot: HashMap<usize, usize>,
    free_list: Vec<usize>,
    small_q: VecDeque<usize>,
    main_q: VecDeque<usize>,
    ghost_q: VecDeque<FrameKey>,
    small_target: usize,
    ghost_cap: usize,
    total_borrows: usize,
    evictions: u64,
}

impl Tier1Arena {
    pub fn new(page_size: u32, max_frames: usize) -> Self {
        let cap = max_frames.max(2);
        let psize = page_size as usize;
        let mut slots = Vec::with_capacity(cap);
        let mut ptr_to_slot = HashMap::with_capacity(cap);
        let mut free_list = Vec::with_capacity(cap);
        for idx in (0..cap).rev() {
            free_list.push(idx);
        }
        for idx in 0..cap {
            let buf = AlignedFrameBuf::new(psize);
            ptr_to_slot.insert(buf.as_ptr() as usize, idx);
            slots.push(FrameSlot {
                buf,
                key: None,
                page_kind: PageKind::Leaf,
                freq: AtomicU32::new(0),
                borrow_count: AtomicU32::new(0),
                queue: QueueTag::Free,
            });
        }
        let small_target = (cap / 10).max(1);
        Self {
            page_size: psize,
            slots,
            index: HashMap::with_capacity(cap),
            ptr_to_slot,
            free_list,
            small_q: VecDeque::with_capacity(small_target + 2),
            main_q: VecDeque::with_capacity(cap),
            ghost_q: VecDeque::with_capacity(cap),
            small_target,
            ghost_cap: cap,
            total_borrows: 0,
            evictions: 0,
        }
    }

    pub fn capacity(&self) -> usize {
        self.slots.len()
    }

    pub fn len(&self) -> usize {
        self.index.len()
    }

    pub fn is_empty(&self) -> bool {
        self.index.is_empty()
    }

    pub fn active_borrows(&self) -> usize {
        self.total_borrows
    }

    pub fn evictions(&self) -> u64 {
        self.evictions
    }

    /// Reads a cached page by copy (`xRead` path) and bumps its S3-FIFO frequency.
    pub fn get_copy(&self, key: &FrameKey) -> Option<&[u8]> {
        let &slot_idx = self.index.get(key)?;
        let slot = &self.slots[slot_idx];
        let cur = slot.freq.load(Ordering::Relaxed);
        if cur < 3 {
            slot.freq.store(cur + 1, Ordering::Relaxed);
        }
        Some(slot.buf.as_slice())
    }

    /// Borrows a direct 4 KB-aligned pointer into the cached frame (`xFetch` path),
    /// incrementing the slot's pin reference count so eviction cannot reuse it.
    pub fn fetch_zero_copy(&mut self, key: &FrameKey) -> Option<*const u8> {
        let &slot_idx = self.index.get(key)?;
        let slot = &self.slots[slot_idx];
        let cur = slot.freq.load(Ordering::Relaxed);
        if cur < 3 {
            slot.freq.store(cur + 1, Ordering::Relaxed);
        }
        slot.borrow_count.fetch_add(1, Ordering::AcqRel);
        self.total_borrows += 1;
        Some(slot.buf.as_ptr())
    }

    /// Releases a previously `fetch_zero_copy`'d pointer (`xUnfetch` path).
    pub fn unfetch(&mut self, ptr: *const u8) -> Result<(), String> {
        let addr = ptr as usize;
        let Some(&slot_idx) = self.ptr_to_slot.get(&addr) else {
            return Err(format!("xUnfetch called with unknown pointer {addr:#x}"));
        };
        let slot = &self.slots[slot_idx];
        let prev = slot.borrow_count.load(Ordering::Acquire);
        if prev == 0 {
            return Err(format!(
                "xUnfetch underflow on slot {slot_idx} (key={:?})",
                slot.key
            ));
        }
        slot.borrow_count.fetch_sub(1, Ordering::AcqRel);
        self.total_borrows = self
            .total_borrows
            .checked_sub(1)
            .expect("total_borrows matches sum of slot borrow_counts");
        Ok(())
    }

    /// Inserts an immutable page frame into Tier 1 RAM using S3-FIFO admission/eviction.
    /// Returns `false` only if every single slot in the arena is currently pinned via `xFetch`.
    pub fn insert(&mut self, key: FrameKey, page_kind: PageKind, data: &[u8]) -> bool {
        assert_eq!(data.len(), self.page_size);
        if let Some(&existing_idx) = self.index.get(&key) {
            let slot = &self.slots[existing_idx];
            let cur = slot.freq.load(Ordering::Relaxed);
            if cur < 3 {
                slot.freq.store(cur + 1, Ordering::Relaxed);
            }
            return true;
        }

        let in_ghost = self.ghost_q.contains(&key);
        let Some(slot_idx) = self.acquire_victim_slot() else {
            return false;
        };

        let initial_freq = if page_kind.is_high_priority() { 2 } else { 0 };
        let target_queue = if in_ghost || page_kind.is_high_priority() {
            QueueTag::Main
        } else {
            QueueTag::Small
        };

        let slot = &mut self.slots[slot_idx];
        assert_eq!(
            slot.borrow_count.load(Ordering::Acquire),
            0,
            "invariant violation: attempted to overwrite FrameSlot with active xFetch borrow"
        );
        slot.buf.copy_from(data);
        slot.key = Some(key.clone());
        slot.page_kind = page_kind;
        slot.freq.store(initial_freq, Ordering::Relaxed);
        slot.queue = target_queue;

        self.index.insert(key, slot_idx);
        match target_queue {
            QueueTag::Small => self.small_q.push_back(slot_idx),
            QueueTag::Main => self.main_q.push_back(slot_idx),
            QueueTag::Free => unreachable!(),
        }
        true
    }

    fn record_ghost(&mut self, key: FrameKey) {
        if self.ghost_q.len() >= self.ghost_cap {
            self.ghost_q.pop_front();
        }
        self.ghost_q.push_back(key);
    }

    fn acquire_victim_slot(&mut self) -> Option<usize> {
        if let Some(free_idx) = self.free_list.pop() {
            return Some(free_idx);
        }

        let max_scans = (self.slots.len() * 6).max(16);
        for _ in 0..max_scans {
            if self.small_q.len() >= self.small_target || self.main_q.is_empty() {
                if let Some(idx) = self.small_q.pop_front() {
                    let borrowed = self.slots[idx].borrow_count.load(Ordering::Acquire) > 0;
                    let freq = self.slots[idx].freq.load(Ordering::Relaxed);
                    if borrowed {
                        // Never evict an xFetch-pinned slot; rotate into Main safely.
                        self.slots[idx].queue = QueueTag::Main;
                        self.main_q.push_back(idx);
                        continue;
                    }
                    if freq > 0 {
                        self.slots[idx].freq.store(freq - 1, Ordering::Relaxed);
                        self.slots[idx].queue = QueueTag::Main;
                        self.main_q.push_back(idx);
                        continue;
                    }
                    if let Some(old_key) = self.slots[idx].key.take() {
                        self.index.remove(&old_key);
                        self.record_ghost(old_key);
                    }
                    self.slots[idx].queue = QueueTag::Free;
                    self.evictions += 1;
                    return Some(idx);
                }
            }

            if let Some(idx) = self.main_q.pop_front() {
                let borrowed = self.slots[idx].borrow_count.load(Ordering::Acquire) > 0;
                let freq = self.slots[idx].freq.load(Ordering::Relaxed);
                if borrowed {
                    self.main_q.push_back(idx);
                    continue;
                }
                if freq > 0 {
                    self.slots[idx].freq.store(freq - 1, Ordering::Relaxed);
                    self.main_q.push_back(idx);
                    continue;
                }
                if let Some(old_key) = self.slots[idx].key.take() {
                    self.index.remove(&old_key);
                }
                self.slots[idx].queue = QueueTag::Free;
                self.evictions += 1;
                return Some(idx);
            }
        }
        None
    }
}

/// Tier 2 page cache between the Tier 1 arena and object storage (Tier 3).
///
/// A key names a page of an immutable segment, so an entry never goes stale.
/// An entry can still be torn or corrupt, so `get` checks the page against
/// the frame CRC64 from the segment index, and the caller reads a page that
/// fails the check from object storage.
///
/// Several nodes can share one cache, so every method takes `&self`.
pub trait Tier2Cache: Send + Sync + fmt::Debug {
    /// Returns a copy of the page at `key` when it is cached and its CRC64 is
    /// `expected_crc64`.
    fn get(&self, key: &FrameKey, expected_crc64: u64) -> Option<Vec<u8>>;

    /// Caches `data`, whose CRC64 is `frame_crc64`, at `key`. The cache may
    /// evict other pages, or drop this one.
    fn put(&self, key: &FrameKey, data: &[u8], frame_crc64: u64);

    /// Returns how many pages the cache holds.
    fn len(&self) -> usize;

    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Flips a byte of the page written last, as a crash that tears a write
    /// would, so tests can check the fallback to object storage. Returns
    /// `false` when the cache is empty.
    fn corrupt_tail_entry_for_test(&self) -> bool;
}

#[derive(Debug, Default)]
struct MemTier2 {
    used_bytes: usize,
    order: VecDeque<FrameKey>,
    pages: BTreeMap<FrameKey, (Vec<u8>, u64)>,
}

/// In-memory [`Tier2Cache`] that evicts the oldest page first.
#[derive(Debug)]
pub struct Tier2SlabCache {
    max_bytes: usize,
    inner: Mutex<MemTier2>,
}

impl Tier2SlabCache {
    pub fn new(max_bytes: usize) -> Self {
        Self {
            max_bytes,
            inner: Mutex::default(),
        }
    }

    pub fn max_bytes(&self) -> usize {
        self.max_bytes
    }

    pub fn used_bytes(&self) -> usize {
        self.lock().used_bytes
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, MemTier2> {
        self.inner.lock().expect("Tier2SlabCache mutex")
    }
}

impl Tier2Cache for Tier2SlabCache {
    fn get(&self, key: &FrameKey, expected_crc64: u64) -> Option<Vec<u8>> {
        let inner = self.lock();
        let (bytes, stored_crc) = inner.pages.get(key)?;
        if *stored_crc != expected_crc64 || crate::ltx::crc64(bytes) != expected_crc64 {
            return None;
        }
        Some(bytes.clone())
    }

    fn put(&self, key: &FrameKey, data: &[u8], frame_crc64: u64) {
        if self.max_bytes == 0 || data.len() > self.max_bytes {
            return;
        }
        let mut inner = self.lock();
        if inner.pages.contains_key(key) {
            return;
        }
        while inner.used_bytes + data.len() > self.max_bytes {
            let Some(oldest) = inner.order.pop_front() else {
                break;
            };
            if let Some((evicted, _)) = inner.pages.remove(&oldest) {
                inner.used_bytes = inner.used_bytes.saturating_sub(evicted.len());
            }
        }
        inner.used_bytes += data.len();
        inner.order.push_back(key.clone());
        inner
            .pages
            .insert(key.clone(), (data.to_vec(), frame_crc64));
    }

    fn len(&self) -> usize {
        self.lock().pages.len()
    }

    fn corrupt_tail_entry_for_test(&self) -> bool {
        let mut inner = self.lock();
        let Some(last_key) = inner.order.back().cloned() else {
            return false;
        };
        if let Some((bytes, _)) = inner.pages.get_mut(&last_key) {
            if let Some(first) = bytes.first_mut() {
                *first ^= 0xff;
                return true;
            }
        }
        false
    }
}

/// Structured engine metrics covering cache hits, zero-copy `xFetch`, prefetching,
/// group-commit coalescing, epoch fencing, compaction, and GC.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct EngineMetrics {
    pub vfs_reads_t1_header: u64,
    pub vfs_reads_t1_interior: u64,
    pub vfs_reads_t1_leaf: u64,
    pub vfs_reads_t2_warm: u64,
    pub vfs_reads_t3_origin: u64,
    pub vfs_xfetch_hits: u64,
    pub vfs_xread_copies: u64,
    pub vfs_prefetch_bytes_fetched: u64,
    pub vfs_prefetch_bytes_consumed: u64,
    pub sequencer_batches_flushed: u64,
    pub sequencer_batch_tx_total: u64,
    pub sequencer_dirty_pages_in: u64,
    pub sequencer_unique_pages_written: u64,
    pub sequencer_manifest_cas_conflicts_total: u64,
    pub leader_lease_acquisitions_total: u64,
    pub leader_fenced_demotions_total: u64,
    pub compaction_runs_total: u64,
    pub compaction_l0_segment_count: u64,
    pub gc_sweeps_total: u64,
    pub gc_deleted_segments_total: u64,
    pub ltx_checksum_failures_total: u64,
    #[serde(default)]
    pub store_requests: StoreRequestCounts,
    #[serde(default)]
    pub commit_latency: LatencyHistogram,
    #[serde(default)]
    pub tier3_fetch_latency: LatencyHistogram,
    #[serde(default)]
    pub store_request_latency: LatencyHistogram,
}

impl EngineMetrics {
    pub fn xfetch_zero_copy_ratio(&self) -> f64 {
        let total = self.vfs_xfetch_hits + self.vfs_xread_copies;
        if total == 0 {
            0.0
        } else {
            (self.vfs_xfetch_hits as f64) / (total as f64)
        }
    }

    pub fn batch_coalesce_savings_ratio(&self) -> f64 {
        if self.sequencer_dirty_pages_in == 0 {
            return 0.0;
        }
        let saved = self
            .sequencer_dirty_pages_in
            .saturating_sub(self.sequencer_unique_pages_written);
        (saved as f64) / (self.sequencer_dirty_pages_in as f64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tier1_s3_fifo_pins_borrowed_slots_and_prioritizes_interior_pages() {
        let mut arena = Tier1Arena::new(4096, 4);
        let seg: Arc<str> = Arc::from("main/l0/1.ltx");

        let k_hdr = FrameKey::new(Arc::clone(&seg), 1);
        let k_int = FrameKey::new(Arc::clone(&seg), 2);
        let k_l1 = FrameKey::new(Arc::clone(&seg), 3);
        let k_l2 = FrameKey::new(Arc::clone(&seg), 4);

        assert!(arena.insert(k_hdr.clone(), PageKind::Header, &[1u8; 4096]));
        assert!(arena.insert(k_int.clone(), PageKind::Interior, &[2u8; 4096]));
        assert!(arena.insert(k_l1.clone(), PageKind::Leaf, &[3u8; 4096]));
        assert!(arena.insert(k_l2.clone(), PageKind::Leaf, &[4u8; 4096]));

        // Pin k_l1 via xFetch zero-copy borrow.
        let ptr_l1 = arena.fetch_zero_copy(&k_l1).unwrap();
        assert_eq!(ptr_l1 as usize % 4096, 0, "FrameSlot must be 4 KB aligned");
        assert_eq!(arena.active_borrows(), 1);

        // Thrash with leaf pages 5..=10; k_l1 MUST remain intact and un-evicted while borrowed,
        // and Header/Interior pages stay protected ahead of cold leaves.
        for pg in 5..=8u32 {
            let k = FrameKey::new(Arc::clone(&seg), pg);
            assert!(arena.insert(k, PageKind::Leaf, &[pg as u8; 4096]));
        }
        // SAFETY: `ptr_l1` remains pinned by `borrow_count == 1`.
        let first_byte = unsafe { *ptr_l1 };
        assert_eq!(first_byte, 3u8);
        assert!(arena.get_copy(&k_hdr).is_some());
        assert!(arena.get_copy(&k_int).is_some());

        arena.unfetch(ptr_l1).unwrap();
        assert_eq!(arena.active_borrows(), 0);
        assert!(arena.unfetch(ptr_l1).is_err());
    }

    #[test]
    fn tier2_detects_corrupted_slab_entry() {
        let t2 = Tier2SlabCache::new(3 * 4096);
        let seg: Arc<str> = Arc::from("main/l0/1.ltx");
        let k1 = FrameKey::new(seg, 1);
        let data = vec![0x5au8; 4096];
        let crc = crate::ltx::crc64(&data);
        t2.put(&k1, &data, crc);
        assert_eq!(t2.get(&k1, crc), Some(data));

        assert!(t2.corrupt_tail_entry_for_test());
        assert_eq!(t2.get(&k1, crc), None);
    }
}
