//! Branch-scoped object-storage metadata, structural-sharing MVCC `PageMap`,
//! coalesced B-tree range planner, and `BatchBuffer` write coalescer.

use crate::ltx::crc64;
use crate::ltx::encode_ltx_segment;
use crate::ltx::EncodedSegment;
use crate::ltx::LtxError;
use crate::ltx::LtxIndexEntry;
use crate::ltx::PageKind;
use crate::ltx::DEFAULT_PAGE_SIZE;
use serde::de::DeserializeOwned;
use serde::Deserialize;
use serde::Serialize;
use std::collections::BTreeMap;
use std::sync::Arc;

const CHUNK_PAGES: usize = 64;
pub const DEFAULT_PREFETCH_MAX_BYTES: u32 = 128 * 1024;

/// Validates a branch name against `[a-zA-Z0-9._-]{1,64}`, other than `.` and
/// `..`, which would be dot segments in the branch's object keys.
pub fn validate_branch_name(name: &str) -> Result<(), String> {
    if matches!(name, "." | "..") {
        return Err(format!("branch name '{name}' is reserved"));
    }
    if name.is_empty() || name.len() > 64 {
        return Err(format!(
            "branch name must be 1..=64 characters, got length {}",
            name.len()
        ));
    }
    if !name
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
    {
        return Err(format!(
            "branch name '{name}' contains characters outside [a-zA-Z0-9._-]"
        ));
    }
    Ok(())
}

const METADATA_PREFIX: &[u8] = b"{\"crc64\":\"";
const METADATA_INFIX: &[u8] = b"\",\"doc\":";
const METADATA_SUFFIX: &[u8] = b"}";
const METADATA_CRC_HEX_LEN: usize = 16;

/// Encodes a metadata document (a ref, manifest, lease, or GC lock) for storage as
/// `{"crc64":"<16 hex digits>","doc":<document>}`.
///
/// The checksum is the CRC64 of the document's bytes. The JSON documents carry
/// keys and transaction IDs that stay valid JSON when a bit changes, so a reader
/// needs the checksum to tell a damaged document from the one that was written.
pub fn encode_metadata<T: Serialize>(doc: &T) -> Vec<u8> {
    let body = serde_json::to_vec(doc).expect("metadata documents serialize to JSON");
    let mut out = Vec::with_capacity(
        METADATA_PREFIX.len()
            + METADATA_CRC_HEX_LEN
            + METADATA_INFIX.len()
            + body.len()
            + METADATA_SUFFIX.len(),
    );
    out.extend_from_slice(METADATA_PREFIX);
    out.extend_from_slice(format!("{:016x}", crc64(&body)).as_bytes());
    out.extend_from_slice(METADATA_INFIX);
    out.extend_from_slice(&body);
    out.extend_from_slice(METADATA_SUFFIX);
    out
}

/// Decodes a document that [`encode_metadata`] wrote, and fails when the bytes
/// don't have that layout or the checksum doesn't match the document.
pub fn decode_metadata<T: DeserializeOwned>(bytes: &[u8]) -> Result<T, String> {
    let body = bytes
        .strip_prefix(METADATA_PREFIX)
        .and_then(|rest| rest.strip_suffix(METADATA_SUFFIX))
        .ok_or("metadata document is not a checksum envelope")?;
    let (crc_hex, rest) = body
        .split_at_checked(METADATA_CRC_HEX_LEN)
        .ok_or("metadata document is truncated")?;
    let doc = rest
        .strip_prefix(METADATA_INFIX)
        .ok_or("metadata document is not a checksum envelope")?;
    let expected = std::str::from_utf8(crc_hex)
        .ok()
        .filter(|hex| hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')))
        .and_then(|hex| u64::from_str_radix(hex, 16).ok())
        .ok_or("metadata checksum is not 16 lowercase hex digits")?;
    let actual = crc64(doc);
    if actual != expected {
        return Err(format!(
            "metadata checksum mismatch: stored {expected:016x}, computed {actual:016x}"
        ));
    }
    serde_json::from_slice(doc).map_err(|e| format!("invalid metadata JSON: {e}"))
}

/// Branch writer lease document stored at `<db_id>/leases/<branch>.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeaseDoc {
    pub leader_id: String,
    pub epoch: u64,
    pub expires_at_ms: i64,
    /// Base URL where the leader accepts forwarded queries, when it serves the
    /// protocol in `crate::protocol`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub leader_url: Option<String>,
}

/// Reference to one immutable `.ltx` segment inside a [`Manifest`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SegmentMeta {
    pub level: u8,
    pub min_txid: u64,
    pub max_txid: u64,
    /// Bucket-relative key under `<db_id>/`, such as `main/l0/000000001-000000004-e1.ltx`.
    pub key: String,
    pub bytes: u64,
    pub index_offset: u64,
}

/// Immutable database state snapshot stored at `<db_id>/manifests/<id>-<branch>.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Manifest {
    pub branch: String,
    pub epoch: u64,
    pub tip_txid: u64,
    pub base_txid: u64,
    pub page_size: u32,
    pub db_size_pages: u32,
    #[serde(default)]
    pub pre_deploy_manifest: Option<String>,
    pub segments: Vec<SegmentMeta>,
}

impl Manifest {
    pub fn empty(branch: &str, page_size: u32) -> Self {
        Self {
            branch: branch.to_string(),
            epoch: 0,
            tip_txid: 0,
            base_txid: 0,
            page_size,
            db_size_pages: 0,
            pre_deploy_manifest: None,
            segments: Vec::new(),
        }
    }
}

/// Whether a ref is a branch, or a copy-on-write fork that isn't one yet.
///
/// A fork can't check its segments and publish its ref in one request, so it
/// publishes the ref as `Forking`, checks, and then changes it to `Live` with
/// `If-Match`. Nothing deletes a ref in the other two states. Each change is a
/// conditional write, so a fork never makes a branch of a ref that a GC sweep
/// stopped pinning.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RefState {
    /// The ref is a branch.
    #[default]
    Live,
    /// A fork is checking that no GC sweep is deleting the segments it copied.
    /// The ref pins those segments, and no node reads it as a branch. After
    /// `until_ms`, a GC sweep or another fork with the same name takes the fork
    /// for crashed and replaces the ref.
    Forking { until_ms: i64 },
    /// The fork failed its check or ran out of time. The ref pins nothing, and
    /// the next fork with the same name replaces it.
    Abandoned,
}

/// Mutable CAS pointer per branch stored at `<db_id>/refs/<branch>.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BranchRef {
    pub branch: String,
    #[serde(default)]
    pub parent_branch: Option<String>,
    pub fork_txid: u64,
    #[serde(default)]
    pub fork_manifest: Option<String>,
    /// Key under `<db_id>/`, such as `manifests/000000001-e1-main.json`.
    pub head_manifest: String,
    /// Key under `<db_id>/`, such as `leases/main.json`.
    pub lease_key: String,
    pub protected: bool,
    pub created_at_ms: i64,
    #[serde(default)]
    pub expires_at_ms: Option<i64>,
    #[serde(default)]
    pub state: RefState,
}

impl BranchRef {
    pub fn is_expired(&self, now_ms: i64) -> bool {
        !self.protected && self.expires_at_ms.is_some_and(|exp| now_ms >= exp)
    }

    /// Reports whether the ref is a branch, as opposed to a fork that hasn't
    /// finished or that failed.
    pub fn is_live(&self) -> bool {
        self.state == RefState::Live
    }

    /// Reports whether a fork with the same name can replace the ref.
    pub fn is_replaceable(&self, now_ms: i64) -> bool {
        match self.state {
            RefState::Live => false,
            RefState::Forking { until_ms } => now_ms >= until_ms,
            RefState::Abandoned => true,
        }
    }

    /// Reports whether a GC sweep at `now_ms` must keep the segments that the
    /// ref's manifests name.
    ///
    /// A `Forking` ref pins its segments even after its deadline or its expiry
    /// time. A sweep first has to change the ref to `Abandoned`, which makes the
    /// fork's own change to `Live` fail.
    pub fn pins_segments(&self, now_ms: i64) -> bool {
        match self.state {
            RefState::Live => !self.is_expired(now_ms),
            RefState::Forking { .. } => true,
            RefState::Abandoned => false,
        }
    }
}

/// Lightweight GC coordination lease at `<db_id>/gc_lock.json` preventing new
/// branches from forking a segment while a sweep is deleting it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GcLockDoc {
    pub holder_id: String,
    pub expires_at_ms: i64,
    pub deleting_segments: Vec<String>,
}

/// Location and checksum of one SQLite page inside an immutable `.ltx` segment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SegmentSlice {
    pub segment_key: Arc<str>,
    pub offset: u64,
    pub len: u32,
    pub frame_crc64: u64,
    pub page_kind: PageKind,
    pub max_txid: u64,
}

type LeafChunk = [Option<SegmentSlice>; CHUNK_PAGES];

fn empty_chunk() -> Arc<LeafChunk> {
    Arc::new(std::array::from_fn(|_| None))
}

/// Immutable, structural-sharing MVCC mapping from 1-based `pgno` to [`SegmentSlice`].
///
/// Cloning an `Arc<PageMap>` on `xLock(SHARED)` is a single atomic reference-count
/// increment (`< 50 ns`), and applying a new L0 segment copies only the 64-page
/// leaf chunks touched by that segment.
#[derive(Debug, Clone)]
pub struct PageMap {
    page_size: u32,
    db_size_pages: u32,
    tip_txid: u64,
    epoch: u64,
    chunks: Arc<Vec<Arc<LeafChunk>>>,
}

impl Default for PageMap {
    fn default() -> Self {
        Self::new(DEFAULT_PAGE_SIZE)
    }
}

impl PageMap {
    pub fn new(page_size: u32) -> Self {
        Self {
            page_size,
            db_size_pages: 0,
            tip_txid: 0,
            epoch: 0,
            chunks: Arc::new(Vec::new()),
        }
    }

    pub fn page_size(&self) -> u32 {
        self.page_size
    }

    pub fn db_size_pages(&self) -> u32 {
        self.db_size_pages
    }

    pub fn tip_txid(&self) -> u64 {
        self.tip_txid
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Looks up `pgno` (1-based). Pages beyond `db_size_pages` return `None`.
    pub fn lookup(&self, pgno: u32) -> Option<&SegmentSlice> {
        if pgno == 0 || pgno > self.db_size_pages {
            return None;
        }
        let idx = (pgno - 1) as usize;
        let chunk_idx = idx / CHUNK_PAGES;
        let slot_idx = idx % CHUNK_PAGES;
        self.chunks.get(chunk_idx)?.get(slot_idx)?.as_ref()
    }

    /// Produces a new [`PageMap`] with `entries` from `segment_key` layered on top.
    pub fn apply_segment(
        &self,
        segment_key: impl Into<Arc<str>>,
        max_txid: u64,
        epoch: u64,
        db_size_pages: u32,
        entries: &[LtxIndexEntry],
    ) -> Self {
        let seg_key: Arc<str> = segment_key.into();
        let needed_chunks = if db_size_pages == 0 {
            0
        } else {
            ((db_size_pages as usize - 1) / CHUNK_PAGES) + 1
        };
        let mut chunks: Vec<Arc<LeafChunk>> = Vec::with_capacity(needed_chunks);
        for i in 0..needed_chunks {
            if let Some(existing) = self.chunks.get(i) {
                chunks.push(Arc::clone(existing));
            } else {
                chunks.push(empty_chunk());
            }
        }

        // Clear trailing slots in the last chunk if the database shrank via xTruncate.
        if db_size_pages < self.db_size_pages && needed_chunks > 0 {
            let last_chunk_idx = needed_chunks - 1;
            let valid_in_last = ((db_size_pages as usize - 1) % CHUNK_PAGES) + 1;
            let chunk_mut = Arc::make_mut(&mut chunks[last_chunk_idx]);
            for slot in chunk_mut.iter_mut().skip(valid_in_last) {
                *slot = None;
            }
        }

        for entry in entries {
            if entry.pgno == 0 || entry.pgno > db_size_pages {
                continue;
            }
            let idx = (entry.pgno - 1) as usize;
            let chunk_idx = idx / CHUNK_PAGES;
            let slot_idx = idx % CHUNK_PAGES;
            let replace = chunks[chunk_idx][slot_idx]
                .as_ref()
                .is_none_or(|prev| max_txid >= prev.max_txid);
            if replace {
                let chunk_mut = Arc::make_mut(&mut chunks[chunk_idx]);
                chunk_mut[slot_idx] = Some(SegmentSlice {
                    segment_key: Arc::clone(&seg_key),
                    offset: entry.frame_offset,
                    len: entry.frame_len,
                    frame_crc64: entry.frame_crc64,
                    page_kind: entry.page_kind,
                    max_txid,
                });
            }
        }

        Self {
            page_size: self.page_size,
            db_size_pages,
            tip_txid: self.tip_txid.max(max_txid),
            epoch: self.epoch.max(epoch),
            chunks: Arc::new(chunks),
        }
    }

    /// Builds a [`PageMap`] from ordered manifest segments and their decoded indexes,
    /// optionally filtering segments to `max_snapshot_txid` for point-in-time `ATTACH`.
    pub fn from_manifest(
        manifest: &Manifest,
        indexes: &BTreeMap<String, Vec<LtxIndexEntry>>,
        max_snapshot_txid: Option<u64>,
    ) -> Result<Self, String> {
        let mut ordered: Vec<&SegmentMeta> = manifest
            .segments
            .iter()
            .filter(|s| max_snapshot_txid.is_none_or(|cap| s.max_txid <= cap))
            .collect();
        ordered.sort_by_key(|s| (s.min_txid, s.max_txid, std::cmp::Reverse(s.level)));

        let mut map = Self::new(manifest.page_size);
        let mut effective_pages = if max_snapshot_txid.is_none() {
            manifest.db_size_pages
        } else {
            0
        };
        if max_snapshot_txid.is_some() {
            for seg in &ordered {
                if let Some(entries) = indexes.get(&seg.key) {
                    if let Some(last) = entries.last() {
                        effective_pages = effective_pages.max(last.pgno);
                    }
                }
            }
        }

        for seg in ordered {
            let entries = indexes
                .get(&seg.key)
                .ok_or_else(|| format!("missing decoded index for segment {}", seg.key))?;
            let size_cap = if max_snapshot_txid.is_none() {
                manifest.db_size_pages
            } else {
                effective_pages
            };
            map = map.apply_segment(
                seg.key.as_str(),
                seg.max_txid,
                manifest.epoch,
                size_cap,
                entries,
            );
        }
        if max_snapshot_txid.is_none() {
            map.db_size_pages = manifest.db_size_pages;
            map.tip_txid = manifest.tip_txid;
            map.epoch = manifest.epoch;
        }
        Ok(map)
    }

    /// Plans a coalesced single-segment `Range` fetch around `target_pgno`
    /// covering adjacent pages in `target_pgno - 4 ..= target_pgno + 28` up to `max_bytes`.
    pub fn plan_coalesced_prefetch(
        &self,
        target_pgno: u32,
        max_bytes: u32,
    ) -> Option<PrefetchPlan> {
        let target = self.lookup(target_pgno)?.clone();
        let cap = max_bytes.max(target.len) as u64;

        let win_lo = target_pgno.saturating_sub(4).max(1);
        let win_hi = target_pgno.saturating_add(28).min(self.db_size_pages);

        // Collect all pages in the window that currently map to the exact same segment,
        // sorted by byte offset within that segment.
        let mut candidates: Vec<(u32, SegmentSlice)> = Vec::new();
        for pgno in win_lo..=win_hi {
            if let Some(slice) = self.lookup(pgno) {
                if slice.segment_key == target.segment_key {
                    candidates.push((pgno, slice.clone()));
                }
            }
        }
        candidates.sort_by_key(|(_, s)| s.offset);

        let center_pos = candidates
            .iter()
            .position(|(pgno, _)| *pgno == target_pgno)?;

        // Greedily expand left and right while frames remain contiguous in the LTX file
        // and total byte span stays `<= cap`.
        let mut lo = center_pos;
        let mut hi = center_pos;
        let mut span_start = candidates[center_pos].1.offset;
        let mut span_end = span_start + candidates[center_pos].1.len as u64;

        // Expand forward first (B-tree scans overwhelmingly advance to higher page numbers).
        while hi + 1 < candidates.len() {
            let next = &candidates[hi + 1].1;
            let new_end = next.offset + next.len as u64;
            if next.offset == span_end && (new_end - span_start) <= cap {
                hi += 1;
                span_end = new_end;
            } else {
                break;
            }
        }
        while lo > 0 {
            let prev = &candidates[lo - 1].1;
            if prev.offset + (prev.len as u64) == span_start && (span_end - prev.offset) <= cap {
                lo -= 1;
                span_start = prev.offset;
            } else {
                break;
            }
        }

        let pages = candidates[lo..=hi]
            .iter()
            .map(|(pgno, s)| PrefetchPage {
                pgno: *pgno,
                rel_offset: (s.offset - span_start) as usize,
                len: s.len as usize,
                frame_crc64: s.frame_crc64,
                page_kind: s.page_kind,
            })
            .collect();

        Some(PrefetchPlan {
            segment_key: target.segment_key,
            start_offset: span_start,
            total_len: (span_end - span_start) as u32,
            pages,
        })
    }
}

/// One page slice within a [`PrefetchPlan`] range response.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrefetchPage {
    pub pgno: u32,
    pub rel_offset: usize,
    pub len: usize,
    pub frame_crc64: u64,
    pub page_kind: PageKind,
}

/// Coalesced byte-range request covering one or more contiguous LTX page frames.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrefetchPlan {
    pub segment_key: Arc<str>,
    pub start_offset: u64,
    pub total_len: u32,
    pub pages: Vec<PrefetchPage>,
}

/// Intra-batch dirty page coalescer (`BTreeMap<PageNo, PageBuf>`) for group commits.
#[derive(Debug, Clone)]
pub struct BatchBuffer {
    page_size: u32,
    db_size_pages: u32,
    base_head: Option<String>,
    dirty_pages: BTreeMap<u32, Vec<u8>>,
    total_dirty_writes: u64,
    tx_count: u64,
}

impl BatchBuffer {
    /// Starts a batch of pages written against the snapshot whose manifest is
    /// `base_head`, or against a branch with no commits when it is `None`.
    pub fn new(page_size: u32, db_size_pages: u32, base_head: Option<String>) -> Self {
        Self {
            page_size,
            db_size_pages,
            base_head,
            dirty_pages: BTreeMap::new(),
            total_dirty_writes: 0,
            tx_count: 0,
        }
    }

    /// The manifest of the snapshot that the batch's transactions read. The pages
    /// are whole page images, so they're only valid on top of that manifest.
    pub fn base_head(&self) -> Option<&str> {
        self.base_head.as_deref()
    }

    pub fn page_size(&self) -> u32 {
        self.page_size
    }

    pub fn db_size_pages(&self) -> u32 {
        self.db_size_pages
    }

    pub fn is_empty(&self) -> bool {
        self.dirty_pages.is_empty() && self.tx_count == 0
    }

    pub fn unique_dirty_pages(&self) -> usize {
        self.dirty_pages.len()
    }

    pub fn total_dirty_writes(&self) -> u64 {
        self.total_dirty_writes
    }

    pub fn dirty_bytes(&self) -> usize {
        self.dirty_pages.len() * (self.page_size as usize)
    }

    pub fn tx_count(&self) -> u64 {
        self.tx_count
    }

    pub fn record_tx_committed(&mut self) {
        self.tx_count += 1;
    }

    /// Reads a dirty page if modified in the current batch.
    pub fn read_page(&self, pgno: u32) -> Option<&[u8]> {
        if pgno > self.db_size_pages {
            return None;
        }
        self.dirty_pages.get(&pgno).map(Vec::as_slice)
    }

    /// Records or overwrites a dirty page image, deduplicating repeated writes to `pgno`.
    pub fn write_page(&mut self, pgno: u32, data: &[u8]) {
        assert_eq!(data.len(), self.page_size as usize);
        if pgno > self.db_size_pages {
            self.db_size_pages = pgno;
        }
        self.total_dirty_writes += 1;
        self.dirty_pages.insert(pgno, data.to_vec());
    }

    /// Truncates the database size in pages, dropping any dirty pages above `new_pages`.
    pub fn truncate_pages(&mut self, new_pages: u32) {
        self.db_size_pages = new_pages;
        self.dirty_pages.split_off(&(new_pages.saturating_add(1)));
    }

    /// Fraction of dirty page writes saved by intra-batch coalescing (`0.0..1.0`).
    pub fn coalesce_savings_ratio(&self) -> f64 {
        if self.total_dirty_writes == 0 {
            return 0.0;
        }
        let unique = self.dirty_pages.len() as f64;
        let total = self.total_dirty_writes as f64;
        (1.0 - (unique / total)).max(0.0)
    }

    /// Serializes the deduplicated dirty pages into an L0 `.ltx` segment.
    pub fn encode_l0(
        &self,
        min_txid: u64,
        max_txid: u64,
        epoch: u64,
    ) -> Result<EncodedSegment, LtxError> {
        encode_ltx_segment(
            self.page_size,
            min_txid,
            max_txid,
            epoch,
            self.db_size_pages,
            &self.dirty_pages,
        )
    }

    pub fn dirty_pages(&self) -> &BTreeMap<u32, Vec<u8>> {
        &self.dirty_pages
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn branch_names_reject_dot_segments() {
        for ok in ["main", "a.b", "...", ".hidden", "v1.2-rc_3"] {
            assert_eq!(validate_branch_name(ok), Ok(()), "{ok}");
        }
        for bad in [".", "..", "", "a/b", "a b"] {
            assert!(validate_branch_name(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn metadata_envelope_round_trips_and_rejects_every_bit_flip() {
        let doc = LeaseDoc {
            leader_id: "node-a".to_string(),
            epoch: 7,
            expires_at_ms: 1_700_000_030_000,
            leader_url: None,
        };
        let encoded = encode_metadata(&doc);
        assert_eq!(decode_metadata::<LeaseDoc>(&encoded), Ok(doc.clone()));
        let as_json: serde_json::Value =
            serde_json::from_slice(&encoded).expect("the envelope is a JSON document");
        assert_eq!(as_json["doc"]["leader_id"], "node-a");
        assert!(
            as_json["doc"].get("leader_url").is_none(),
            "a lease without a URL keeps the old format"
        );

        for bit in 0..encoded.len() * 8 {
            let mut damaged = encoded.clone();
            damaged[bit / 8] ^= 1 << (bit % 8);
            assert!(
                decode_metadata::<LeaseDoc>(&damaged).is_err(),
                "bit {bit} flipped without detection"
            );
        }
        assert!(decode_metadata::<LeaseDoc>(&encoded[..encoded.len() - 1]).is_err());
        let bare = serde_json::to_vec(&doc).expect("LeaseDoc JSON");
        assert!(decode_metadata::<LeaseDoc>(&bare).is_err());
    }

    #[test]
    fn pagemap_structural_sharing_truncate_and_coalesced_prefetch() {
        let mut p = BTreeMap::new();
        for pgno in 1..=10u32 {
            p.insert(pgno, vec![pgno as u8; 4096]);
        }
        let seg1 = encode_ltx_segment(4096, 1, 5, 1, 10, &p).unwrap();

        let base = PageMap::new(4096);
        let m1 = base.apply_segment("main/l0/1-5.ltx", 5, 1, 10, &seg1.index);
        assert_eq!(m1.db_size_pages(), 10);
        assert_eq!(m1.tip_txid(), 5);

        // Overwrite page 5 in a newer L0 segment and verify structural sharing.
        let mut p2 = BTreeMap::new();
        p2.insert(5, vec![0xfe; 4096]);
        let seg2 = encode_ltx_segment(4096, 6, 6, 1, 10, &p2).unwrap();
        let m2 = m1.apply_segment("main/l0/6-6.ltx", 6, 1, 10, &seg2.index);

        assert_eq!(
            m1.lookup(5).unwrap().segment_key.as_ref(),
            "main/l0/1-5.ltx"
        );
        assert_eq!(
            m2.lookup(5).unwrap().segment_key.as_ref(),
            "main/l0/6-6.ltx"
        );
        assert_eq!(
            m2.lookup(4).unwrap().segment_key.as_ref(),
            "main/l0/1-5.ltx"
        );

        // Coalesced prefetch on page 2 in m2 stops before page 5 (which moved to seg2),
        // coalescing contiguous pages 1..=4 in seg1!
        let plan = m2
            .plan_coalesced_prefetch(2, DEFAULT_PREFETCH_MAX_BYTES)
            .unwrap();
        assert_eq!(plan.segment_key.as_ref(), "main/l0/1-5.ltx");
        let pgnos: Vec<u32> = plan.pages.iter().map(|x| x.pgno).collect();
        assert_eq!(pgnos, vec![1, 2, 3, 4]);
        assert_eq!(plan.total_len, 4 * 4096);

        // Truncating to 3 pages hides pages 4..=10 without mutating m2.
        let m3 = m2.apply_segment("main/l0/7-7.ltx", 7, 1, 3, &[]);
        assert!(m3.lookup(3).is_some());
        assert!(m3.lookup(4).is_none());
        assert!(m2.lookup(10).is_some());
    }

    #[test]
    fn batch_buffer_coalesces_repeated_page_updates() {
        let mut batch = BatchBuffer::new(4096, 0, None);
        for i in 0..100u8 {
            batch.write_page(2, &vec![i; 4096]);
            batch.record_tx_committed();
        }
        assert_eq!(batch.unique_dirty_pages(), 1);
        assert_eq!(batch.total_dirty_writes(), 100);
        assert!((batch.coalesce_savings_ratio() - 0.99).abs() < 1e-9);
        assert_eq!(batch.read_page(2).unwrap()[0], 99);
    }
}
