# Architecture and storage layout

`ltx-vfs` stores database state in object storage as immutable LTX v2 segments, coordinated through conditional `If-Match` and `If-None-Match` ETag writes.

## Object storage layout

Each database tenant `<db_id>` stores its state under `<db_id>/`:

- `<db_id>/refs/<branch>.json`: Mutable branch pointer updated with `If-Match` or `If-None-Match: *`. Tracks `parent_branch`, `fork_txid`, `fork_manifest`, `head_manifest`, `lease_key`, `protected`, optional `expires_at_ms`, and `state`. A ref is a branch when `state` is `live`, which is also what a ref without `state` means. See [Copy-on-write forks and garbage collection](#copy-on-write-forks-and-garbage-collection) for the other states.
- `<db_id>/leases/<branch>.json`: Writer lease document containing `leader_id`, monotonic `epoch`, `expires_at_ms`, and optional `leader_url`. Every manifest commit checks `manifest.epoch <= local_epoch` so a stalled leader from an older epoch fails with `412 Precondition Failed` and demotes itself.
- `<db_id>/manifests/<txid>-e<epoch>-<tag>-<branch>.json`: Immutable snapshot listing `tip_txid`, `page_size`, `db_size_pages`, optional `pre_deploy_manifest`, and the active L0, L1, and L2 segment metadata (`bytes` and `index_offset`).
- `<db_id>/<branch>/l{0,1,2}/<min>-<max>-e<epoch>-<tag>.ltx`: Immutable LTX v2 segment files containing a 64-byte CRC64-checked header, sorted 4 KB page frames, a sorted page index with per-frame CRC64 checksums at `index_offset`, and a 16-byte file CRC64 trailer. A node uploads a segment with `If-None-Match: *`, so it never writes over one.
- `<db_id>/gc_lock.json`: Short-lived mark-and-sweep coordination document that names the sweep's holder and the segments it is deleting, so `ltx_create_branch` doesn't make a branch of a manifest that names one of them.

`<tag>` holds the writing node's ID, the time, and a counter, such as `snode-a-1700000000000-12`. No two objects share a key, even after GC deletes the first, so every cache, in memory or on disk, can key a segment or manifest by its object key alone.

Each `.json` object is an envelope, `{"crc64":"<16 hex digits>","doc":<document>}`, where `crc64` is the CRC64 of the document's bytes. A reader rejects an envelope whose checksum doesn't match and fetches it up to 3 times before it reports corrupt metadata.

## Copy-on-write forks and garbage collection

A `'cow'` fork copies its parent's manifest, so the new branch names the parent's segments. The parent can compact at the same time, and a GC sweep deletes the segments that compaction replaced once they're older than the grace period. A fork can't check its segments and write its ref in one request, so `ltx_create_branch` takes these steps:

1. Write the copied manifest.
1. Write `refs/<name>.json` with `state` set to `{"forking":{"until_ms":<deadline>}}`. From this write on, every sweep keeps the segments that the ref's manifests name. No node reads the ref as a branch, so nothing reads through it or commits to it.
1. Check that no sweep is deleting the copied segments. A sweep publishes its deletion batch in `gc_lock.json` before it reads the refs for the last time. So a sweep that didn't see the ref has either published a batch that the check reads, or already deleted the segments, which the check finds missing.
1. Change `state` to `live` with `If-Match`. If the check failed, change it to `abandoned` instead, and return an error.

A fork has 60 seconds to finish. After `until_ms`, a sweep changes the ref to `abandoned` with `If-Match` and stops keeping its segments. If the fork was only slow, its own `If-Match` write then fails, so a ref never becomes a branch after a sweep stopped keeping its segments.

Nothing deletes a `forking` or `abandoned` ref, because a delete can't be conditional and could remove a branch that another node had just created with the same name. An `abandoned` ref, or a `forking` ref past its deadline, stays until `ltx_create_branch` is called with the same name, which replaces it with `If-Match`.

## Cache, prefetching, and group commit

- **MVCC `PageMap`.** Each manifest compiles into a structural-sharing `Arc<PageMap>` chunked in 64-page leaves. On `xLock(SHARED)`, the VFS clones the `Arc<PageMap>` pointer without blocking concurrent compaction.
- **Tier 1 S3-FIFO RAM arena and zero-copy `xFetch`.** 4 KB-aligned `FrameSlot` buffers are keyed by `(segment_key, pgno)` so branches that share inherited segments reuse the same memory slots. Page 1 and B-tree interior pages (`0x02` and `0x05`) receive elevated S3-FIFO admission priority. SQLite `xFetch` and `xUnfetch` pin slots with an atomic borrow counter so eviction skips borrowed frames.
- **Tier 2 warm slab and coalesced prefetching.** Cold misses inspect `PageMap` across `pgno - 4 ..= pgno + 28` within the same LTX segment, fetch up to 128 KB in one `Range` request, verify per-frame CRC64 checksums, and populate Tier 2 and Tier 1.
- **Transparent WAL masking.** Reads of Page 1 offsets `18..20` mask `0x02` to `0x01` in memory so snapshots captured from WAL-mode databases open without `-shm` files.
- **Group-committed page coalescing.** `BatchBuffer` deduplicates repeated dirty page writes across queued transactions before writing one L0 segment, one immutable manifest, and one `If-Match` update on `refs/<branch>.json`.

## Keep Tier 2 across restarts

With the `memmap2` feature, `ltx_vfs::tier2_slab::Tier2RingSlab` keeps Tier 2 pages in a memory-mapped file: fixed-size slots that a writer fills in a ring, and an in-memory index that readers probe without a lock. Each slot holds a checksummed header and the page's CRC64. Opening the file again rebuilds the index from the slots that check out and drops torn or corrupt ones. Pass a slab to nodes through `NodeConfig::tier2_cache`. Only one process can open a slab file at a time. The slab holds only segment pages, which are immutable, never refs, leases, or `gc_lock.json`.
