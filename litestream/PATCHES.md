# Playground patches to Litestream

This directory is [benbjohnson/litestream](https://github.com/benbjohnson/litestream)
imported with `git subtree`, plus the patches listed here. `cloudrun-sqlite`
builds against it with
`replace github.com/benbjohnson/litestream => ../litestream`. The patches fix
data corruption in the write-enabled VFS
([benbjohnson/litestream#1018](https://github.com/benbjohnson/litestream/issues/1018))
and make its writes cheaper. Each one is meant for upstream.

## Patches

| Commit | Change | Upstream |
|---|---|---|
| `bb5a2cdc` | Merge #1293: polls compare remote commits with the installed page index, and synced pages stay in an overlay until a poll installs them | [#1293](https://github.com/benbjohnson/litestream/pull/1293), closed ([#1629](https://github.com/benbjohnson/litestream/pull/1629) merged the unsynced-growth poll fix; [#1140](https://github.com/benbjohnson/litestream/pull/1140) and [#1549](https://github.com/benbjohnson/litestream/pull/1549) cover the synced TXID, but upstream has no synced-page overlay). `TestVFSFile_HydrationContinuityGapDisablesAndDiscards` sets `pos` directly because `Lock` and `Unlock` here don't copy `lastSyncedTXID` into it. Since [#1723](https://github.com/benbjohnson/litestream/pull/1723), only a poll deferred past the file's own `commitTXID` marks its SHARED snapshot stale and blocks RESERVED |
| `b4dff65e` | Interleaving tests for the VFS | Not proposed |
| `f9801067` | Keep written pages cached when the poller installs them | Not proposed |
| `f9b60a91` | `VFS.ConflictCheckInterval`, which skips the conflict-check LIST while a writer's position is fresh | Not proposed; pairs with conditional L0 uploads below |
| `8569bca3` | Conditional create-if-absent for level-0 writes on `file`, `gs`, and `s3` replica clients (`L0CreateOnlyReplicaClient`); enabled automatically when the write-enabled VFS opens a client that supports it | Not proposed |
| `27f1d8c1` | `OpenPrefetchReplicaClient` and `VFS.OpenPrefetch`: concurrent level listings and restore-plan header/page-index fetches during `VFSFile.Open` | Not proposed |
| `c6e6085d` | Open prefetch drops its cache when the replica has no restore plan, so a read-only open that waits for the database sees the first file | Not proposed; fixes `27f1d8c1` |
| `341d892f` | `VFS.PageReadHook`, which reports where each page read found its page and how long it took | Not proposed |
| `bdf161ca` | `VFSFile.SetDurableRead`, which serves the previous pages while a local commit is still uploading | Not proposed |
| `0a2c4c89` | Each `file` replica client LTX write uses its own temporary file, so two replicas that write the same file at once can't publish a mix of both | Not proposed |
| `c8ea7504` | Rename reserved `"source"` slog key to `"overlay_source"` in `VFSFile.ReadAt` | Not proposed; fixes `bb5a2cdc` |

To see every change against upstream, diff against the last import:

```bash
git diff "$(git log --grep='^git-subtree-dir: litestream$' --format=%H -1):" HEAD:litestream
```

## Rules

- Change this directory only for a patch that's meant for upstream. Don't
  restyle it: pasta skips it, and the Go dependency update leaves its
  `go.mod` at upstream's versions, so pulls from upstream merge cleanly.
- Make each patch one commit whose subject starts with `litestream:`, and
  add its row to the table, with the commit's hash, in a follow-up commit.
- When upstream merges a patch, the next pull brings upstream's version.
  Keep upstream's version and delete the row.
- Every upstream pull that conflicts also reviews this table. See
  "Resolving upstream conflicts" in [`AGENTS.md`](AGENTS.md).

## Updating from upstream

Every night, `.github/workflows/update-litestream.yml` runs
`.github/scripts/update-litestream.sh`, which runs:

```bash
git subtree pull --prefix=litestream https://github.com/benbjohnson/litestream main --squash
```

When the merge is clean, the workflow runs `go mod tidy` in each module
that builds against this directory, opens a pull request from
`automation/litestream-update`, and enables auto-merge, so the update lands
when CI passes. When upstream's changes conflict with a patch, it commits the
merge with the conflict markers, opens the pull request without auto-merge,
and fails the run. To finish that update, check out the branch, resolve the
markers, update the table above, run the tests, and push. The workflow doesn't overwrite a branch
that someone else has pushed to.

`git subtree` finds the previous import through the merge history, so pull
requests must keep landing as merge commits.

## Testing

CI checks this directory with `gofmt`, as it does every Go module. Upstream's
CI already enforces `goimports`, so upstream's code passes, and patches must
pass too. CI then runs the packages that upstream's CI unit-tests. Only the
root package gets the `vfs` build tag, because `cmd/litestream` doesn't link
SQLite, which the VFS needs:

```bash
go test -race -count=1 -tags vfs .
go test -race -count=1 ./internal ./abs ./file ./gs ./nats ./s3 ./sftp ./cmd/litestream
```

`vfs_interleave_test.go` drives a `VFSFile` without SQLite, against an
in-memory replica client. Polls and L1 compactions run on their own
goroutines and pause at each storage call, so a test chooses when each
listing and upload happens relative to writes, syncs, and reads. Every page
read is compared with the last version written. The race detector reports
none of these bugs, because every access happens under the VFS mutex.

- Six named tests replay write-mode poll, compaction, and shrink races.
- `TestInterleaveRandom` and `TestInterleaveRandomShrink` run 200 random
  schedules each, or 50 with `-short`; the second mixes in transactions that
  shrink the database. To run more, set `LITEVFS_INTERLEAVE_SEEDS`. To replay
  a failure, set `LITEVFS_INTERLEAVE_SEED` to the seed it printed.
- `go test -tags vfs -run '^$' -fuzz=FuzzInterleave .` searches for failing
  schedules with coverage-guided fuzzing. Its schedules don't shrink the
  database.

`cloudrun-sqlite/repro` runs sustained writes through the VFS for a set time
and then checks the database; its README shows how to point it at this
directory.

## What each change covers

Sustained writes through the write-enabled VFS corrupt the database on every
released version and on `main`. Each change covers a different race:

- #1293 makes the poller compare remote commits with the page index it has
  installed, instead of `f.commit`, which already counts unsynced pages. On
  `main` alone, a poll that races a sync sees a "commit shrink" and replaces
  the whole index with one L0 file's pages. #1293 last merged `main` at
  `b052aad`, and #1455, #1506, #1478, #1549, and #1707 touched `vfs.go` since.
  The conflicts resolve to #1293's sync semantics and `main`'s L1 and shrink
  handling: a sync doesn't publish the page index or move `pos`, because mixing
  `main`'s publish-at-sync with #1293's poller makes the poller re-read the
  writer's own files as a shrink; `pollReplicaClient` takes `pos`, the
  installed-index high-water mark, and the L1 anchor in one critical section;
  `commitTXID` keeps older polls from resurrecting pages past a newer local
  truncation or rewinding `f.commit` before a synced write is polled; and
  `Lock` uses #1549's per-replica `lastSyncedTXID` without moving `pos`.
  #1723 fixed the same `FileSize` regression by folding deferred poll state
  into the index at sync; here sync keeps the overlay and `Unlock` skips a
  `pendingCommit` older than `commitTXID`, so only #1723's error handling
  applies. Because a sync doesn't move `pos`, a poll that runs while SHARED
  is held can install the file's own TXIDs, which don't make its snapshot
  stale, so `Lock` refuses RESERVED only for a deferred TXID past
  `commitTXID`.
- Cached written pages: a poll that installs a page this file uploaded
  dropped it from the synced overlay, so the next read downloaded it again.
  An entry at the same TXID holds the same bytes, so the page moves into the
  cache instead.
- `ConflictCheckInterval`: with conditional L0 uploads, an upload fails if
  another writer already published its TXID, unless that writer's file was
  deleted. The conflict-check LIST before each upload matters only for a
  writer that fell behind by more than the age at which L0 files can be
  deleted. Within the interval, a sync relies on its last listing or upload
  instead. It still lists when a poll has installed a TXID past its base,
  and when its base moved without such evidence.

## Upstream tests the patches change

- The #1293 merge: `TestVFSFile_WriteModeCompactionPollKeepsNewerPage`
  expected a sync to update the page index itself, which only `main`'s sync
  does. It checks that a read returns the new page instead.
  `TestVFSFile_WritableDeferredShrink` also accepts the regrown page in the
  synced overlay, and `TestVFSFile_WritableSQLSameTXIDCompactionRepoint`
  checks that the poll leaves the snapshot fresh instead of checking that it
  queues no `pendingCommit`.
- Unique file-replica temp files (`0a2c4c89`):
  `TestReplicaClient_WriteLTXFile_Clone/StaleTempFileReplaced` expected
  `WriteLTXFile` to overwrite a pre-existing `dstPath + ".tmp"` file. Because
  each write uses its own temp file, the test checks that no new `.tmp` files
  remain besides that pre-seeded file.

`go test -tags vfs ./cmd/litestream-vfs` fails four
`TestHydration_E2E_SQLiteCLI` tests here with or without the patches; they
could not load the extension's init symbol from the `sqlite3` command line
where they ran. Upstream's CI doesn't run that package.

## Sending a patch upstream

Export a patch commit with paths relative to this directory, then apply it
in a Litestream checkout:

```bash
git format-patch --relative=litestream -1 <commit>
git am 0001-*.patch
```

To move the fork into its own repository, start from upstream at the last
import and apply each patch commit the same way.
