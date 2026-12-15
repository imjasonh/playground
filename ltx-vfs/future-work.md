# Future work

PR #944 implements the core `ltx-vfs` engine, bundled `sqlite3.c` VFS, LTX v2 codec, two-tier cache with `xFetch`/`xUnfetch`, group-committed write sequencer, CoW and schema-only branching, online shadow-table schema promotion, reference-pinned mark-and-sweep GC, CLI, loadable extension, `uatu` deterministic simulation harness, and trait-based GCS/S3 HTTP auth and storage adapters.

The following items from issue #938 are scoped to future pull requests.

## Cloudflare Workers + R2 runtime

- Workers Wasm host adapter implementing `AsyncObjectStore` over native `R2Bucket` bindings (`If-Match`, `If-None-Match`, and `Range` reads).
- Tier 2 warm slab cache backed by the Cloudflare Cache API (`caches.default`).
- Edge Worker write forwarding to the active lease holder and optional Durable Object sticky sequencer routing while keeping R2 as the sole durable source of truth.
- TypeScript client SDK (`@ltx-vfs/worker`) with automatic `X-LTX-Min-Txid` read-your-writes token propagation and a `wrangler` starter template.

## Cloud Run and container packaging

- Standalone HTTP/gRPC sidecar and async `tokio` service wrapper.
- Memory-mapped local NVMe Tier 2 ring-file slab cache (`tier2.slab`) with lock-free lookup index.
- Dynamic per-connection `bucket=` URI initialization directly inside `sqlite3_vfs::xOpen` for `libltx_vfs.so` / `libltx_vfs.dylib` when loaded into third-party `sqlite3` binaries without pre-configured `LTX_BUCKET`.

## Browser Wasm runtime

- `--features browser` build combining `fetch()` for Tier 3 object storage, Origin Private File System (OPFS) for Tier 2 warm caching, and the Web Locks API for multi-tab single-writer coordination.

## Additional object-store auth and transport providers

- On-demand presigner-callback `AuthProvider` for browser or edge clients that mint short-lived per-key signed URLs from a control plane, plus Azure SAS prefix-scoped URLs and an optional read-only single-URL `Range` snapshot backend.
- Extended cloud credential chains: GCS Workload Identity Federation (`external_account` ADC JSON), AWS `~/.aws/credentials` profiles, AWS STS `AssumeRoleWithWebIdentity` (`AWS_WEB_IDENTITY_TOKEN_FILE`), and EC2/ECS IMDSv2 role credentials.
- Native async HTTP transport implementing `AsyncObjectStore` directly on `hyper` or `reqwest` without blocking a thread.

## Observability, tracing, and live cloud benchmarks

- Zero-allocation `MetricsSink` trait exporting cache, sequencer, compaction, and checksum telemetry to OpenTelemetry, Prometheus, and Cloudflare Workers Analytics Engine.
- W3C `traceparent` and `min_txid` propagation across edge forwarders, leaders, and object-store requests.
- End-to-end cloud benchmark harness and SLO verification on Cloudflare Workers + R2 and Cloud Run + GCS/S3 (single-DB group-commit TPS, cold point lookup on a 100 MB database, warm read fan-out, and leader failover RTO).

## Extended fuzzing and large-scale DST

- Fuzz target (`cargo-fuzz` / `proptest`) for the LTX v2 decoder across millions of malformed inputs and a differential DDL suite covering 200+ `sqlite_schema` combinations.
- Long-running DST soak tests (50,000-row shadow-table deploys under 20 concurrent writers and 100,000+ fault seeds).
