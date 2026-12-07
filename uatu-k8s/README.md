# uatu-k8s

Deterministic, fault-injectable in-memory Kubernetes API server for
[Uatu](../uatu/README.md) multi-process clusters and Go tests.

`uatu-k8s` runs a real `k8s.io/apiserver` `GenericAPIServer` over a
deterministic in-memory `storage.Interface` (`StorageHub`), with no etcd or
external processes required. It runs natively in Go tests, or inside
`uatu::cluster::Cluster` (compiled to `GOOS=wasip1 GOARCH=wasm` with
`uatu/go/netoverlay/net_fake.go`).

## Features

- **Real `k8s.io/apiserver` semantics**: Server-Side Apply (with OpenAPI v3
  schema generation), `WatchList` (`SendInitialEvents=true` +
  `initial-events-end` bookmarks), finalizers (`DeletionTimestamp`), `/status`
  subresources, and label/field selectors.
- **Built-in API groups**: core `v1` (`pods`, `secrets`, `configmaps`,
  `services`, `serviceaccounts`, `events`, `namespaces`, `nodes`), `apps/v1`,
  `networking.k8s.io/v1`, `certificates.k8s.io/v1`, `coordination.k8s.io/v1`,
  `discovery.k8s.io/v1`, `events.k8s.io/v1`, and `storage.k8s.io/v1`.
- **Extensible CRDs & subresources**: pass `WithExtraGroup(APIGroup{...})` to
  register custom API groups and subresources (such as `/scale`) without
  modifying `uatu-k8s`.
- **Deterministic fault injection** (`StorageHub`):
  - `SetFaultPct(pct)`: inject transient storage `InternalError` faults drawing
    from `crypto/rand` (deterministic under `uatu::Cluster`).
  - `CompactAll()`: advance the compaction revision and close active watches so
    stale `resourceVersion` watches receive `410 Gone`.
  - `DropRandomWatch()`: deterministically terminate an active watch stream.

## Test

```bash
cd uatu-k8s
go test -v ./...
```
