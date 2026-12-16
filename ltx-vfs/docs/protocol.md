# HTTP and gRPC query protocol

`src/protocol.rs` defines how clients, edge forwarders, and the node that holds a branch's writer lease exchange queries.

## Request and response

A client sends `POST /v1/query` with `{"sql": "...", "branch": "main", "idempotency_key": "..."}` and gets back `{"columns", "rows", "changes", "txid", "branch"}`. A failed query returns `{"code", "message"}`, where `code` is one of `bad_request`, `not_found`, `stale_read`, `not_leader`, `loop_detected`, `conflict`, `unavailable`, or `internal`.

`ErrorCode::for_engine_error` gives every engine error the same code on Workers, the server, and the browser:

- Another node holding or taking the writer lease is `not_leader`, so the client re-routes.
- A lost commit race or a busy database is `conflict`.
- An object store or I/O failure is `unavailable`.
- Corrupt data or metadata is `internal`.
- A deploy whose schemas conflict is `bad_request`, because it fails the same way until a branch changes.

Clients retry `stale_read`, `not_leader`, `conflict`, and `unavailable`, and a request whose response never arrived when it carries an idempotency key. Each request stands alone. A request can wrap its statements in `BEGIN` and `COMMIT`, but one that ends inside a transaction is rolled back and fails with `bad_request`. The request has no bound parameters, so a client that builds SQL from user input has to quote the values itself.

## Retries and idempotency keys

A write can commit even when its response never reaches the client, so a retry without more information could apply it twice. `idempotency_key` (optional; 1 to 128 characters from `[A-Za-z0-9._:-]`) makes a retry safe. The node that holds the branch's writer lease records the key and the response in the request's own commit, in the reserved `_ltx_idempotency` table on that branch. A request that commits always has its record, and a request that fails has none. A later request with the same key on the same branch returns the recorded response, `txid` included, and runs nothing. A duplicate that races the first either finds the first's record or loses the commit race and finds the record when it retries, so the request applies once. This holds the same way on the Workers edge, through the sequencer, and on the server on Cloud Run or Lambda, because the lease holder records the key wherever the write runs.

- A key lasts 24 hours from its commit. A request with an expired key runs again. Each write that records a key also prunes up to 64 expired ones.
- A request that writes nothing records nothing, so read-only requests need no key. Sending one costs a lookup.
- A keyed request can't end inside a transaction or switch branches with `PRAGMA ltx_branch`; it fails with `bad_request`.
- A fork copies `_ltx_idempotency` with the rest of the data, but a record answers only requests on the branch that recorded it. Schema extraction, schema-only branches, and deploys skip `_ltx_` tables.
- Reverting a deploy restores the branch's earlier head, records included, so a request recorded after that head runs again when it's retried.

Generate one random key for each logical request and send the same key on each retry of it. The TypeScript client and the Go driver do this, so they also retry a request whose connection failed. Over gRPC, the key is the `idempotency_key` field of `QueryRequest`.

## Headers

| Header | Direction | Meaning |
| --- | --- | --- |
| `x-ltx-txid` | Response | The branch's transaction ID after the query. |
| `x-ltx-min-txid` | Request | The highest `x-ltx-txid` the client has seen. A node whose copy of the branch is older refreshes it first, and returns `stale_read` if it can't catch up, so the client reads its own writes. |
| `x-ltx-forwarded-by` | Request | Comma-separated IDs of the nodes that forwarded the query. A node refuses a query that already names it with `loop_detected`. |
| `traceparent` | Request | W3C Trace Context. Each hop forwards a child of the span it received. |

## Wire value encoding

JSON numbers can't hold every SQLite value exactly. Integers outside ±(2^53 − 1) are `{"$int": "<decimal>"}`, infinite and NaN reals are `{"$real": "inf"}`, `{"$real": "-inf"}`, or `{"$real": "nan"}`, and blobs are `{"$hex": "<hex>"}`.

A node with `NodeConfig::advertise_url` set writes that URL into the leases it holds as `leader_url`, so other nodes know where to forward writes.

## gRPC

`ltx-vfs-server` also serves `/ltx.v1.Query/Query`, defined in [`proto/ltx/v1/query.proto`](../proto/ltx/v1/query.proto). Request metadata carries the protocol's headers, response metadata carries `x-ltx-txid`, and a failed call carries the protocol's error code in `x-ltx-error-code`. `ltx_vfs::server::grpc::QueryClient` is a Rust client.
