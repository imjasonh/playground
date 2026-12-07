# uatu-pg

Deterministic, in-memory SQLite-backed PostgreSQL wire-protocol v3 simulator
(`PgSim`) for [Uatu](../uatu/README.md) multi-process clusters. The core `uatu`
crate runs any Wasm guest and knows nothing about SQL or PostgreSQL; this crate
holds the PostgreSQL server model so unmodified Postgres-backed binaries (such
as Go services using `pgx`/`database/sql`) can run inside
`uatu::cluster::Cluster`.

## Features

- **Wire protocol v3 over `VirtualNet`**: startup/SSL-decline handshake, simple
  query (`Q`), extended query (`P`/`B`/`D`/`E`/`S`), `Terminate` (`X`), and
  transaction state indicators (`I`/`T`).
- **Virtual clock & deterministic IDs**: `clock_timestamp()`, `now()`,
  `make_interval(secs => $N)`, and `pg_postmaster_start_time()` read the
  cluster's shared virtual clock; `pg_current_xact_id()`,
  `pg_current_snapshot()`, and `pg_snapshot_xmin()` simulate monotonic `xid8`
  transaction IDs.
- **Fault injection**:
  - `set_fault_pct(pct)`: deterministically injects PostgreSQL `40001`
    serialization failures drawing from the cluster's `Choices` stream.
  - `set_xmin_stall_pct(pct)` / `pin_xmin(xid)` / `unpin_xmin()`: simulates
    concurrent long-running transactions pinning `pg_snapshot_xmin` to test
    MVCC outbox/CDC pollers.
- **Advisory locks & catalog views**: `pg_advisory_xact_lock`,
  `pg_try_advisory_xact_lock`, `pg_advisory_lock`, `pg_try_advisory_lock`,
  `pg_advisory_unlock`, `pg_advisory_unlock_all`, `pg_namespace`, `pg_tables`,
  and `information_schema.tables`.
- **Configurable schema**: `PgSim::new(shared, addr)` defaults to the `public`
  schema; `PgSim::with_schema(shared, addr, "myschema")` exposes a custom
  default schema and strips `"myschema".` / `myschema.` qualifiers.

## Test

```bash
cd uatu-pg
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
```
