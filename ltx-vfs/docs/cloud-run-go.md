# Use ltx-vfs from a Go app on Cloud Run

This guide runs a Go service on Cloud Run with its database in Cloud Storage,
using a pure Go `database/sql` driver and no credentials in the image.

## How it fits together

The image holds two programs:

- `ltx-vfs-server`, a Rust program that links SQLite and the ltx-vfs VFS. It
  reads and writes the bucket, and listens on a loopback port.
- Your Go program, built with `CGO_ENABLED=0`. It starts the server as a
  child process and sends queries to it over HTTP with the `ltxsql` driver.

You don't install a `sqlite3` binary or load the VFS into a Go SQLite driver.
The VFS lives in the Rust process, and the Go side speaks the
[HTTP query protocol](../README.md#http-query-protocol).

Authentication is ambient. On Cloud Run, the server finds the service account
through the metadata server, so the image and the environment hold no keys.

[`examples/go`](../examples/go) is a complete, tested example:

| Path | Purpose |
| --- | --- |
| `ltxsql/` | The `database/sql` driver (`"ltx"`), and `StartServer`, which runs `ltx-vfs-server` as a child process. |
| `internal/todos/` | A small to-do API on `database/sql`. |
| `cmd/cloudrun/` | Starts the server, migrates, and serves the API on `$PORT`. |
| `cmd/lambda/` | The same API behind a Lambda function URL. See [the Lambda guide](lambda-go.md). |
| `Containerfile` | Builds the server and one command into a distroless image. |

## Use the driver

```go
import (
	"database/sql"

	"github.com/imjasonh/playground/ltx-vfs/examples/go/ltxsql"
)

srv, err := ltxsql.StartServer(ctx, ltxsql.ServerConfig{
	Binary: "/usr/local/bin/ltx-vfs-server",
	Bucket: "gs://my-bucket/prefix",
	DB:     "app",
})
if err != nil {
	return err
}
defer srv.Close()

db, err := sql.Open("ltx", srv.URL())
```

`StartServer` picks a free loopback port, waits for `/healthz`, and sends
SIGTERM to the server when you call `Close` or cancel the context.

The data source name is the server's URL. It takes two optional parameters:
`branch` (default `main`) and `retries` (default 6 attempts).

What to know about the driver:

- **Placeholders.** The protocol has no bound parameters, so the driver
  writes each `?` argument into the SQL as a quoted literal before it sends
  the request. Text, integers, floats, booleans, `[]byte`, `time.Time`, and
  `nil` work. `?1`, `:name`, `@name`, and `$name` don't.
- **Transactions.** `Begin` returns `ltxsql.ErrNoTransactions`. Each request
  stands alone. To make several statements atomic, send them in one call:
  `db.ExecContext(ctx, "BEGIN; ...; COMMIT")`. A request that ends inside a
  transaction is rolled back and fails with `bad_request`.
- **Results.** `RowsAffected` works. `LastInsertId` doesn't, so use
  `INSERT ... RETURNING id`.
- **Retries.** The driver retries `stale_read`, `not_leader`, `conflict`, and
  `unavailable` with backoff, about 3 seconds in all by default. It doesn't
  retry network errors, because a write might have committed. A failure is an
  `*ltxsql.Error` with `Code` and `Retryable()`.
- **Read your writes.** The driver sends the highest transaction ID it has
  seen as `x-ltx-min-txid`, so a read after a write sees it.

## Run it locally

From the `ltx-vfs` directory, build the server once, then run the example
against a directory that stands in for the bucket:

```bash
cargo build --release --no-default-features --features server --bin ltx-vfs-server
cd examples/go
LTX_BUCKET=/tmp/todos-bucket LTX_SERVER_BIN=$PWD/../../target/release/ltx-vfs-server \
  go run ./cmd/cloudrun &
curl -s localhost:8080/todos -d '{"title": "write docs"}'
curl -s localhost:8080/todos
```

Run the tests against the same binary:

```bash
LTX_VFS_SERVER=$PWD/../../target/release/ltx-vfs-server go test ./...
```

Without `LTX_VFS_SERVER`, the tests that need a server skip.

## Deploy

1. Build and push the image from the repository root:

    ```bash
    docker build -f ltx-vfs/examples/go/Containerfile --build-arg CMD=cloudrun \
      -t REGION-docker.pkg.dev/PROJECT/REPO/todos .
    docker push REGION-docker.pkg.dev/PROJECT/REPO/todos
    ```

1. Create a bucket, and a service account that can use it:

    ```bash
    gcloud storage buckets create gs://my-bucket --location REGION
    gcloud iam service-accounts create todos
    gcloud storage buckets add-iam-policy-binding gs://my-bucket \
      --member serviceAccount:todos@PROJECT.iam.gserviceaccount.com \
      --role roles/storage.objectUser
    ```

1. Deploy:

    ```bash
    gcloud run deploy todos --image REGION-docker.pkg.dev/PROJECT/REPO/todos \
      --service-account todos@PROJECT.iam.gserviceaccount.com \
      --max-instances 1 \
      --set-env-vars LTX_BUCKET=gs://my-bucket/prefix,LTX_DB=app
    ```

The example API has no authentication of its own. Keep the service private
with `--no-allow-unauthenticated` unless it's meant to be public.

`ltx-vfs-server` has no authentication either. The driver starts it on a free
port that isn't `$PORT`, and Cloud Run routes requests only to `$PORT`, so
only your app reaches it. The server refuses an
`ATTACH` of any database other than its own and temporary ones, so SQL that
your app passes through can't open another bucket or a local file. To let
queries attach more databases, set `LTX_ATTACH_ALLOW`, as described in
[Restrict ATTACH](../README.md#restrict-attach).

## Instances and writers

A database has one writer at a time, chosen by a lease in the bucket. Each
Cloud Run instance runs its own server, so with more than one instance they
compete. A write on an instance that doesn't hold the lease fails with
`not_leader` until the lease expires (3 seconds), and the driver retries it.
That's fine for occasional writes, and a poor fit for steady ones.

Your options:

- **One instance** (`--max-instances 1`), as above. It's the simplest, and it
  caps both reads and writes at one instance's capacity.
- **A writer service and reader services** that forward writes. Run the stock
  `ltx-vfs-server` image as described in
  [Deploy to Cloud Run](../README.md#deploy-to-cloud-run), and point your Go
  app at the reader's URL with `sql.Open("ltx", url)` instead of starting a
  child process. The writer is deployed with
  `--allow-unauthenticated --ingress internal`, so anything in the VPC can run
  SQL on it.

## Limits

- The first request after a cold start waits for the server to start.
- The example's `Containerfile` and the Cloud Run deployment haven't been run
  against a real project. The Go packages are tested against a real
  `ltx-vfs-server` and a directory bucket.
