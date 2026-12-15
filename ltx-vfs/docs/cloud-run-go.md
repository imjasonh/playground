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
  `unavailable` with backoff, about 3 seconds in all by default, and a request
  whose connection failed before the response arrived. Each call sends a new
  random idempotency key and the same key on each of its retries. The writer
  records the key with the write's result in the write's commit, so a retry of
  a write that committed returns the first result instead of running again,
  whichever instance it reaches. Keys last 24 hours (see
  [Retries and idempotency keys](../README.md#retries-and-idempotency-keys)).
  A failure is an `*ltxsql.Error` with `Code` and `Retryable()`.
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
only your app reaches it. The server disables `ATTACH` (other than temporary
`''` and `':memory:'` databases), so SQL that your app passes through can't
open another bucket or a local file.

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

## Metrics and traces

`ltx-vfs-server` exports a span for each query, with a child span for each
Cloud Storage request, and the engine's metrics, over OTLP/HTTP. It exports
nothing until the `OTEL_*` variables ask it to; the
[server's README section](../README.md#export-metrics-and-traces) lists them.
The server inherits your Go program's environment, so set them on the service.

On Cloud Run, run an OpenTelemetry Collector as a sidecar. The server sends to
it on `localhost:4318`, and it writes traces to Cloud Trace and metrics to
Cloud Monitoring with the service account's credentials. The server doesn't
attach Google credentials to its own export requests, so it can't send to
`telemetry.googleapis.com` directly.

1. Let the service account write telemetry:

    ```bash
    for role in roles/cloudtrace.agent roles/monitoring.metricWriter; do
      gcloud projects add-iam-policy-binding PROJECT \
        --member serviceAccount:todos@PROJECT.iam.gserviceaccount.com --role "$role"
    done
    ```

1. Save the Collector's configuration as `collector.yaml`:

    ```yaml
    receivers:
      otlp:
        protocols:
          http:
            endpoint: localhost:4318
    processors:
      batch: {}
      resourcedetection:
        detectors: [env, gcp]
    exporters:
      googlecloud: {}
    extensions:
      health_check:
        endpoint: 0.0.0.0:13133
    service:
      extensions: [health_check]
      pipelines:
        traces:
          receivers: [otlp]
          processors: [resourcedetection, batch]
          exporters: [googlecloud]
        metrics:
          receivers: [otlp]
          processors: [resourcedetection, batch]
          exporters: [googlecloud]
    ```

    Store it in Secret Manager, readable by the service account:

    ```bash
    gcloud secrets create todos-otelcol --data-file collector.yaml
    gcloud secrets add-iam-policy-binding todos-otelcol \
      --member serviceAccount:todos@PROJECT.iam.gserviceaccount.com \
      --role roles/secretmanager.secretAccessor
    ```

1. Deploy the app with the Collector beside it. The app container depends on
   the Collector, so Cloud Run starts the Collector first and waits for its
   health check:

    ```bash
    gcloud run deploy todos \
      --service-account todos@PROJECT.iam.gserviceaccount.com \
      --max-instances 1 --no-cpu-throttling \
      --container app --image REGION-docker.pkg.dev/PROJECT/REPO/todos --port 8080 \
      --depends-on collector \
      --set-env-vars LTX_BUCKET=gs://my-bucket/prefix,LTX_DB=app,OTEL_EXPORTER_OTLP_ENDPOINT=http://localhost:4318,OTEL_SERVICE_NAME=todos,OTEL_EXPORTER_OTLP_TIMEOUT=3000 \
      --container collector --image otel/opentelemetry-collector-contrib:0.120.0 \
      --args=--config=/etc/otelcol/config.yaml \
      --set-secrets=/etc/otelcol/config.yaml=todos-otelcol:latest \
      --startup-probe=httpGet.path=/,httpGet.port=13133
    ```

Traces appear in Cloud Trace under the service name, and metrics in Cloud
Monitoring as `workload.googleapis.com/ltx_...`, such as
`workload.googleapis.com/ltx_store_requests`.

Timing on Cloud Run:

- The server sends metrics every `OTEL_METRIC_EXPORT_INTERVAL` (60 seconds by
  default) and spans in batches every 5 seconds, from background threads.
  With request-based billing, Cloud Run throttles the CPU between requests,
  so those exports can wait for the next request. `--no-cpu-throttling`
  (instance-based billing) keeps them on schedule.
- On SIGTERM, Cloud Run allows 10 seconds before it kills the instance. Your
  program cancels its context, `ltxsql.Server.Close` sends SIGTERM to the
  server, and the server finishes its requests and flushes both signals.
  `Close` kills the server after 5 seconds, so keep
  `OTEL_EXPORTER_OTLP_TIMEOUT` below 5000 milliseconds.
- The `ltxsql` driver sends no `traceparent`, so each query starts its own
  trace. A client that sends one gets the query span inside its trace.

The stock `ltx-vfs-server` services in
[Deploy to Cloud Run](../README.md#deploy-to-cloud-run) take the same sidecar
and variables. A reader that forwards a write sends the writer a child of its
own query span, so the writer's span joins the reader's trace.

## Limits

- The first request after a cold start waits for the server to start.
- The example's `Containerfile` and the Cloud Run deployment haven't been run
  against a real project. The Go packages are tested against a real
  `ltx-vfs-server` and a directory bucket.
- The Collector sidecar hasn't run on Cloud Run either. The server's export
  is tested against a local OTLP receiver and an `otelcol` binary.
