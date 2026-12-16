# Metrics and tracing

`EngineMetrics` keeps the engine's counters, the L0 segment gauge, and latency histograms, and `LtxDatabase::metrics()` returns a copy. To send the same values somewhere else as well, give the node a `MetricsSink` in `NodeConfig::telemetry` (or call `LtxDatabase::set_telemetry`). The engine calls the sink where it updates `EngineMetrics`, with static names, enum labels, and numeric values, so a sink call doesn't allocate. Latency observations for commits, Tier 3 range fetches, and store requests need a `Clock` in the same `Telemetry`. Without a clock, the engine records no latency. `InstrumentedStore` wraps any store and counts its requests by operation.

## Exporter features

These exporters are off by default:

| Feature | What it adds |
| --- | --- |
| `prometheus` | `PrometheusExporter::render` writes `EngineMetrics` in the Prometheus text exposition format, with optional constant labels such as `node` or `db`. |
| `otel` | `OtelSink`, a `MetricsSink` that records each value on OpenTelemetry metrics API instruments from a `Meter`. |
| `analytics-engine` | `data_points` turns two `EngineMetrics` snapshots into Workers Analytics Engine data points (reads, writes, and latency), within its limits of 20 blobs, 20 doubles, and a 96-byte index. Each point serializes as the argument to `writeDataPoint`. Counters are the difference between the snapshots. |
| `otlp` | `OtlpConfig::from_env` reads the standard `OTEL_*` variables, and `OtlpTelemetry` exports metrics through an `OtelSink` and query spans as a `SpanSink`, over OTLP/HTTP with protobuf bodies. The `server` feature turns it on. |

## W3C trace propagation

`src/trace.rs` carries W3C Trace Context through a query without thread-local state, so it works on `wasm32`. `TraceScope` holds the current trace context for a database handle. `QueryTracer::execute` runs a query under a parent context from the `traceparent` request header (or a new root), and `QueryTracer::trace` does the same for a query future that the caller runs. Both return a `QuerySpan` with start and end times from the injected clock, the parent span ID, attributes such as `min_txid`, `tip_txid`, and the number of store requests, and the store's HTTP requests as `RequestSpan`s.

`UreqTransport::with_trace` (which `open_traced_store_from_uri` uses) sends each GCS or S3 request with a child `traceparent`, before auth signs it, and records the request under the query. `TracingAuth` adds the header without recording, for other transports. `QuerySpan` serializes to JSON, and a `SpanSink` receives each one. The OpenTelemetry API's span builder can't set span IDs, so `otlp` builds the SDK's span data itself and keeps the IDs that the headers carried: a client's span, the query's span, and the store's request spans join one trace.

## Export by runtime

Each runtime exports through its platform's own collection, once you configure it:

| Runtime | Metrics | Traces | Setup |
| --- | --- | --- | --- |
| Cloudflare Workers | Workers Analytics Engine, through the template's `LTX_METRICS` binding | Workers Traces records each invocation and its `fetch`, R2, and Durable Object calls | [Worker template](../templates/worker/README.md#metrics-and-traces) |
| Cloud Run | OTLP to an OpenTelemetry Collector sidecar, then Cloud Monitoring | The same sidecar, then Cloud Trace | [Cloud Run guide](cloud-run-go.md#metrics-and-traces) |
| AWS Lambda | OTLP to the ADOT Collector extension, then CloudWatch | The same extension, then X-Ray | [Lambda guide](lambda-go.md#metrics-and-traces) |
| Browser | `Database.metrics()` | None | Not exported |

## Export metrics and traces

`ltx-vfs-server` exports over OTLP/HTTP with protobuf bodies when the standard OpenTelemetry variables ask it to. With none of them set, it exports nothing. At startup it logs a `telemetry` line with the endpoints it uses.

| Variable | Effect |
| --- | --- |
| `OTEL_EXPORTER_OTLP_ENDPOINT` | The collector's base URL. The server appends `/v1/traces` and `/v1/metrics`. Setting it turns on both signals. |
| `OTEL_EXPORTER_OTLP_TRACES_ENDPOINT`, `OTEL_EXPORTER_OTLP_METRICS_ENDPOINT` | The full URL for one signal. Setting one turns on that signal. |
| `OTEL_TRACES_EXPORTER`, `OTEL_METRICS_EXPORTER` | `otlp` or `none`. `otlp` with no endpoint sends to `http://localhost:4318`. |
| `OTEL_EXPORTER_OTLP_PROTOCOL` and the per-signal variants | Only `http/protobuf`, the default. Any other value stops the server at startup. |
| `OTEL_EXPORTER_OTLP_HEADERS` | Headers for every export request, such as `authorization=Bearer%20TOKEN`. |
| `OTEL_EXPORTER_OTLP_TIMEOUT` | Milliseconds an export can take. The default is 10000. |
| `OTEL_SERVICE_NAME`, `OTEL_RESOURCE_ATTRIBUTES` | Resource attributes. `service.name` defaults to `ltx-vfs-server`, and `service.instance.id` to the node ID. |
| `OTEL_METRIC_EXPORT_INTERVAL` | Milliseconds between metric exports. The default is 60000. |
| `OTEL_BSP_SCHEDULE_DELAY` | Milliseconds a finished span waits to go out in a batch. The default is 5000. |
| `OTEL_SDK_DISABLED` | `true` turns off both signals. |

Each query is an `ltx.query` server span, a child of the request's `traceparent` or a new root, with `ltx.node_id`, `ltx.db_id`, `ltx.branch`, `ltx.rows`, `ltx.changes`, `ltx.store_requests`, and the transaction IDs as attributes. Under it, each GCS or S3 request is a client span named for its method, with `url.full` (without the query string) and `http.response.status_code`. Memory and directory buckets make no requests, so their queries have no child spans. The metrics are the engine's counters, gauge, and latency histograms, plus the store's requests by operation, named as in `OtelSink`.

On SIGTERM or Ctrl-C, the server finishes the requests in progress, then flushes both signals before it exits. When `AWS_LAMBDA_FUNCTION_NAME` is set, it also exports each query's span and the current metrics before it sends the reply, because Lambda freezes the environment as soon as the function returns.
