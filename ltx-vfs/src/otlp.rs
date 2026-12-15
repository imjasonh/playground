//! OpenTelemetry export over OTLP/HTTP with protobuf payloads, for servers
//! that run next to a collector, such as an OpenTelemetry Collector sidecar
//! on Cloud Run or the ADOT collector layer on Lambda.
//!
//! [`OtlpConfig::from_env`] reads the standard `OTEL_*` environment
//! variables. A signal is exported when its `OTEL_TRACES_EXPORTER` or
//! `OTEL_METRICS_EXPORTER` names `otlp`, or when that variable is unset and an
//! OTLP endpoint is set. With neither, or with `OTEL_SDK_DISABLED=true`,
//! nothing is exported and no export thread starts. The exporter also reads
//! `OTEL_EXPORTER_OTLP_HEADERS` and `OTEL_EXPORTER_OTLP_COMPRESSION`, and the
//! SDK reads `OTEL_SERVICE_NAME`, `OTEL_RESOURCE_ATTRIBUTES`,
//! `OTEL_METRIC_EXPORT_INTERVAL`, and the `OTEL_BSP_*` batch settings.
//!
//! Requests go out over `ureq` from the SDK's export threads, so export
//! needs no async runtime. Spans come from [`QuerySpan`] records with the IDs
//! that the `traceparent` headers carried, so a client's span, the query
//! span, and the store requests under it form one trace.

use crate::metrics::otel::OtelSink;
use crate::metrics::Clock;
use crate::metrics::MetricsSink;
use crate::metrics::Telemetry;
use crate::trace::QuerySpan;
use crate::trace::RequestSpan;
use crate::trace::SpanSink;
use opentelemetry::metrics::MeterProvider as _;
use opentelemetry::trace::SpanContext;
use opentelemetry::trace::SpanId;
use opentelemetry::trace::SpanKind;
use opentelemetry::trace::Status;
use opentelemetry::trace::TraceFlags;
use opentelemetry::trace::TraceId;
use opentelemetry::trace::TraceState;
use opentelemetry::InstrumentationScope;
use opentelemetry::Key;
use opentelemetry::KeyValue;
use opentelemetry::Value;
use opentelemetry_http::Bytes;
use opentelemetry_http::HttpClient;
use opentelemetry_http::HttpError;
use opentelemetry_http::Request;
use opentelemetry_http::Response;
use opentelemetry_otlp::MetricExporter;
use opentelemetry_otlp::SpanExporter;
use opentelemetry_otlp::WithExportConfig as _;
use opentelemetry_otlp::WithHttpConfig as _;
use opentelemetry_sdk::metrics::PeriodicReader;
use opentelemetry_sdk::metrics::SdkMeterProvider;
use opentelemetry_sdk::trace::BatchSpanProcessor;
use opentelemetry_sdk::trace::SpanData;
use opentelemetry_sdk::trace::SpanEvents;
use opentelemetry_sdk::trace::SpanLinks;
use opentelemetry_sdk::trace::SpanProcessor as _;
use opentelemetry_sdk::Resource;
use std::fmt;
use std::io::Read as _;
use std::sync::Arc;
use std::time::Duration;
use std::time::SystemTime;
use std::time::UNIX_EPOCH;

const DEFAULT_ENDPOINT: &str = "http://localhost:4318";
const DEFAULT_TIMEOUT: Duration = Duration::from_secs(10);
const MAX_RESPONSE_BYTES: u64 = 4 << 20;

/// Which signals to export, and where. The default exports nothing.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OtlpConfig {
    /// The full URL that spans are posted to.
    pub traces_endpoint: Option<String>,
    /// The full URL that metrics are posted to.
    pub metrics_endpoint: Option<String>,
    /// Limit on each export request.
    pub timeout: Duration,
    /// Export everything buffered before each response returns. Set on
    /// Lambda (`AWS_LAMBDA_FUNCTION_NAME`), which freezes the process
    /// between invocations and would hold buffered telemetry until the next
    /// one.
    pub flush_each_request: bool,
}

impl OtlpConfig {
    pub fn from_env() -> Result<Self, String> {
        Self::from_lookup(|name| std::env::var(name).ok())
    }

    /// Reads the configuration through `lookup`, which returns a variable's
    /// value. Empty values count as unset.
    pub fn from_lookup(lookup: impl Fn(&str) -> Option<String>) -> Result<Self, String> {
        let get = |name: &str| lookup(name).filter(|v| !v.trim().is_empty());
        let mut config = Self {
            timeout: match get("OTEL_EXPORTER_OTLP_TIMEOUT") {
                Some(ms) => Duration::from_millis(ms.trim().parse().map_err(|_| {
                    format!("OTEL_EXPORTER_OTLP_TIMEOUT={ms} is not a number of milliseconds")
                })?),
                None => DEFAULT_TIMEOUT,
            },
            flush_each_request: get("AWS_LAMBDA_FUNCTION_NAME").is_some(),
            ..Self::default()
        };
        if get("OTEL_SDK_DISABLED").is_some_and(|v| v.trim().eq_ignore_ascii_case("true")) {
            return Ok(config);
        }
        let general = get("OTEL_EXPORTER_OTLP_ENDPOINT");
        let signal = |signal: &str, path: &str| -> Result<Option<String>, String> {
            let upper = signal.to_ascii_uppercase();
            let specific = get(&format!("OTEL_EXPORTER_OTLP_{upper}_ENDPOINT"));
            let exporter_var = format!("OTEL_{upper}_EXPORTER");
            let enabled = match get(&exporter_var) {
                Some(list) => exporter_list_enables_otlp(&exporter_var, &list)?,
                None => specific.is_some() || general.is_some(),
            };
            if !enabled {
                return Ok(None);
            }
            for protocol_var in [
                format!("OTEL_EXPORTER_OTLP_{upper}_PROTOCOL"),
                "OTEL_EXPORTER_OTLP_PROTOCOL".to_string(),
            ] {
                if let Some(protocol) = get(&protocol_var) {
                    if protocol.trim() != "http/protobuf" {
                        return Err(format!(
                            "{protocol_var}={protocol} is not supported; use http/protobuf"
                        ));
                    }
                    break;
                }
            }
            Ok(Some(match specific {
                Some(url) => url,
                None => {
                    let base = general.as_deref().unwrap_or(DEFAULT_ENDPOINT);
                    format!("{}/{path}", base.trim_end_matches('/'))
                }
            }))
        };
        config.traces_endpoint = signal("traces", "v1/traces")?;
        config.metrics_endpoint = signal("metrics", "v1/metrics")?;
        Ok(config)
    }

    pub fn is_enabled(&self) -> bool {
        self.traces_endpoint.is_some() || self.metrics_endpoint.is_some()
    }
}

fn exporter_list_enables_otlp(var: &str, list: &str) -> Result<bool, String> {
    let mut otlp = false;
    for name in list.split(',').map(str::trim) {
        match name {
            "otlp" => otlp = true,
            "none" | "" => {}
            other => return Err(format!("{var}={list}: exporter {other} is not supported")),
        }
    }
    Ok(otlp)
}

/// Returns the resource from `OTEL_SERVICE_NAME` and
/// `OTEL_RESOURCE_ATTRIBUTES`, with `service.name` defaulting to
/// `default_service` and `service.instance.id` to `instance_id`.
pub fn resource_from_env(default_service: &str, instance_id: &str) -> Resource {
    let detected = Resource::builder().build();
    let mut builder = Resource::builder();
    let service = detected.get(&Key::from_static_str("service.name"));
    if service.is_none_or(|v| v.as_str().starts_with("unknown_service")) {
        builder = builder.with_service_name(default_service.to_string());
    }
    if detected
        .get(&Key::from_static_str("service.instance.id"))
        .is_none()
    {
        builder = builder.with_attribute(KeyValue::new(
            "service.instance.id",
            instance_id.to_string(),
        ));
    }
    builder.build()
}

/// Running OTLP exporters. Each signal has its own background thread.
pub struct OtlpTelemetry {
    spans: Option<BatchSpanProcessor>,
    meters: Option<SdkMeterProvider>,
    flush_each_request: bool,
    scope: InstrumentationScope,
}

impl fmt::Debug for OtlpTelemetry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OtlpTelemetry")
            .field("traces", &self.spans.is_some())
            .field("metrics", &self.meters.is_some())
            .field("flush_each_request", &self.flush_each_request)
            .finish()
    }
}

impl OtlpTelemetry {
    /// Starts an exporter for each signal that `config` enables.
    pub fn start(config: &OtlpConfig, resource: Resource) -> Result<Self, String> {
        let client = UreqClient {
            agent: ureq::AgentBuilder::new().timeout(config.timeout).build(),
        };
        let spans = match &config.traces_endpoint {
            Some(endpoint) => {
                let exporter = SpanExporter::builder()
                    .with_http()
                    .with_http_client(client.clone())
                    .with_endpoint(endpoint.clone())
                    .with_timeout(config.timeout)
                    .build()
                    .map_err(|e| format!("OTLP span exporter: {e}"))?;
                let mut processor = BatchSpanProcessor::builder(exporter).build();
                processor.set_resource(&resource);
                Some(processor)
            }
            None => None,
        };
        let meters = match &config.metrics_endpoint {
            Some(endpoint) => {
                let exporter = MetricExporter::builder()
                    .with_http()
                    .with_http_client(client)
                    .with_endpoint(endpoint.clone())
                    .with_timeout(config.timeout)
                    .build()
                    .map_err(|e| format!("OTLP metric exporter: {e}"))?;
                Some(
                    SdkMeterProvider::builder()
                        .with_resource(resource)
                        .with_reader(PeriodicReader::builder(exporter).build())
                        .build(),
                )
            }
            None => None,
        };
        Ok(Self {
            spans,
            meters,
            flush_each_request: config.flush_each_request,
            scope: InstrumentationScope::builder("ltx-vfs")
                .with_version(env!("CARGO_PKG_VERSION"))
                .build(),
        })
    }

    /// Telemetry hooks for a node: an [`OtelSink`] when metrics are exported,
    /// and the system clock, so span times are wall-clock times.
    pub fn telemetry(&self) -> Telemetry {
        Telemetry {
            sink: self.meters.as_ref().map(|provider| {
                Arc::new(OtelSink::new(&provider.meter("ltx-vfs"))) as Arc<dyn MetricsSink>
            }),
            clock: Some(Arc::new(SystemClock)),
        }
    }

    /// Exports everything buffered and waits for the collector to answer.
    pub fn flush(&self) {
        if let Some(spans) = &self.spans {
            if let Err(e) = spans.force_flush() {
                log_export_error("traces", &e.to_string());
            }
        }
        if let Some(meters) = &self.meters {
            if let Err(e) = meters.force_flush() {
                log_export_error("metrics", &e.to_string());
            }
        }
    }

    /// Exports everything buffered and stops the export threads.
    pub fn shutdown(&self) {
        if let Some(spans) = &self.spans {
            if let Err(e) = spans.shutdown() {
                log_export_error("traces", &e.to_string());
            }
        }
        if let Some(meters) = &self.meters {
            if let Err(e) = meters.shutdown() {
                log_export_error("metrics", &e.to_string());
            }
        }
    }
}

impl SpanSink for OtlpTelemetry {
    fn export(&self, span: QuerySpan) {
        if let Some(processor) = &self.spans {
            for data in span_data(&span, &self.scope) {
                processor.on_end(data);
            }
        }
        if self.flush_each_request {
            self.flush();
        }
    }
}

fn log_export_error(signal: &str, error: &str) {
    eprintln!(
        "{}",
        serde_json::json!({
            "severity": "WARNING",
            "message": "OTLP export failed",
            "signal": signal,
            "error": error,
        })
    );
}

/// The system clock, in microseconds since the Unix epoch.
struct SystemClock;

impl Clock for SystemClock {
    fn now_micros(&self) -> u64 {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_micros() as u64)
            .unwrap_or(0)
    }
}

fn time(micros: u64) -> SystemTime {
    UNIX_EPOCH + Duration::from_micros(micros)
}

/// Converts a query span into a server span and a client span for each store
/// request under it. An unsampled or malformed span exports nothing.
fn span_data(span: &QuerySpan, scope: &InstrumentationScope) -> Vec<SpanData> {
    if !span.sampled {
        return Vec::new();
    }
    let (Ok(trace_id), Ok(span_id)) = (
        TraceId::from_hex(&span.trace_id),
        SpanId::from_hex(&span.span_id),
    ) else {
        return Vec::new();
    };
    let parent = span
        .parent_span_id
        .as_deref()
        .and_then(|id| SpanId::from_hex(id).ok());
    let context = |id| {
        SpanContext::new(
            trace_id,
            id,
            TraceFlags::SAMPLED,
            false,
            TraceState::default(),
        )
    };
    let a = &span.attributes;
    let mut attributes = vec![
        KeyValue::new("ltx.node_id", a.node_id.clone()),
        KeyValue::new("ltx.db_id", a.db_id.clone()),
        KeyValue::new("ltx.rows", a.rows as i64),
        KeyValue::new("ltx.changes", a.changes as i64),
        KeyValue::new("ltx.store_requests", a.store_requests as i64),
    ];
    let optional = [
        ("ltx.branch", a.branch.clone().map(Value::from)),
        ("ltx.min_txid", a.min_txid.map(|v| Value::I64(v as i64))),
        ("ltx.tip_txid", a.tip_txid.map(|v| Value::I64(v as i64))),
    ];
    attributes.extend(
        optional
            .into_iter()
            .filter_map(|(k, v)| Some(KeyValue::new(k, v?))),
    );
    let mut out = vec![SpanData {
        span_context: context(span_id),
        parent_span_id: parent.unwrap_or(SpanId::INVALID),
        parent_span_is_remote: parent.is_some(),
        span_kind: SpanKind::Server,
        name: span.name.clone().into(),
        start_time: time(span.start_micros),
        end_time: time(span.end_micros),
        attributes,
        dropped_attributes_count: 0,
        events: SpanEvents::default(),
        links: SpanLinks::default(),
        status: match &a.error {
            Some(e) => Status::error(e.clone()),
            None => Status::Unset,
        },
        instrumentation_scope: scope.clone(),
    }];
    out.extend(
        span.requests
            .iter()
            .filter_map(|r| request_data(r, &context, span_id, scope)),
    );
    out
}

fn request_data(
    request: &RequestSpan,
    context: &impl Fn(SpanId) -> SpanContext,
    parent: SpanId,
    scope: &InstrumentationScope,
) -> Option<SpanData> {
    let id = SpanId::from_hex(&request.span_id).ok()?;
    let mut attributes = vec![
        KeyValue::new("http.request.method", request.method.clone()),
        KeyValue::new("url.full", request.url.clone()),
    ];
    if let Some(status) = request.status {
        attributes.push(KeyValue::new(
            "http.response.status_code",
            i64::from(status),
        ));
    }
    // 404 and 412 answer existence checks and conditional writes, so only a
    // failed exchange or a server error marks the span.
    let status = match (&request.error, request.status) {
        (Some(e), _) => Status::error(e.clone()),
        (None, Some(code)) if code >= 500 => Status::error(format!("HTTP {code}")),
        _ => Status::Unset,
    };
    Some(SpanData {
        span_context: context(id),
        parent_span_id: parent,
        parent_span_is_remote: false,
        span_kind: SpanKind::Client,
        name: request.method.clone().into(),
        start_time: time(request.start_micros),
        end_time: time(request.end_micros.max(request.start_micros)),
        attributes,
        dropped_attributes_count: 0,
        events: SpanEvents::default(),
        links: SpanLinks::default(),
        status,
        instrumentation_scope: scope.clone(),
    })
}

/// An OTLP [`HttpClient`] over blocking `ureq`. The SDK runs exports on its
/// own threads, so blocking there holds up nothing else.
#[derive(Clone)]
struct UreqClient {
    agent: ureq::Agent,
}

impl fmt::Debug for UreqClient {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("UreqClient")
    }
}

#[async_trait::async_trait]
impl HttpClient for UreqClient {
    async fn send_bytes(&self, request: Request<Bytes>) -> Result<Response<Bytes>, HttpError> {
        let (parts, body) = request.into_parts();
        let mut req = self
            .agent
            .request(parts.method.as_str(), &parts.uri.to_string());
        for (name, value) in &parts.headers {
            req = req.set(name.as_str(), value.to_str()?);
        }
        let resp = match req.send_bytes(&body) {
            Ok(r) | Err(ureq::Error::Status(_, r)) => r,
            Err(e) => return Err(Box::new(e)),
        };
        let mut builder = Response::builder().status(resp.status());
        for name in resp.headers_names() {
            if let Some(value) = resp.header(&name) {
                builder = builder.header(name.as_str(), value);
            }
        }
        let mut buf = Vec::new();
        resp.into_reader()
            .take(MAX_RESPONSE_BYTES)
            .read_to_end(&mut buf)?;
        Ok(builder.body(Bytes::from(buf))?)
    }
}

#[cfg(test)]
mod tests;
