use super::*;
use crate::metrics::Counter;
use crate::metrics::Labels;
use crate::metrics::StoreOp;
use crate::test_http;
use crate::trace::QueryAttributes;
use opentelemetry_proto::tonic::collector::metrics::v1::ExportMetricsServiceRequest;
use opentelemetry_proto::tonic::collector::trace::v1::ExportTraceServiceRequest;
use opentelemetry_proto::tonic::common::v1::any_value;
use opentelemetry_proto::tonic::common::v1::KeyValue as ProtoKeyValue;
use opentelemetry_proto::tonic::trace::v1::span::SpanKind as ProtoSpanKind;
use prost::Message as _;
use std::collections::BTreeMap;
use std::sync::Mutex;

fn config(vars: &[(&str, &str)]) -> Result<OtlpConfig, String> {
    let vars: BTreeMap<String, String> = vars
        .iter()
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect();
    OtlpConfig::from_lookup(|name| vars.get(name).cloned())
}

#[test]
fn nothing_is_exported_without_otel_variables() {
    let c = config(&[]).unwrap();
    assert!(!c.is_enabled());
    assert!(!c.flush_each_request);
    assert_eq!(c.timeout, DEFAULT_TIMEOUT);
    // Only resource settings turn nothing on.
    let c = config(&[("OTEL_SERVICE_NAME", "orders")]).unwrap();
    assert!(!c.is_enabled());
}

#[test]
fn an_endpoint_turns_on_both_signals() {
    let c = config(&[("OTEL_EXPORTER_OTLP_ENDPOINT", "http://collector:4318/")]).unwrap();
    assert_eq!(
        c.traces_endpoint.as_deref(),
        Some("http://collector:4318/v1/traces")
    );
    assert_eq!(
        c.metrics_endpoint.as_deref(),
        Some("http://collector:4318/v1/metrics")
    );
}

#[test]
fn exporter_variables_choose_signals() {
    let c = config(&[
        ("OTEL_EXPORTER_OTLP_ENDPOINT", "http://collector:4318"),
        ("OTEL_TRACES_EXPORTER", "none"),
    ])
    .unwrap();
    assert_eq!(c.traces_endpoint, None);
    assert!(c.metrics_endpoint.is_some());

    let c = config(&[("OTEL_METRICS_EXPORTER", "otlp")]).unwrap();
    assert_eq!(c.traces_endpoint, None);
    assert_eq!(
        c.metrics_endpoint.as_deref(),
        Some("http://localhost:4318/v1/metrics")
    );

    let c = config(&[(
        "OTEL_EXPORTER_OTLP_TRACES_ENDPOINT",
        "https://otlp.example/custom/path",
    )])
    .unwrap();
    assert_eq!(
        c.traces_endpoint.as_deref(),
        Some("https://otlp.example/custom/path")
    );
    assert_eq!(c.metrics_endpoint, None);

    let c = config(&[
        ("OTEL_EXPORTER_OTLP_ENDPOINT", "http://collector:4318"),
        ("OTEL_SDK_DISABLED", "true"),
    ])
    .unwrap();
    assert!(!c.is_enabled());
}

#[test]
fn unsupported_settings_are_errors() {
    let err = config(&[("OTEL_TRACES_EXPORTER", "zipkin")]).unwrap_err();
    assert!(err.contains("zipkin"), "{err}");
    let err = config(&[
        ("OTEL_EXPORTER_OTLP_ENDPOINT", "http://collector:4317"),
        ("OTEL_EXPORTER_OTLP_PROTOCOL", "grpc"),
    ])
    .unwrap_err();
    assert!(err.contains("http/protobuf"), "{err}");
    assert!(config(&[("OTEL_EXPORTER_OTLP_TIMEOUT", "soon")]).is_err());
    // The signal-specific protocol wins over the general one.
    config(&[
        ("OTEL_EXPORTER_OTLP_ENDPOINT", "http://collector:4318"),
        ("OTEL_EXPORTER_OTLP_PROTOCOL", "grpc"),
        ("OTEL_EXPORTER_OTLP_TRACES_PROTOCOL", "http/protobuf"),
        ("OTEL_METRICS_EXPORTER", "none"),
    ])
    .unwrap();
}

#[test]
fn lambda_flushes_each_request_and_timeout_is_read() {
    let c = config(&[
        ("AWS_LAMBDA_FUNCTION_NAME", "ltx"),
        ("OTEL_EXPORTER_OTLP_TIMEOUT", "2500"),
    ])
    .unwrap();
    assert!(c.flush_each_request);
    assert_eq!(c.timeout, Duration::from_millis(2500));
    assert!(!c.is_enabled());
}

/// The path and body of each request a [`receiver`] got.
type Received = Arc<Mutex<Vec<(String, Vec<u8>)>>>;

/// An OTLP/HTTP receiver that keeps each request's path and body.
fn receiver() -> (test_http::MockServer, Received) {
    let received = Arc::new(Mutex::new(Vec::new()));
    let keep = Arc::clone(&received);
    let server = test_http::spawn(move |req| {
        assert_eq!(
            req.header("content-type"),
            Some("application/x-protobuf"),
            "OTLP/HTTP with protobuf payloads"
        );
        keep.lock()
            .unwrap()
            .push((req.path().to_string(), req.body));
        test_http::MockResponse::new(200, Vec::new())
            .with_header("Content-Type", "application/x-protobuf")
    });
    (server, received)
}

fn string_attr(attrs: &[ProtoKeyValue], key: &str) -> Option<String> {
    attrs.iter().find(|kv| kv.key == key).and_then(|kv| {
        match kv.value.as_ref()?.value.as_ref()? {
            any_value::Value::StringValue(s) => Some(s.clone()),
            any_value::Value::IntValue(i) => Some(i.to_string()),
            _ => None,
        }
    })
}

#[test]
fn spans_and_metrics_reach_an_otlp_receiver() {
    let (server, received) = receiver();
    let config = OtlpConfig {
        traces_endpoint: Some(format!("{}/v1/traces", server.url)),
        metrics_endpoint: Some(format!("{}/v1/metrics", server.url)),
        timeout: Duration::from_secs(5),
        flush_each_request: false,
    };
    let resource = Resource::builder_empty()
        .with_service_name("ltx-test")
        .build();
    let otlp = OtlpTelemetry::start(&config, resource).unwrap();
    let telemetry = otlp.telemetry();
    telemetry.sink.as_ref().expect("metrics are on").add(
        Counter::StoreRequests,
        Labels::op(StoreOp::Get),
        3,
    );

    let span = QuerySpan {
        name: "ltx.query".to_string(),
        trace_id: "4bf92f3577b34da6a3ce929d0e0e4736".to_string(),
        span_id: "1111111111111111".to_string(),
        parent_span_id: Some("00f067aa0ba902b7".to_string()),
        sampled: true,
        start_micros: 1_700_000_000_000_000,
        end_micros: 1_700_000_000_002_000,
        attributes: QueryAttributes {
            node_id: "node-a".to_string(),
            db_id: "app".to_string(),
            branch: Some("main".to_string()),
            min_txid: Some(7),
            store_requests: 1,
            ..QueryAttributes::default()
        },
        requests: vec![RequestSpan {
            span_id: "2222222222222222".to_string(),
            method: "GET".to_string(),
            url: "https://storage.test/b/o".to_string(),
            status: Some(404),
            error: None,
            start_micros: 1_700_000_000_000_500,
            end_micros: 1_700_000_000_001_500,
        }],
    };
    otlp.export(span.clone());
    otlp.export(QuerySpan {
        sampled: false,
        ..span
    });
    otlp.flush();
    otlp.shutdown();

    let received = received.lock().unwrap();
    let traces: Vec<ExportTraceServiceRequest> = received
        .iter()
        .filter(|(path, _)| path == "/v1/traces")
        .map(|(_, body)| ExportTraceServiceRequest::decode(body.as_slice()).unwrap())
        .collect();
    let resource_spans: Vec<_> = traces.iter().flat_map(|r| &r.resource_spans).collect();
    assert!(!resource_spans.is_empty());
    let service = string_attr(
        &resource_spans[0].resource.as_ref().unwrap().attributes,
        "service.name",
    );
    assert_eq!(service.as_deref(), Some("ltx-test"));
    let spans: Vec<_> = resource_spans
        .iter()
        .flat_map(|r| &r.scope_spans)
        .flat_map(|s| &s.spans)
        .collect();
    assert_eq!(spans.len(), 2, "the unsampled span is dropped");
    let query = spans.iter().find(|s| s.name == "ltx.query").unwrap();
    let request = spans.iter().find(|s| s.name == "GET").unwrap();
    let trace_id = TraceId::from_hex("4bf92f3577b34da6a3ce929d0e0e4736")
        .unwrap()
        .to_bytes();
    assert_eq!(query.trace_id, trace_id);
    assert_eq!(request.trace_id, trace_id);
    assert_eq!(query.span_id, [0x11; 8]);
    assert_eq!(
        query.parent_span_id,
        SpanId::from_hex("00f067aa0ba902b7").unwrap().to_bytes()
    );
    assert_eq!(query.kind, ProtoSpanKind::Server as i32);
    assert_eq!(query.start_time_unix_nano, 1_700_000_000_000_000_000);
    assert_eq!(
        string_attr(&query.attributes, "ltx.node_id").as_deref(),
        Some("node-a")
    );
    assert_eq!(
        string_attr(&query.attributes, "ltx.min_txid").as_deref(),
        Some("7")
    );
    assert_eq!(request.span_id, [0x22; 8]);
    assert_eq!(request.parent_span_id, [0x11; 8]);
    assert_eq!(request.kind, ProtoSpanKind::Client as i32);
    assert_eq!(
        string_attr(&request.attributes, "http.response.status_code").as_deref(),
        Some("404")
    );

    let metric_names: Vec<String> = received
        .iter()
        .filter(|(path, _)| path == "/v1/metrics")
        .map(|(_, body)| ExportMetricsServiceRequest::decode(body.as_slice()).unwrap())
        .flat_map(|r| r.resource_metrics)
        .flat_map(|r| r.scope_metrics)
        .flat_map(|s| s.metrics)
        .map(|m| m.name)
        .collect();
    assert!(
        metric_names
            .iter()
            .any(|n| n == Counter::StoreRequests.name()),
        "{metric_names:?}"
    );
}

#[test]
fn flush_each_request_exports_before_export_returns() {
    let (server, received) = receiver();
    let config = OtlpConfig {
        traces_endpoint: Some(format!("{}/v1/traces", server.url)),
        metrics_endpoint: None,
        timeout: Duration::from_secs(5),
        flush_each_request: true,
    };
    let otlp = OtlpTelemetry::start(&config, Resource::builder_empty().build()).unwrap();
    assert!(otlp.telemetry().sink.is_none());
    otlp.export(QuerySpan {
        name: "ltx.query".to_string(),
        trace_id: "4bf92f3577b34da6a3ce929d0e0e4736".to_string(),
        span_id: "1111111111111111".to_string(),
        parent_span_id: None,
        sampled: true,
        start_micros: 1,
        end_micros: 2,
        attributes: QueryAttributes::default(),
        requests: Vec::new(),
    });
    assert_eq!(received.lock().unwrap().len(), 1);
    otlp.shutdown();
}
