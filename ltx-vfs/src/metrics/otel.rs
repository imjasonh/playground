//! A [`MetricsSink`] that records into OpenTelemetry instruments.
//!
//! [`OtelSink::new`] builds every instrument and attribute set once, so
//! recording only indexes arrays. The application owns the
//! `MeterProvider`, its SDK, and its exporter.

use crate::ltx::PageKind;
use crate::metrics::page_kind_str;
use crate::metrics::CacheTier;
use crate::metrics::Counter;
use crate::metrics::Gauge;
use crate::metrics::Labels;
use crate::metrics::Latency;
use crate::metrics::MetricsSink;
use crate::metrics::StoreOp;
use crate::metrics::LATENCY_BUCKETS_MICROS;
use opentelemetry::metrics::Counter as OtelCounter;
use opentelemetry::metrics::Gauge as OtelGauge;
use opentelemetry::metrics::Histogram;
use opentelemetry::metrics::Meter;
use opentelemetry::KeyValue;

/// Records engine metrics into instruments created from one [`Meter`].
///
/// Counters and the gauge keep the names of [`Counter::name`] and
/// [`Gauge::name`]. Latencies are `f64` histograms in seconds with the
/// boundaries of [`LATENCY_BUCKETS_MICROS`].
pub struct OtelSink {
    counters: Vec<OtelCounter<u64>>,
    l0_segments: OtelGauge<u64>,
    latencies: Vec<Histogram<f64>>,
    tier1_kind_attrs: [Vec<KeyValue>; 3],
    tier_attrs: [Vec<KeyValue>; 3],
    op_attrs: [Vec<KeyValue>; 6],
}

impl OtelSink {
    pub fn new(meter: &Meter) -> Self {
        let counters = Counter::ALL
            .iter()
            .map(|c| {
                meter
                    .u64_counter(c.name())
                    .with_description(c.help())
                    .build()
            })
            .collect();
        let l0_segments = meter
            .u64_gauge(Gauge::L0Segments.name())
            .with_description(Gauge::L0Segments.help())
            .build();
        let boundaries: Vec<f64> = LATENCY_BUCKETS_MICROS
            .iter()
            .map(|&micros| micros as f64 / 1e6)
            .collect();
        let latencies = Latency::ALL
            .iter()
            .map(|l| {
                meter
                    .f64_histogram(l.name())
                    .with_description(l.help())
                    .with_unit("s")
                    .with_boundaries(boundaries.clone())
                    .build()
            })
            .collect();
        let tier = |t: CacheTier| KeyValue::new("tier", t.as_str());
        let kind = |k: PageKind| KeyValue::new("page_kind", page_kind_str(k));
        Self {
            counters,
            l0_segments,
            latencies,
            tier1_kind_attrs: [PageKind::Header, PageKind::Interior, PageKind::Leaf]
                .map(|k| vec![tier(CacheTier::Tier1), kind(k)]),
            tier_attrs: CacheTier::ALL.map(|t| vec![tier(t)]),
            op_attrs: StoreOp::ALL.map(|op| vec![KeyValue::new("op", op.as_str())]),
        }
    }

    fn attrs(&self, labels: Labels) -> &[KeyValue] {
        if let Some(op) = labels.op {
            return &self.op_attrs[op as usize];
        }
        match (labels.tier, labels.page_kind) {
            (Some(CacheTier::Tier1), Some(k)) => &self.tier1_kind_attrs[kind_index(k)],
            (Some(t), _) => &self.tier_attrs[t as usize],
            (None, _) => &[],
        }
    }
}

fn kind_index(kind: PageKind) -> usize {
    match kind {
        PageKind::Header => 0,
        PageKind::Interior => 1,
        PageKind::Leaf => 2,
    }
}

impl MetricsSink for OtelSink {
    fn add(&self, counter: Counter, labels: Labels, value: u64) {
        self.counters[counter as usize].add(value, self.attrs(labels));
    }

    fn set(&self, gauge: Gauge, value: u64) {
        match gauge {
            Gauge::L0Segments => self.l0_segments.record(value, &[]),
        }
    }

    fn observe(&self, latency: Latency, labels: Labels, micros: u64) {
        self.latencies[latency as usize].record(micros as f64 / 1e6, self.attrs(labels));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentelemetry::metrics::HistogramBuilder;
    use opentelemetry::metrics::InstrumentBuilder;
    use opentelemetry::metrics::InstrumentProvider;
    use opentelemetry::metrics::SyncInstrument;
    use std::sync::Arc;
    use std::sync::Mutex;

    type Event = (String, f64, Vec<(String, String)>);

    #[derive(Default)]
    struct Recorder {
        events: Mutex<Vec<Event>>,
        boundaries: Mutex<Vec<(String, Vec<f64>)>>,
    }

    struct Instrument {
        name: String,
        recorder: Arc<Recorder>,
    }

    impl Instrument {
        fn push(&self, value: f64, attrs: &[KeyValue]) {
            let attrs = attrs
                .iter()
                .map(|kv| (kv.key.to_string(), kv.value.to_string()))
                .collect();
            self.recorder
                .events
                .lock()
                .unwrap()
                .push((self.name.clone(), value, attrs));
        }
    }

    impl SyncInstrument<u64> for Instrument {
        fn measure(&self, value: u64, attrs: &[KeyValue]) {
            self.push(value as f64, attrs);
        }
    }

    impl SyncInstrument<f64> for Instrument {
        fn measure(&self, value: f64, attrs: &[KeyValue]) {
            self.push(value, attrs);
        }
    }

    struct Provider(Arc<Recorder>);

    impl Provider {
        fn instrument(&self, name: &str) -> Arc<Instrument> {
            Arc::new(Instrument {
                name: name.to_string(),
                recorder: self.0.clone(),
            })
        }
    }

    impl InstrumentProvider for Provider {
        fn u64_counter(&self, b: InstrumentBuilder<'_, OtelCounter<u64>>) -> OtelCounter<u64> {
            OtelCounter::new(self.instrument(&b.name))
        }

        fn u64_gauge(&self, b: InstrumentBuilder<'_, OtelGauge<u64>>) -> OtelGauge<u64> {
            OtelGauge::new(self.instrument(&b.name))
        }

        fn f64_histogram(&self, b: HistogramBuilder<'_, Histogram<f64>>) -> Histogram<f64> {
            self.0
                .boundaries
                .lock()
                .unwrap()
                .push((b.name.to_string(), b.boundaries.clone().unwrap_or_default()));
            Histogram::new(self.instrument(&b.name))
        }
    }

    fn pair(k: &str, v: &str) -> (String, String) {
        (k.to_string(), v.to_string())
    }

    #[test]
    fn records_with_static_attributes() {
        let recorder = Arc::new(Recorder::default());
        let meter = Meter::new(Arc::new(Provider(recorder.clone())));
        let sink = OtelSink::new(&meter);

        sink.add(Counter::PageReads, Labels::tier1(PageKind::Interior), 3);
        sink.add(Counter::PageReads, Labels::tier(CacheTier::Origin), 1);
        sink.add(Counter::StoreRequests, Labels::op(StoreOp::GetRange), 2);
        sink.add(Counter::BatchesFlushed, Labels::NONE, 1);
        sink.set(Gauge::L0Segments, 4);
        sink.observe(Latency::Tier3Fetch, Labels::NONE, 2_500);

        let events = recorder.events.lock().unwrap().clone();
        assert_eq!(
            events,
            vec![
                (
                    "ltx_vfs_page_reads".to_string(),
                    3.0,
                    vec![pair("tier", "tier1"), pair("page_kind", "interior")]
                ),
                (
                    "ltx_vfs_page_reads".to_string(),
                    1.0,
                    vec![pair("tier", "origin")]
                ),
                (
                    "ltx_store_requests".to_string(),
                    2.0,
                    vec![pair("op", "get_range")]
                ),
                ("ltx_sequencer_batches_flushed".to_string(), 1.0, vec![]),
                ("ltx_compaction_l0_segments".to_string(), 4.0, vec![]),
                (
                    "ltx_tier3_fetch_duration_seconds".to_string(),
                    0.0025,
                    vec![]
                ),
            ]
        );

        let boundaries = recorder.boundaries.lock().unwrap();
        assert_eq!(boundaries.len(), Latency::ALL.len());
        assert_eq!(boundaries[0].1.first(), Some(&0.0001));
        assert_eq!(boundaries[0].1.last(), Some(&2.5));
    }

    #[test]
    fn every_counter_has_an_instrument() {
        let recorder = Arc::new(Recorder::default());
        let meter = Meter::new(Arc::new(Provider(recorder.clone())));
        let sink = OtelSink::new(&meter);
        for c in Counter::ALL {
            sink.add(c, Labels::NONE, 1);
        }
        let names: Vec<String> = recorder
            .events
            .lock()
            .unwrap()
            .iter()
            .map(|e| e.0.clone())
            .collect();
        let expected: Vec<String> = Counter::ALL.iter().map(|c| c.name().to_string()).collect();
        assert_eq!(names, expected);
    }
}
