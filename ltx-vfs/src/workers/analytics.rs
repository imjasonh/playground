//! Reports a Worker's engine and store metrics to Workers Analytics Engine.
//!
//! An [`AnalyticsReporter`] collects every event of one isolate's node and
//! store in one [`EngineMetrics`]: give [`AnalyticsReporter::telemetry`] to
//! the node's [`crate::sequencer::NodeConfig`] and to an
//! [`crate::metrics::InstrumentedStore`] around the store. After each
//! request, [`AnalyticsReporter::report`] writes the change since the last
//! report as the data points of [`crate::metrics::analytics_engine`].

use crate::cache::EngineMetrics;
use crate::metrics::analytics_engine::data_points;
use crate::metrics::analytics_engine::DataPoint;
use crate::metrics::Clock;
use crate::metrics::Telemetry;
use std::sync::Arc;
use std::sync::Mutex;

/// An Analytics Engine dataset binding.
pub trait DatasetWriter {
    fn write_data_point(&self, point: &DataPoint) -> Result<(), String>;
}

pub struct AnalyticsReporter {
    totals: Arc<Mutex<EngineMetrics>>,
    reported: Mutex<EngineMetrics>,
    index: String,
    blobs: Vec<String>,
}

impl AnalyticsReporter {
    /// Indexes each data point by `index`, such as the database ID, and adds
    /// `blobs`, such as the node ID, after the point's kind.
    pub fn new(index: impl Into<String>, blobs: Vec<String>) -> Self {
        Self {
            totals: Arc::new(Mutex::new(EngineMetrics::default())),
            reported: Mutex::new(EngineMetrics::default()),
            index: index.into(),
            blobs,
        }
    }

    /// Telemetry that records into this reporter, timing latencies with
    /// `clock`.
    pub fn telemetry(&self, clock: Option<Arc<dyn Clock>>) -> Telemetry {
        Telemetry {
            sink: Some(Arc::clone(&self.totals) as _),
            clock,
        }
    }

    /// Writes what changed since the last report, if anything did. Requests
    /// that overlap in one isolate each report only their share of the
    /// change, so nothing is counted twice.
    pub fn report(&self, dataset: &dyn DatasetWriter) -> Result<(), String> {
        let current = self.totals.lock().expect("metrics mutex").clone();
        let previous = {
            let mut reported = self.reported.lock().expect("metrics mutex");
            if *reported == current {
                return Ok(());
            }
            std::mem::replace(&mut *reported, current.clone())
        };
        let blobs: Vec<&str> = self.blobs.iter().map(String::as_str).collect();
        for point in data_points(&previous, &current, &self.index, &blobs) {
            dataset.write_data_point(&point)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::LtxDatabase;
    use crate::metrics::analytics_engine::READ_DOUBLES;
    use crate::metrics::analytics_engine::WRITE_DOUBLES;
    use crate::metrics::Counter;
    use crate::metrics::InstrumentedStore;
    use crate::metrics::Labels;
    use crate::sequencer::NodeConfig;
    use crate::store::poll_immediate;
    use crate::store::MemObjectStore;
    use crate::store::SyncAsAsyncStore;
    use std::sync::atomic::AtomicU64;
    use std::sync::atomic::Ordering;

    #[derive(Default)]
    struct FakeDataset(Mutex<Vec<DataPoint>>);

    impl DatasetWriter for FakeDataset {
        fn write_data_point(&self, point: &DataPoint) -> Result<(), String> {
            self.0.lock().unwrap().push(point.clone());
            Ok(())
        }
    }

    struct TickClock(AtomicU64);

    impl Clock for TickClock {
        fn now_micros(&self) -> u64 {
            self.0.fetch_add(1_000, Ordering::Relaxed)
        }
    }

    fn column(points: &[DataPoint], kind: &str, names: &[&str], name: &str) -> f64 {
        let point = points.iter().find(|p| p.blobs[0] == kind).unwrap();
        point.doubles[names.iter().position(|n| *n == name).unwrap()]
    }

    #[test]
    fn a_query_writes_engine_and_store_deltas_once() {
        let reporter = AnalyticsReporter::new("orders", vec!["edge-1".to_string()]);
        let clock: Arc<dyn Clock> = Arc::new(TickClock(AtomicU64::new(0)));
        let telemetry = reporter.telemetry(Some(clock));
        let store = InstrumentedStore::new(Arc::new(MemObjectStore::new()), telemetry.clone());
        let adapter = SyncAsAsyncStore(&store);
        let cfg = NodeConfig {
            node_id: "edge-1".to_string(),
            db_id: "orders".to_string(),
            telemetry,
            ..NodeConfig::default()
        };
        let mut db = LtxDatabase::new_sans_io("edge-1.db", cfg, 1_000);
        let dataset = FakeDataset::default();

        reporter.report(&dataset).unwrap();
        assert!(dataset.0.lock().unwrap().is_empty(), "nothing happened yet");

        poll_immediate(db.execute_async(
            &adapter,
            Some("main"),
            None,
            "CREATE TABLE t (v); INSERT INTO t VALUES (1)",
            1_000,
        ))
        .unwrap();
        reporter.report(&dataset).unwrap();
        let first = std::mem::take(&mut *dataset.0.lock().unwrap());
        assert_eq!(first.len(), 3);
        assert!(first.iter().all(|p| p.indexes == ["orders"]));
        assert!(first.iter().all(|p| p.blobs[1] == "edge-1"));
        assert!(column(&first, "writes", &WRITE_DOUBLES, "batches") >= 1.0);
        let puts = column(&first, "reads", &READ_DOUBLES, "store_put");
        assert!(puts >= 1.0, "the store's requests are counted");

        reporter.report(&dataset).unwrap();
        assert!(dataset.0.lock().unwrap().is_empty(), "no change, no points");

        poll_immediate(db.execute_async(
            &adapter,
            Some("main"),
            None,
            "INSERT INTO t VALUES (2)",
            1_000,
        ))
        .unwrap();
        reporter.report(&dataset).unwrap();
        let second = dataset.0.lock().unwrap().clone();
        assert_eq!(column(&second, "writes", &WRITE_DOUBLES, "batches"), 1.0);
    }

    #[test]
    fn a_failed_write_is_returned() {
        struct Broken;
        impl DatasetWriter for Broken {
            fn write_data_point(&self, _point: &DataPoint) -> Result<(), String> {
                Err("binding gone".to_string())
            }
        }
        let reporter = AnalyticsReporter::new("db", Vec::new());
        let sink = reporter.telemetry(None).sink.unwrap();
        sink.add(Counter::GcSweeps, Labels::NONE, 1);
        assert_eq!(reporter.report(&Broken).unwrap_err(), "binding gone");
    }
}
