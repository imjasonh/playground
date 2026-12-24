//! A two-tier cache over SimS3 with faults, checked under uatu.
//!
//! Run under uatu, which tries many operation sequences and fault choices:
//!
//! ```sh
//! cargo build --release --manifest-path ../uatu/Cargo.toml
//! CARGO_TARGET_WASM32_WASIP1_RUNNER="$PWD/../uatu/target/release/uatu exec" \
//!   cargo test --target wasm32-wasip1 --test uatu
//! ```
//!
//! Plain `cargo test` runs it once with random draws.

use std::collections::BTreeMap;

use uatu_s3::{FaultConfig, GetCondition, PutCondition, S3Error, SimS3};

/// An in-memory tier in front of the bucket. It remembers each key's ETag
/// and revalidates with `If-None-Match` on every read, so a write that
/// lands late can't leave it serving stale bytes.
#[derive(Default)]
struct Cache {
    mem: BTreeMap<String, (String, Vec<u8>)>,
}

impl Cache {
    fn read(&mut self, s3: &mut SimS3, key: &str) -> Result<Option<Vec<u8>>, S3Error> {
        let cond = self
            .mem
            .get(key)
            .map(|(etag, _)| GetCondition::IfNoneMatch(etag.clone()));
        match s3.get_object(key, cond.as_ref()) {
            Ok(obj) => {
                self.mem
                    .insert(key.to_string(), (obj.meta.etag, obj.body.clone()));
                Ok(Some(obj.body))
            }
            Err(S3Error::NotModified) => {
                uatu::sometimes("served_from_memory", true);
                Ok(self.mem.get(key).map(|(_, body)| body.clone()))
            }
            Err(S3Error::NoSuchKey) => {
                self.mem.remove(key);
                Ok(None)
            }
            Err(e) => Err(e),
        }
    }

    fn write(
        &mut self,
        s3: &mut SimS3,
        key: &str,
        body: &[u8],
        cond: PutCondition,
    ) -> Result<(), S3Error> {
        match s3.put_object(key, body, cond) {
            Ok(etag) => {
                self.mem.insert(key.to_string(), (etag, body.to_vec()));
                Ok(())
            }
            Err(e) => {
                self.mem.remove(key);
                Err(e)
            }
        }
    }

    fn delete(&mut self, s3: &mut SimS3, key: &str) -> Result<(), S3Error> {
        self.mem.remove(key);
        s3.delete_object(key, None)
    }
}

#[test]
fn cache_reads_match_the_bucket() {
    let mut s3 = SimS3::new(FaultConfig {
        transient_permille: 50,
        response_lost_permille: 50,
        abandon_permille: 150,
        retry_permille: 100,
        key_error_permille: 0,
        drop_permille: 200,
        land_delay_calls: (0, 4),
    });
    let mut cache = Cache::default();
    let keys = ["a", "b"];

    let mut steps = 0;
    while steps < 40 && uatu::chance(39, 40) {
        steps += 1;
        s3.now_ms += 1;
        let key = *uatu::pick(&keys);
        match uatu::range(0..4) {
            0 => {
                if let Ok(got) = cache.read(&mut s3, key) {
                    uatu::always!(
                        "read_matches_bucket",
                        got.as_deref() == s3.peek(key),
                        "read {key} = {got:?}, bucket has {:?}",
                        s3.peek(key)
                    );
                }
            }
            1 => {
                let body = [uatu::range(0..4u8)];
                let _ = cache.write(&mut s3, key, &body, PutCondition::None);
            }
            2 => {
                let body = [uatu::range(0..4u8)];
                let res = cache.write(&mut s3, key, &body, PutCondition::IfNoneMatchStar);
                uatu::sometimes(
                    "create_conflicted_with_one_in_flight",
                    res == Err(S3Error::ConditionalRequestConflict),
                );
            }
            _ => {
                let _ = cache.delete(&mut s3, key);
            }
        }
    }

    s3.faults = FaultConfig::none();
    s3.settle();
    for key in keys {
        let got = cache.read(&mut s3, key).unwrap();
        uatu::always!(
            "settled_read_matches_bucket",
            got.as_deref() == s3.peek(key),
            "read {key} = {got:?}, bucket has {:?}",
            s3.peek(key)
        );
    }
    uatu::sometimes(
        "abandoned_put_landed_after_delete",
        s3.stats.resurrected > 0,
    );
}

/// A counter that clients advance with `If-Match` writes. A write that
/// times out can still land later, but only while the counter holds the
/// value it read, so the counter never goes backward and never loses a write
/// that was acknowledged.
#[test]
fn if_match_counter_never_goes_backward() {
    let mut s3 = SimS3::new(FaultConfig {
        transient_permille: 50,
        response_lost_permille: 50,
        abandon_permille: 200,
        retry_permille: 100,
        key_error_permille: 0,
        drop_permille: 100,
        land_delay_calls: (0, 16),
    });
    let key = "counter";
    let mut acked = 0u8;
    let mut last_seen = 0u8;

    let mut steps = 0;
    while steps < 60 && uatu::chance(59, 60) {
        steps += 1;
        s3.now_ms += 1;
        match s3.get_object(key, None) {
            Ok(obj) => {
                let next = obj.body[0] + 1;
                if s3
                    .put_object(key, &[next], PutCondition::IfMatch(obj.meta.etag))
                    .is_ok()
                {
                    acked = acked.max(next);
                }
            }
            Err(S3Error::NoSuchKey) => {
                let _ = s3.put_object(key, &[0], PutCondition::IfNoneMatchStar);
            }
            Err(_) => {}
        }
        let now = s3.peek(key).map_or(0, |b| b[0]);
        uatu::always!(
            "counter_never_decreases",
            now >= last_seen,
            "counter went from {last_seen} to {now}"
        );
        uatu::always!(
            "acknowledged_write_survives",
            now >= acked,
            "counter is {now}, but a write of {acked} was acknowledged"
        );
        last_seen = last_seen.max(now);
    }

    s3.settle();
    uatu::sometimes("late_write_landed", s3.stats.late_landed > 0);
    uatu::sometimes("late_write_rejected", s3.stats.late_rejected > 0);
}
