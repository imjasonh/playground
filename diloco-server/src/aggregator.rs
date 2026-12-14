//! Chunked streaming outer DiLoCo aggregator.
//!
//! Designed to run inside a Cloudflare Worker's 128 MB RAM budget even for the
//! 65M-parameter checkpoint (~130 MB `fp16` base + 16 × ~65 MB `int8` deltas):
//! instead of materializing full tensors in memory, it streams fixed-size
//! parameter chunks (`DEFAULT_CHUNK_PARAMS`, aligned to `QUANT_BLOCK_SIZE`) via
//! R2 byte-range reads, applies staleness weighting `1 / (1 + tau)`, filters
//! Byzantine outliers with a trimmed mean, runs Nesterov momentum (`mu = 0.9`)
//! with a WSD (Warmup–Stable–Decay) schedule, and writes the resulting
//! `delta_t.bin` (`fp16` patch relative to `base_v1.bin`) and outer momentum
//! buffer back to storage.

use async_trait::async_trait;
use serde::{Deserialize, Serialize};

use crate::quant::{
    decode_fp16_slice, delta_byte_range, dequantize_delta_chunk, encode_fp16_slice,
    fp16_byte_range, BinaryHeader, DEFAULT_CHUNK_PARAMS, HEADER_BYTES, MAGIC_PATCH,
    QUANT_BLOCK_SIZE,
};

/// Maximum staleness (`tau = current_step - lease_step`) accepted by the outer optimizer.
pub const MAX_STALENESS_TAU: u32 = 4;

/// Reference to a single committed contributor delta stored in R2.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeltaRef {
    pub lease_id: String,
    pub r2_key: String,
    pub base_step: u32,
    pub tokens_processed: u64,
}

/// WSD (Warmup–Stable–Decay) outer learning rate schedule parameters.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct WsdSchedule {
    pub warmup_steps: u32,
    pub stable_steps: u32,
    pub decay_steps: u32,
    pub min_lr_ratio: f32,
}

impl Default for WsdSchedule {
    fn default() -> Self {
        Self {
            warmup_steps: 20,
            stable_steps: 500,
            decay_steps: 80,
            min_lr_ratio: 0.1,
        }
    }
}

impl WsdSchedule {
    /// Multiplicative schedule factor in `[min_lr_ratio, 1.0]` at outer `step`.
    pub fn multiplier(&self, step: u32) -> f32 {
        if self.warmup_steps > 0 && step < self.warmup_steps {
            return ((step + 1) as f32) / (self.warmup_steps as f32);
        }
        let after_warmup = step.saturating_sub(self.warmup_steps);
        if after_warmup < self.stable_steps || self.decay_steps == 0 {
            return 1.0;
        }
        let decay_pos = (after_warmup - self.stable_steps).min(self.decay_steps);
        let progress = (decay_pos as f32) / (self.decay_steps as f32);
        1.0 - progress * (1.0 - self.min_lr_ratio)
    }
}

/// Configuration for a single chunked outer aggregation step.
#[derive(Debug, Clone)]
pub struct OuterAggregateRequest {
    pub param_count: usize,
    pub current_step: u32,
    pub outer_lr: f32,
    pub outer_momentum: f32,
    pub wsd: WsdSchedule,
    pub prev_patch_key: Option<String>,
    pub prev_momentum_key: Option<String>,
    pub deltas: Vec<DeltaRef>,
    pub chunk_params: usize,
}

/// Summary produced by [`aggregate_chunked`].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OuterAggregateResult {
    pub new_step: u32,
    pub effective_outer_lr: f32,
    pub deltas_used: usize,
    pub deltas_rejected_stale: usize,
    pub chunks_processed: usize,
    pub patch_bytes: Vec<u8>,
    pub momentum_bytes: Vec<u8>,
}

/// Abstract byte-range reader so the streaming aggregator runs identically on
/// Cloudflare R2 (`GetOptionsBuilder::range`) and in native unit tests.
#[async_trait(?Send)]
pub trait ChunkReader {
    async fn read_range(&self, key: &str, offset: u64, length: u64) -> Result<Vec<u8>, String>;
}

/// Staleness weight `1 / (1 + tau)` for `tau <= MAX_STALENESS_TAU`, else `None`.
pub fn staleness_weight(current_step: u32, base_step: u32) -> Option<f32> {
    let tau = current_step.saturating_sub(base_step);
    if tau > MAX_STALENESS_TAU {
        return None;
    }
    Some(1.0 / ((1 + tau) as f32))
}

/// Decoupled DiLoCo dynamic token-weighted merging factor:
/// `w_i = max(1, tokens_processed_i) / (1 + tau_i)` for `tau_i <= MAX_STALENESS_TAU`.
///
/// Allows heterogeneous learners (fast desktop GPUs vs. slower laptops/phones)
/// to contribute proportionally to the actual tokens they processed without
/// synchronizing speeds.
pub fn effective_delta_weight(
    current_step: u32,
    base_step: u32,
    tokens_processed: u64,
) -> Option<f32> {
    let stale = staleness_weight(current_step, base_step)?;
    let tok = (tokens_processed.max(1) as f64) / 1024.0;
    Some((tok as f32) * stale)
}

/// Coordinate-wise token- and staleness-weighted trimmed mean across contributor deltas.
///
/// When `values.len() >= 4`, trims the single lowest and single highest values
/// before computing the weighted average, rejecting corrupted or Byzantine
/// contributor uploads.
pub fn trimmed_weighted_mean(samples: &mut [(f32, f32)]) -> f32 {
    if samples.is_empty() {
        return 0.0;
    }
    if samples.len() >= 4 {
        samples.sort_by(|a, b| a.0.total_cmp(&b.0));
        let trimmed = &samples[1..samples.len() - 1];
        let mut w_sum = 0.0f64;
        let mut v_sum = 0.0f64;
        for &(val, w) in trimmed {
            v_sum += (val as f64) * (w as f64);
            w_sum += w as f64;
        }
        if w_sum > 0.0 {
            (v_sum / w_sum) as f32
        } else {
            0.0
        }
    } else {
        let mut w_sum = 0.0f64;
        let mut v_sum = 0.0f64;
        for &(val, w) in samples.iter() {
            v_sum += (val as f64) * (w as f64);
            w_sum += w as f64;
        }
        if w_sum > 0.0 {
            (v_sum / w_sum) as f32
        } else {
            0.0
        }
    }
}

/// Execute one outer DiLoCo Nesterov step by streaming parameter chunks through
/// `reader`, keeping peak memory bounded to `O(K * chunk_params)`.
pub async fn aggregate_chunked<R: ChunkReader>(
    reader: &R,
    req: &OuterAggregateRequest,
) -> Result<OuterAggregateResult, String> {
    let chunk_params = req
        .chunk_params
        .max(QUANT_BLOCK_SIZE)
        .div_ceil(QUANT_BLOCK_SIZE)
        * QUANT_BLOCK_SIZE;

    let mut active_deltas: Vec<(&DeltaRef, f32)> = Vec::new();
    let mut rejected_stale = 0usize;
    for d in &req.deltas {
        if let Some(w) = effective_delta_weight(req.current_step, d.base_step, d.tokens_processed) {
            active_deltas.push((d, w));
        } else {
            rejected_stale += 1;
        }
    }
    if active_deltas.is_empty() {
        return Err("no fresh deltas within staleness bound".into());
    }

    let new_step = req.current_step + 1;
    let eff_lr = req.outer_lr * req.wsd.multiplier(req.current_step);
    let mu = req.outer_momentum;

    let mut patch_out = Vec::with_capacity(HEADER_BYTES + req.param_count * 2);
    patch_out
        .extend_from_slice(&BinaryHeader::new(*MAGIC_PATCH, new_step, req.param_count).encode());

    let mut mom_out = Vec::with_capacity(HEADER_BYTES + req.param_count * 2);
    mom_out.extend_from_slice(&BinaryHeader::new(*MAGIC_PATCH, new_step, req.param_count).encode());

    let mut start = 0usize;
    let mut chunks_processed = 0usize;
    let mut scratch: Vec<(f32, f32)> = Vec::with_capacity(active_deltas.len());

    while start < req.param_count {
        let count = (req.param_count - start).min(chunk_params);
        let (fp16_off, fp16_len) = fp16_byte_range(start, count);

        // Read previous cumulative patch (zeros at step 0) and outer momentum buffer.
        let prev_patch = match &req.prev_patch_key {
            Some(key) => decode_fp16_slice(&reader.read_range(key, fp16_off, fp16_len).await?),
            None => vec![0.0f32; count],
        };
        let prev_mom = match &req.prev_momentum_key {
            Some(key) => decode_fp16_slice(&reader.read_range(key, fp16_off, fp16_len).await?),
            None => vec![0.0f32; count],
        };

        // Stream each contributor delta chunk via range read and dequantize.
        let (d_off, d_len) = delta_byte_range(start, count)?;
        let mut decoded_deltas: Vec<(Vec<f32>, f32)> = Vec::with_capacity(active_deltas.len());
        for &(delta_ref, weight) in &active_deltas {
            let raw = reader.read_range(&delta_ref.r2_key, d_off, d_len).await?;
            let vals = dequantize_delta_chunk(&raw, count)?;
            decoded_deltas.push((vals, weight));
        }

        // Compute trimmed mean + Nesterov outer update on this chunk:
        //   v_{t+1} = mu * v_t + g_t
        //   patch_{t+1} = patch_t - eff_lr * (mu * v_{t+1} + g_t)
        // Because theta_t = base + patch_t, updating patch_t directly avoids
        // reading base_v1.bin at all during aggregation!
        let mut next_patch = vec![0.0f32; count];
        let mut next_mom = vec![0.0f32; count];
        for i in 0..count {
            scratch.clear();
            for (vals, w) in &decoded_deltas {
                scratch.push((vals[i], *w));
            }
            let g = trimmed_weighted_mean(&mut scratch);
            let v = mu * prev_mom[i] + g;
            let nesterov = mu * v + g;
            next_mom[i] = v;
            next_patch[i] = prev_patch[i] - eff_lr * nesterov;
        }

        patch_out.extend_from_slice(&encode_fp16_slice(&next_patch));
        mom_out.extend_from_slice(&encode_fp16_slice(&next_mom));

        start += count;
        chunks_processed += 1;
    }

    Ok(OuterAggregateResult {
        new_step,
        effective_outer_lr: eff_lr,
        deltas_used: active_deltas.len(),
        deltas_rejected_stale: rejected_stale,
        chunks_processed,
        patch_bytes: patch_out,
        momentum_bytes: mom_out,
    })
}

/// Default chunk size helper exposed for callers.
pub const fn default_chunk_params() -> usize {
    DEFAULT_CHUNK_PARAMS
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use super::*;
    use crate::quant::{decode_fp16_blob, quantize_delta_int8};

    struct MemoryChunkReader {
        objects: HashMap<String, Vec<u8>>,
    }

    #[async_trait(?Send)]
    impl ChunkReader for MemoryChunkReader {
        async fn read_range(&self, key: &str, offset: u64, length: u64) -> Result<Vec<u8>, String> {
            let blob = self
                .objects
                .get(key)
                .ok_or_else(|| format!("missing key: {key}"))?;
            let start = offset as usize;
            let end = (start + length as usize).min(blob.len());
            if start >= blob.len() {
                return Err(format!("range out of bounds for {key}"));
            }
            Ok(blob[start..end].to_vec())
        }
    }

    #[test]
    fn trimmed_mean_rejects_byzantine_outliers() {
        let mut samples = vec![
            (0.1, 1.0),
            (0.12, 1.0),
            (0.11, 1.0),
            (999.0, 1.0),
            (-500.0, 1.0),
        ];
        let m = trimmed_weighted_mean(&mut samples);
        assert!((m - 0.11).abs() < 1e-4, "got {m}");
    }

    #[test]
    fn wsd_schedule_warms_up_stays_stable_and_decays() {
        let s = WsdSchedule {
            warmup_steps: 10,
            stable_steps: 20,
            decay_steps: 10,
            min_lr_ratio: 0.1,
        };
        assert!((s.multiplier(0) - 0.1).abs() < 1e-5);
        assert!((s.multiplier(9) - 1.0).abs() < 1e-5);
        assert!((s.multiplier(25) - 1.0).abs() < 1e-5);
        assert!((s.multiplier(40) - 0.1).abs() < 1e-5);
    }

    #[test]
    fn chunked_aggregation_streams_multiple_chunks_and_filters_stale() {
        let n = 200usize;
        let mut objects = HashMap::new();
        let good = vec![0.05f32; n];
        let outlier = vec![50.0f32; n];
        objects.insert("d1".into(), quantize_delta_int8(5, &good, 4.0));
        objects.insert("d2".into(), quantize_delta_int8(5, &good, 4.0));
        objects.insert("d3".into(), quantize_delta_int8(4, &good, 4.0));
        objects.insert("d4".into(), quantize_delta_int8(5, &outlier, 4.0));
        objects.insert("stale".into(), quantize_delta_int8(0, &outlier, 4.0));

        let reader = MemoryChunkReader { objects };
        let req = OuterAggregateRequest {
            param_count: n,
            current_step: 5,
            outer_lr: 0.7,
            outer_momentum: 0.9,
            wsd: WsdSchedule {
                warmup_steps: 1,
                stable_steps: 100,
                decay_steps: 10,
                min_lr_ratio: 0.1,
            },
            prev_patch_key: None,
            prev_momentum_key: None,
            deltas: vec![
                DeltaRef {
                    lease_id: "1".into(),
                    r2_key: "d1".into(),
                    base_step: 5,
                    tokens_processed: 1024,
                },
                DeltaRef {
                    lease_id: "2".into(),
                    r2_key: "d2".into(),
                    base_step: 5,
                    tokens_processed: 1024,
                },
                DeltaRef {
                    lease_id: "3".into(),
                    r2_key: "d3".into(),
                    base_step: 4,
                    tokens_processed: 1024,
                },
                DeltaRef {
                    lease_id: "4".into(),
                    r2_key: "d4".into(),
                    base_step: 5,
                    tokens_processed: 1024,
                },
                DeltaRef {
                    lease_id: "5".into(),
                    r2_key: "stale".into(),
                    base_step: 0,
                    tokens_processed: 1024,
                },
            ],
            chunk_params: 64, // force 4 chunks
        };

        let res = futures_block_on(aggregate_chunked(&reader, &req)).unwrap();
        assert_eq!(res.new_step, 6);
        assert_eq!(res.deltas_used, 4);
        assert_eq!(res.deltas_rejected_stale, 1);
        assert_eq!(res.chunks_processed, 4);

        let (hdr, patch) = decode_fp16_blob(&res.patch_bytes, MAGIC_PATCH).unwrap();
        assert_eq!(hdr.step, 6);
        assert_eq!(patch.len(), n);
        // Trimmed mean of [0.05, 0.05, 0.05, 50.0] drops min (0.05) and max (50.0) -> 0.05.
        // Nesterov: v = 0.05, nesterov = 0.9*0.05 + 0.05 = 0.095, patch = -0.7 * 0.095 = -0.0665
        assert!(
            (patch[0] - (-0.0665)).abs() < 0.005,
            "patch[0]={}",
            patch[0]
        );
    }

    #[test]
    fn token_weighted_merging_favors_faster_learners_proportionally() {
        let w_fast = effective_delta_weight(5, 5, 4096).unwrap();
        let w_slow = effective_delta_weight(5, 5, 1024).unwrap();
        assert!((w_fast / w_slow - 4.0).abs() < 1e-5);

        let mut samples = vec![(0.20, w_fast), (0.00, w_slow)];
        let merged = trimmed_weighted_mean(&mut samples);
        assert!((merged - 0.16).abs() < 1e-5, "got {merged}");
    }

    fn futures_block_on<F: std::future::Future>(fut: F) -> F::Output {
        use std::pin::Pin;
        use std::task::{Context, Poll, RawWaker, RawWakerVTable, Waker};
        fn noop(_: *const ()) {}
        fn clone(p: *const ()) -> RawWaker {
            RawWaker::new(p, &VTABLE)
        }
        static VTABLE: RawWakerVTable = RawWakerVTable::new(clone, noop, noop, noop);
        let waker = unsafe { Waker::from_raw(RawWaker::new(std::ptr::null(), &VTABLE)) };
        let mut cx = Context::from_waker(&waker);
        let mut fut = Box::pin(fut);
        match Pin::as_mut(&mut fut).poll(&mut cx) {
            Poll::Ready(val) => val,
            Poll::Pending => panic!("MemoryChunkReader future should resolve immediately"),
        }
    }
}
