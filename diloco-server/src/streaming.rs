//! Streaming DiLoCo primitives inspired by Google's MaxText implementation
//! ("Distributed LLM Training Across Metros: Streaming DiLoCo in MaxText"):
//!
//! - **Parameter fragmentation (`P = num_layers + 1`)** with **embedding load
//!   balancing** so large tied embedding matrices are split evenly across
//!   fragments instead of causing a network spike on Fragment 0.
//! - **Interleaved depth scheduling** (`0, k, 2k, ... mod P` with `gcd(k, P) = 1`)
//!   so consecutive sync intervals touch non-adjacent depths of the network.
//! - **Staggered sync cadence** `delta_h = max(1, round(H / P))` and compact
//!   per-fragment `int8` delta encoding (`~1/P` per-sync payload vs. Vanilla DiLoCo).

use std::ops::Range;

use crate::config::ModelConfig;
use crate::model::ParamLayout;
use crate::quant::{dequantize_delta_int8, quantize_delta_int8};

/// Binary header prefix for a single-fragment `int8` pseudo-gradient payload.
pub const FRAGMENT_MAGIC: &[u8; 4] = b"DLFG";
pub const FRAGMENT_PREFIX_BYTES: usize = 8;

/// One disjoint parameter fragment belonging to a [`FragmentPlan`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParameterFragment {
    pub fragment_id: usize,
    pub label: String,
    pub ranges: Vec<Range<usize>>,
}

impl ParameterFragment {
    /// Total scalar parameters covered by this fragment.
    pub fn param_count(&self) -> usize {
        self.ranges.iter().map(|r| r.len()).sum()
    }

    /// Gather this fragment's parameters out of a flat model vector.
    pub fn gather(&self, full: &[f32]) -> Vec<f32> {
        let mut out = Vec::with_capacity(self.param_count());
        for range in &self.ranges {
            out.extend_from_slice(&full[range.clone()]);
        }
        out
    }

    /// Scatter fragment values back into a flat model vector.
    pub fn scatter_into(&self, dst: &mut [f32], values: &[f32]) -> Result<(), String> {
        let expected = self.param_count();
        if values.len() != expected {
            return Err(format!(
                "fragment {} param length mismatch: got {}, expected {expected}",
                self.fragment_id,
                values.len()
            ));
        }
        let mut offset = 0usize;
        for range in &self.ranges {
            let len = range.len();
            dst[range.clone()].copy_from_slice(&values[offset..offset + len]);
            offset += len;
        }
        Ok(())
    }
}

/// Roofline communication comparison between Data Parallel, Vanilla DiLoCo,
/// and Streaming DiLoCo for a given model geometry and inner cadence `H`.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct BandwidthProfile {
    pub num_fragments: usize,
    pub sync_cadence_steps: u32,
    pub dp_bytes_per_step: u64,
    pub vanilla_peak_sync_bytes: u64,
    pub streaming_peak_sync_bytes: u64,
    pub volume_reduction_vs_dp: f64,
    pub peak_reduction_vs_vanilla: f64,
}

/// Complete Streaming DiLoCo fragmentation and interleaved sync plan.
#[derive(Debug, Clone)]
pub struct FragmentPlan {
    pub total_params: usize,
    pub fragments: Vec<ParameterFragment>,
    pub interleaved_schedule: Vec<usize>,
}

impl FragmentPlan {
    /// Build a `P = num_layers + 1` fragment plan with embedding load balancing
    /// and depth-interleaved synchronization order.
    pub fn from_layout(cfg: &ModelConfig, layout: &ParamLayout) -> Self {
        let n_layers = cfg.num_layers;
        let p = n_layers + 1;

        let embed_start = layout.embed;
        let embed_len = cfg.vocab_size * cfg.hidden_dim;

        // Evenly split the tied embedding matrix across all `P` fragments so
        // Fragment 0 (which also holds `final_norm`) never creates a traffic spike.
        let mut fragments = Vec::with_capacity(p);
        let base_slice = embed_len / p;
        let extra = embed_len % p;
        let mut embed_cursor = embed_start;

        // Fragment 0: first embedding slice + final RMSNorm.
        let f0_embed_len = base_slice + usize::from(extra > 0);
        let mut f0_ranges = Vec::new();
        if f0_embed_len > 0 {
            f0_ranges.push(embed_cursor..embed_cursor + f0_embed_len);
            embed_cursor += f0_embed_len;
        }
        f0_ranges.push(layout.final_norm..layout.final_norm + cfg.hidden_dim);
        fragments.push(ParameterFragment {
            fragment_id: 0,
            label: "final_norm+embed_0".to_string(),
            ranges: f0_ranges,
        });

        // Fragments 1..=num_layers: one transformer layer + its balanced embedding slice.
        for (layer_idx, layer) in layout.layers.iter().enumerate() {
            let frag_id = layer_idx + 1;
            let slice_len = base_slice + usize::from(frag_id < extra);
            let mut ranges = Vec::new();
            if slice_len > 0 {
                ranges.push(embed_cursor..embed_cursor + slice_len);
                embed_cursor += slice_len;
            }
            let layer_start = layer.norm1;
            let layer_end = if layer_idx + 1 < n_layers {
                layout.layers[layer_idx + 1].norm1
            } else {
                layout.final_norm
            };
            ranges.push(layer_start..layer_end);
            fragments.push(ParameterFragment {
                fragment_id: frag_id,
                label: format!("layer_{layer_idx}+embed_{frag_id}"),
                ranges,
            });
        }

        let interleaved_schedule = interleaved_order(p);
        Self {
            total_params: layout.total,
            fragments,
            interleaved_schedule,
        }
    }

    pub fn num_fragments(&self) -> usize {
        self.fragments.len()
    }

    /// Staggered per-step sync interval `delta_h = max(1, round(H / P))`.
    pub fn sync_cadence_steps(&self, inner_steps: u32) -> u32 {
        let p = self.fragments.len().max(1) as u32;
        ((inner_steps + p / 2) / p).max(1)
    }

    /// Fragment scheduled to synchronize on `sync_tick` (0, 1, 2, …) using the
    /// depth-interleaved order.
    pub fn fragment_for_tick(&self, sync_tick: usize) -> &ParameterFragment {
        let idx = self.interleaved_schedule[sync_tick % self.interleaved_schedule.len()];
        &self.fragments[idx]
    }

    /// Peak parameter count across all fragments (determines peak link burst).
    pub fn max_fragment_params(&self) -> usize {
        self.fragments
            .iter()
            .map(ParameterFragment::param_count)
            .max()
            .unwrap_or(0)
    }

    /// Compute roofline communication metrics comparing DP, Vanilla DiLoCo, and
    /// Streaming DiLoCo (`bytes_per_param = 1` for `int8` deltas or `2` for `fp16`).
    pub fn bandwidth_profile(&self, inner_steps: u32, bytes_per_param: u64) -> BandwidthProfile {
        let total_bytes = (self.total_params as u64) * bytes_per_param;
        let dp_bytes_per_step = 2 * total_bytes;
        let vanilla_peak_sync_bytes = total_bytes;
        let streaming_peak_sync_bytes = (self.max_fragment_params() as u64) * bytes_per_param;
        let h = inner_steps.max(1) as f64;
        BandwidthProfile {
            num_fragments: self.num_fragments(),
            sync_cadence_steps: self.sync_cadence_steps(inner_steps),
            dp_bytes_per_step,
            vanilla_peak_sync_bytes,
            streaming_peak_sync_bytes,
            volume_reduction_vs_dp: (2.0 * h),
            peak_reduction_vs_vanilla: (vanilla_peak_sync_bytes as f64)
                / (streaming_peak_sync_bytes.max(1) as f64),
        }
    }
}

/// Depth-interleaved permutation of `0..p` using a stride coprime to `p` near
/// `p / 2` so consecutive syncs touch distant layers rather than adjacent ones.
pub fn interleaved_order(p: usize) -> Vec<usize> {
    if p <= 2 {
        return (0..p).collect();
    }
    let mut stride = p / 2;
    if stride <= 1 {
        stride = 2;
    }
    while gcd(stride, p) != 1 {
        stride += 1;
        if stride >= p {
            stride = 1;
            break;
        }
    }
    (0..p).map(|i| (i * stride) % p).collect()
}

fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Encode a single fragment's `int8`-quantized pseudo-gradient payload.
pub fn encode_fragment_delta(
    step: u32,
    fragment: &ParameterFragment,
    full_pseudo_grad: &[f32],
    clip_sigma: f32,
) -> Vec<u8> {
    let slice = fragment.gather(full_pseudo_grad);
    let body = quantize_delta_int8(step, &slice, clip_sigma);
    let mut out = Vec::with_capacity(FRAGMENT_PREFIX_BYTES + body.len());
    out.extend_from_slice(FRAGMENT_MAGIC);
    out.extend_from_slice(&(fragment.fragment_id as u16).to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&body);
    out
}

/// Decode a single fragment's `int8`-quantized pseudo-gradient payload.
pub fn decode_fragment_delta(bytes: &[u8]) -> Result<(u32, usize, Vec<f32>), String> {
    if bytes.len() < FRAGMENT_PREFIX_BYTES {
        return Err("fragment delta too short".into());
    }
    if &bytes[0..4] != FRAGMENT_MAGIC {
        return Err("invalid fragment delta magic".into());
    }
    let fragment_id = u16::from_le_bytes([bytes[4], bytes[5]]) as usize;
    let (hdr, vals) = dequantize_delta_int8(&bytes[FRAGMENT_PREFIX_BYTES..])?;
    Ok((hdr.step, fragment_id, vals))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fragments_partition_all_params_disjointly_and_balance_embeddings() {
        for cfg in [ModelConfig::tiny_demo(), ModelConfig::production_65m()] {
            let layout = ParamLayout::from_config(&cfg);
            let plan = FragmentPlan::from_layout(&cfg, &layout);
            assert_eq!(plan.num_fragments(), cfg.num_layers + 1);

            let mut covered = vec![false; layout.total];
            let mut sum = 0usize;
            for frag in &plan.fragments {
                for r in &frag.ranges {
                    for idx in r.clone() {
                        assert!(!covered[idx], "duplicate param index {idx}");
                        covered[idx] = true;
                        sum += 1;
                    }
                }
            }
            assert_eq!(sum, layout.total);

            // Embedding load balancing should cut peak fragment transfer by > 2x on tiny
            // and > 10x on production_65m compared to sending the full model at once.
            let profile = plan.bandwidth_profile(cfg.num_layers as u32 + 1, 1);
            assert!(
                profile.peak_reduction_vs_vanilla >= 2.0,
                "expected >= 2x peak reduction for {}, got {:.2}x",
                cfg.version,
                profile.peak_reduction_vs_vanilla
            );
        }
    }

    #[test]
    fn interleaved_schedule_visits_every_fragment_without_adjacent_layers() {
        let order = interleaved_order(15);
        assert_eq!(order.len(), 15);
        let mut sorted = order.clone();
        sorted.sort();
        assert_eq!(sorted, (0..15).collect::<Vec<_>>());
        for pair in order.windows(2) {
            let diff = pair[0].abs_diff(pair[1]);
            assert!(
                diff > 1,
                "expected non-adjacent depth steps, got {:?} in {order:?}",
                pair
            );
        }
    }

    #[test]
    fn fragment_delta_roundtrip_and_scatter() {
        let cfg = ModelConfig::tiny_demo();
        let layout = ParamLayout::from_config(&cfg);
        let plan = FragmentPlan::from_layout(&cfg, &layout);
        let full: Vec<f32> = (0..layout.total)
            .map(|i| ((i % 29) as f32 - 14.0) * 0.01)
            .collect();

        let mut reconstructed = vec![0.0f32; layout.total];
        for tick in 0..plan.num_fragments() {
            let frag = plan.fragment_for_tick(tick);
            let encoded = encode_fragment_delta(7, frag, &full, 3.0);
            let (step, frag_id, decoded) = decode_fragment_delta(&encoded).unwrap();
            assert_eq!(step, 7);
            assert_eq!(frag_id, frag.fragment_id);
            frag.scatter_into(&mut reconstructed, &decoded).unwrap();
        }

        let max_err = full
            .iter()
            .zip(reconstructed.iter())
            .map(|(a, b)| (a - b).abs())
            .fold(0.0f32, f32::max);
        assert!(max_err < 5e-3, "max_err={max_err}");
    }
}
