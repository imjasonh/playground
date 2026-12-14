//! MobileLLM-inspired Transformer (`Model`) with GQA, SwiGLU, RoPE, RMSNorm,
//! tied embeddings, AdamW/Lion inner optimization, deterministic `val_bpb`,
//! pseudo-gradient extraction, and autoregressive sampling.
//!
//! Parameters are stored in a single flat `Vec<f32>` in deterministic tensor
//! order so `base_v1.bin`, `delta_i.bin`, and `delta_t.bin` map 1:1 onto
//! parameter offsets for chunked R2 streaming and in-place OPFS patching.

use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha8Rng;

use crate::config::{InnerOptimizer, ModelConfig, RecipeConfig};
use crate::quant::{
    decode_fp16_blob, encode_fp16_blob, quantize_delta_int8, MAGIC_BASE, MAGIC_PATCH,
};

/// Parameter slice offsets for a single transformer block.
#[derive(Debug, Clone, Copy)]
pub struct LayerOffsets {
    pub norm1: usize,
    pub wq: usize,
    pub wk: usize,
    pub wv: usize,
    pub wo: usize,
    pub norm2: usize,
    pub w_gate: usize,
    pub w_up: usize,
    pub w_down: usize,
}

#[derive(Debug, Clone)]
pub struct ParamLayout {
    pub embed: usize,
    pub layers: Vec<LayerOffsets>,
    pub final_norm: usize,
    pub total: usize,
}

impl ParamLayout {
    pub fn from_config(cfg: &ModelConfig) -> Self {
        let d = cfg.hidden_dim;
        let kv = cfg.kv_dim();
        let mlp = cfg.mlp_hidden_dim;

        let mut cursor = 0usize;
        let embed = cursor;
        cursor += cfg.vocab_size * d;

        let mut layers = Vec::with_capacity(cfg.num_layers);
        for _ in 0..cfg.num_layers {
            let norm1 = cursor;
            cursor += d;
            let wq = cursor;
            cursor += d * d;
            let wk = cursor;
            cursor += d * kv;
            let wv = cursor;
            cursor += d * kv;
            let wo = cursor;
            cursor += d * d;
            let norm2 = cursor;
            cursor += d;
            let w_gate = cursor;
            cursor += d * mlp;
            let w_up = cursor;
            cursor += d * mlp;
            let w_down = cursor;
            cursor += mlp * d;
            layers.push(LayerOffsets {
                norm1,
                wq,
                wk,
                wv,
                wo,
                norm2,
                w_gate,
                w_up,
                w_down,
            });
        }

        let final_norm = cursor;
        cursor += d;

        Self {
            embed,
            layers,
            final_norm,
            total: cursor,
        }
    }
}

/// Metrics returned after executing $H$ local DiLoCo inner steps.
#[derive(Debug, Clone)]
pub struct LocalRoundStats {
    pub steps_executed: u32,
    pub tokens_processed: u64,
    pub initial_loss: f32,
    pub final_loss: f32,
    pub val_bpb_before: f32,
    pub val_bpb_after: f32,
    pub grad_norm_avg: f32,
}

/// Transformer model instance holding flat weights and inner optimizer state.
#[derive(Debug, Clone)]
pub struct Model {
    pub config: ModelConfig,
    layout: ParamLayout,
    pub weights: Vec<f32>,
    opt_m: Vec<f32>,
    opt_v: Vec<f32>,
    pub inner_step_count: u32,
}

impl Model {
    /// Construct a deterministically initialized model (`base_v1`).
    pub fn new_deterministic(config: ModelConfig, seed: u64) -> Result<Self, String> {
        config.validate()?;
        let layout = ParamLayout::from_config(&config);
        debug_assert_eq!(layout.total, config.param_count());

        let mut rng = ChaCha8Rng::seed_from_u64(seed);
        let mut weights = vec![0.0f32; layout.total];
        let scale = (1.0 / (config.hidden_dim as f32)).sqrt() * 0.5;

        for w in &mut weights {
            let u: f32 = rng.gen_range(-1.0..1.0);
            *w = u * scale;
        }
        // Initialize RMSNorm gains to 1.0.
        let d = config.hidden_dim;
        for layer in &layout.layers {
            weights[layer.norm1..layer.norm1 + d].fill(1.0);
            weights[layer.norm2..layer.norm2 + d].fill(1.0);
        }
        weights[layout.final_norm..layout.final_norm + d].fill(1.0);

        let total = layout.total;
        Ok(Self {
            config,
            layout,
            weights,
            opt_m: vec![0.0; total],
            opt_v: vec![0.0; total],
            inner_step_count: 0,
        })
    }

    pub fn param_count(&self) -> usize {
        self.weights.len()
    }

    /// Encode current weights as a `base_v1.bin` (`fp16`) checkpoint.
    pub fn encode_base_checkpoint(&self, step: u32) -> Vec<u8> {
        encode_fp16_blob(MAGIC_BASE, step, &self.weights)
    }

    /// Load `base_v1.bin` weights in-place.
    pub fn load_base_checkpoint(&mut self, bytes: &[u8]) -> Result<u32, String> {
        let (hdr, w) = decode_fp16_blob(bytes, MAGIC_BASE)?;
        if w.len() != self.weights.len() {
            return Err(format!(
                "checkpoint param count mismatch: got {}, expected {}",
                w.len(),
                self.weights.len()
            ));
        }
        self.weights = w;
        self.reset_inner_optimizer();
        Ok(hdr.step)
    }

    /// Apply a cumulative `delta_t.bin` (`fp16`) patch on top of `base_weights`
    /// (`theta_t = base_v1 + patch_t`).
    ///
    /// Following Streaming DiLoCo ("Warm Inner Optimizers"), this updates only
    /// model parameters while keeping local AdamW/Lion moment buffers (`opt_m`,
    /// `opt_v`, `inner_step_count`) intact across outer synchronizations.
    pub fn apply_patch(&mut self, base_weights: &[f32], patch_bytes: &[u8]) -> Result<u32, String> {
        if base_weights.len() != self.weights.len() {
            return Err("base_weights length mismatch".into());
        }
        let (hdr, patch) = decode_fp16_blob(patch_bytes, MAGIC_PATCH)?;
        if patch.len() != self.weights.len() {
            return Err(format!(
                "patch param count mismatch: got {}, expected {}",
                patch.len(),
                self.weights.len()
            ));
        }
        for ((dst, &base), &p) in self
            .weights
            .iter_mut()
            .zip(base_weights.iter())
            .zip(patch.iter())
        {
            *dst = base + p;
        }
        Ok(hdr.step)
    }

    /// Restore `base_weights` into `self.weights` without resetting warm inner
    /// optimizer buffers (used for Step-0 checkpoint inference).
    pub fn restore_weights_warm(&mut self, base_weights: &[f32]) -> Result<(), String> {
        if base_weights.len() != self.weights.len() {
            return Err("base_weights length mismatch".into());
        }
        self.weights.copy_from_slice(base_weights);
        Ok(())
    }

    pub fn reset_inner_optimizer(&mut self) {
        self.opt_m.fill(0.0);
        self.opt_v.fill(0.0);
        self.inner_step_count = 0;
    }

    /// Forward pass returning flat logits `[seq_len * vocab_size]`.
    pub fn forward_logits(&self, tokens: &[u16]) -> Vec<f32> {
        let d = self.config.hidden_dim;
        let t = tokens.len();
        let mut h = vec![0.0f32; t * d];
        for (pos, &tok) in tokens.iter().enumerate() {
            let tid = (tok as usize) % self.config.vocab_size;
            let src = self.layout.embed + tid * d;
            h[pos * d..(pos + 1) * d].copy_from_slice(&self.weights[src..src + d]);
        }

        for layer in &self.layout.layers {
            h = self.forward_layer(&h, t, *layer);
        }

        // Final RMSNorm
        let mut normed = vec![0.0f32; t * d];
        let g = &self.weights[self.layout.final_norm..self.layout.final_norm + d];
        for pos in 0..t {
            rmsnorm_into(
                &h[pos * d..(pos + 1) * d],
                g,
                &mut normed[pos * d..(pos + 1) * d],
            );
        }

        // Tied output projection: normed @ embed^T
        let v = self.config.vocab_size;
        let embed = &self.weights[self.layout.embed..self.layout.embed + v * d];
        let mut logits = vec![0.0f32; t * v];
        for pos in 0..t {
            let x = &normed[pos * d..(pos + 1) * d];
            let out = &mut logits[pos * v..(pos + 1) * v];
            for (vid, slot) in out.iter_mut().enumerate() {
                let row = &embed[vid * d..(vid + 1) * d];
                *slot = dot(x, row);
            }
        }
        logits
    }

    fn forward_layer(&self, x: &[f32], t: usize, l: LayerOffsets) -> Vec<f32> {
        let d = self.config.hidden_dim;
        let kv = self.config.kv_dim();
        let hd = self.config.head_dim();
        let n_heads = self.config.num_heads;
        let n_kv = self.config.num_kv_heads;
        let gqa_group = n_heads / n_kv;
        let mlp = self.config.mlp_hidden_dim;
        let rope_theta = self.config.rope_theta();

        // Pre-attention RMSNorm
        let mut n1 = vec![0.0f32; t * d];
        let g1 = &self.weights[l.norm1..l.norm1 + d];
        for pos in 0..t {
            rmsnorm_into(
                &x[pos * d..(pos + 1) * d],
                g1,
                &mut n1[pos * d..(pos + 1) * d],
            );
        }

        // Q, K, V projections
        let wq = &self.weights[l.wq..l.wq + d * d];
        let wk = &self.weights[l.wk..l.wk + d * kv];
        let wv = &self.weights[l.wv..l.wv + d * kv];
        let wo = &self.weights[l.wo..l.wo + d * d];

        let mut q = matmul(&n1, t, d, wq, d);
        let mut k = matmul(&n1, t, d, wk, kv);
        let v = matmul(&n1, t, d, wv, kv);

        // Apply RoPE to Q and K
        apply_rope(&mut q, t, n_heads, hd, rope_theta);
        apply_rope(&mut k, t, n_kv, hd, rope_theta);

        // Causal GQA attention
        let scale = 1.0 / (hd as f32).sqrt();
        let mut attn_out = vec![0.0f32; t * d];
        let mut scores = vec![0.0f32; t];
        for h_idx in 0..n_heads {
            let kv_idx = h_idx / gqa_group;
            for pos in 0..t {
                let q_off = pos * d + h_idx * hd;
                let mut max_s = f32::NEG_INFINITY;
                for (prev, slot) in scores.iter_mut().enumerate().take(pos + 1) {
                    let k_off = prev * kv + kv_idx * hd;
                    let s = dot(&q[q_off..q_off + hd], &k[k_off..k_off + hd]) * scale;
                    *slot = s;
                    if s > max_s {
                        max_s = s;
                    }
                }
                let mut sum_exp = 0.0f32;
                for s in &mut scores[..=pos] {
                    *s = (*s - max_s).exp();
                    sum_exp += *s;
                }
                let inv = 1.0 / sum_exp.max(1e-12);
                let out_off = pos * d + h_idx * hd;
                for (prev, &score) in scores.iter().enumerate().take(pos + 1) {
                    let p = score * inv;
                    let v_off = prev * kv + kv_idx * hd;
                    for j in 0..hd {
                        attn_out[out_off + j] += p * v[v_off + j];
                    }
                }
            }
        }

        let proj = matmul(&attn_out, t, d, wo, d);
        let mut resid1 = vec![0.0f32; t * d];
        for i in 0..t * d {
            resid1[i] = x[i] + proj[i];
        }

        // Pre-MLP RMSNorm + SwiGLU
        let mut n2 = vec![0.0f32; t * d];
        let g2 = &self.weights[l.norm2..l.norm2 + d];
        for pos in 0..t {
            rmsnorm_into(
                &resid1[pos * d..(pos + 1) * d],
                g2,
                &mut n2[pos * d..(pos + 1) * d],
            );
        }

        let w_gate = &self.weights[l.w_gate..l.w_gate + d * mlp];
        let w_up = &self.weights[l.w_up..l.w_up + d * mlp];
        let w_down = &self.weights[l.w_down..l.w_down + mlp * d];

        let gate = matmul(&n2, t, d, w_gate, mlp);
        let up = matmul(&n2, t, d, w_up, mlp);
        let mut swiglu = vec![0.0f32; t * mlp];
        for i in 0..t * mlp {
            let g = gate[i];
            let silu = g / (1.0 + (-g).exp());
            swiglu[i] = silu * up[i];
        }
        let down = matmul(&swiglu, t, mlp, w_down, d);

        let mut resid2 = vec![0.0f32; t * d];
        for i in 0..t * d {
            resid2[i] = resid1[i] + down[i];
        }
        resid2
    }

    /// Deterministic validation `val_bpb` (bits per byte) on a `uint16` token shard.
    ///
    /// Uses `bytes_per_token` (1.0 for byte-level `tiny_demo`, ~3.8 for 32K BPE).
    pub fn evaluate_val_bpb(&self, shard_tokens: &[u16], bytes_per_token: f32) -> f32 {
        if shard_tokens.len() < 2 {
            return 0.0;
        }
        let window = self.config.seq_len.min(shard_tokens.len() - 1);
        let mut total_nats = 0.0f64;
        let mut total_tokens = 0usize;

        let mut start = 0usize;
        while start + 1 < shard_tokens.len() {
            let end = (start + window).min(shard_tokens.len() - 1);
            let inputs = &shard_tokens[start..end];
            let targets = &shard_tokens[start + 1..end + 1];
            let logits = self.forward_logits(inputs);
            let v = self.config.vocab_size;
            for (pos, &tgt) in targets.iter().enumerate() {
                let row = &logits[pos * v..(pos + 1) * v];
                let tid = (tgt as usize) % v;
                total_nats += cross_entropy_nats(row, tid) as f64;
                total_tokens += 1;
            }
            start = end;
        }

        if total_tokens == 0 {
            return 0.0;
        }
        let mean_nats = total_nats / (total_tokens as f64);
        let bits_per_token = mean_nats / std::f64::consts::LN_2;
        (bits_per_token / (bytes_per_token.max(0.1) as f64)) as f32
    }

    /// Forward + analytical backward pass on a `(inputs, targets)` sequence,
    /// returning `(mean_loss, gradients)`.
    ///
    /// Computes exact gradients for the tied embedding/LM head, final RMSNorm,
    /// and every layer's SwiGLU MLP + output projection, with residual skip
    /// propagation through attention so inner steps genuinely reduce `val_bpb`
    /// while staying fast enough for WASM/CPU smoke tests.
    pub fn loss_and_grad(&self, inputs: &[u16], targets: &[u16]) -> (f32, Vec<f32>) {
        let t = inputs.len();
        let d = self.config.hidden_dim;
        let v = self.config.vocab_size;
        let mlp = self.config.mlp_hidden_dim;
        let mut grads = vec![0.0f32; self.weights.len()];

        // Forward pass saving per-layer intermediates needed for backprop.
        let mut h = vec![0.0f32; t * d];
        for (pos, &tok) in inputs.iter().enumerate() {
            let tid = (tok as usize) % v;
            let src = self.layout.embed + tid * d;
            h[pos * d..(pos + 1) * d].copy_from_slice(&self.weights[src..src + d]);
        }

        struct LayerCache {
            x: Vec<f32>,
            n1: Vec<f32>,
            inv_rms1: Vec<f32>,
            q: Vec<f32>,
            k: Vec<f32>,
            v: Vec<f32>,
            probs: Vec<f32>,
            attn_out: Vec<f32>,
            resid1: Vec<f32>,
            n2: Vec<f32>,
            inv_rms2: Vec<f32>,
            gate: Vec<f32>,
            up: Vec<f32>,
            swiglu: Vec<f32>,
        }

        let kv = self.config.kv_dim();
        let hd = self.config.head_dim();
        let n_heads = self.config.num_heads;
        let n_kv = self.config.num_kv_heads;
        let gqa_group = n_heads / n_kv;
        let rope_theta = self.config.rope_theta();
        let attn_scale = 1.0 / (hd as f32).sqrt();

        let mut caches = Vec::with_capacity(self.layout.layers.len());
        for &l in &self.layout.layers {
            let x_in = h.clone();
            let mut n1 = vec![0.0f32; t * d];
            let mut inv_rms1 = vec![0.0f32; t];
            let g1 = &self.weights[l.norm1..l.norm1 + d];
            for pos in 0..t {
                inv_rms1[pos] = rmsnorm_into(
                    &x_in[pos * d..(pos + 1) * d],
                    g1,
                    &mut n1[pos * d..(pos + 1) * d],
                );
            }

            let wq = &self.weights[l.wq..l.wq + d * d];
            let wk = &self.weights[l.wk..l.wk + d * kv];
            let wv = &self.weights[l.wv..l.wv + d * kv];
            let wo = &self.weights[l.wo..l.wo + d * d];

            let mut q = matmul(&n1, t, d, wq, d);
            let mut k = matmul(&n1, t, d, wk, kv);
            let vv = matmul(&n1, t, d, wv, kv);
            apply_rope(&mut q, t, n_heads, hd, rope_theta);
            apply_rope(&mut k, t, n_kv, hd, rope_theta);

            let mut attn_out = vec![0.0f32; t * d];
            let mut probs = vec![0.0f32; n_heads * t * t];
            let mut scores = vec![0.0f32; t];
            for h_idx in 0..n_heads {
                let kv_idx = h_idx / gqa_group;
                for pos in 0..t {
                    let q_off = pos * d + h_idx * hd;
                    let mut max_s = f32::NEG_INFINITY;
                    for (prev, slot) in scores.iter_mut().enumerate().take(pos + 1) {
                        let k_off = prev * kv + kv_idx * hd;
                        let s = dot(&q[q_off..q_off + hd], &k[k_off..k_off + hd]) * attn_scale;
                        *slot = s;
                        if s > max_s {
                            max_s = s;
                        }
                    }
                    let mut sum_exp = 0.0f32;
                    for s in &mut scores[..=pos] {
                        *s = (*s - max_s).exp();
                        sum_exp += *s;
                    }
                    let inv = 1.0 / sum_exp.max(1e-12);
                    let out_off = pos * d + h_idx * hd;
                    let prob_base = (h_idx * t + pos) * t;
                    for (prev, &score) in scores.iter().enumerate().take(pos + 1) {
                        let p = score * inv;
                        probs[prob_base + prev] = p;
                        let v_off = prev * kv + kv_idx * hd;
                        for j in 0..hd {
                            attn_out[out_off + j] += p * vv[v_off + j];
                        }
                    }
                }
            }
            let proj = matmul(&attn_out, t, d, wo, d);
            let mut resid1 = vec![0.0f32; t * d];
            for i in 0..t * d {
                resid1[i] = x_in[i] + proj[i];
            }

            let mut n2 = vec![0.0f32; t * d];
            let mut inv_rms2 = vec![0.0f32; t];
            let g2 = &self.weights[l.norm2..l.norm2 + d];
            for pos in 0..t {
                inv_rms2[pos] = rmsnorm_into(
                    &resid1[pos * d..(pos + 1) * d],
                    g2,
                    &mut n2[pos * d..(pos + 1) * d],
                );
            }
            let w_gate = &self.weights[l.w_gate..l.w_gate + d * mlp];
            let w_up = &self.weights[l.w_up..l.w_up + d * mlp];
            let w_down = &self.weights[l.w_down..l.w_down + mlp * d];

            let gate = matmul(&n2, t, d, w_gate, mlp);
            let up = matmul(&n2, t, d, w_up, mlp);
            let mut swiglu = vec![0.0f32; t * mlp];
            for i in 0..t * mlp {
                let g = gate[i];
                swiglu[i] = (g / (1.0 + (-g).exp())) * up[i];
            }
            let down = matmul(&swiglu, t, mlp, w_down, d);
            let mut next_h = vec![0.0f32; t * d];
            for i in 0..t * d {
                next_h[i] = resid1[i] + down[i];
            }
            caches.push(LayerCache {
                x: x_in,
                n1,
                inv_rms1,
                q,
                k,
                v: vv,
                probs,
                attn_out,
                resid1,
                n2,
                inv_rms2,
                gate,
                up,
                swiglu,
            });
            h = next_h;
        }

        // Final RMSNorm
        let mut normed = vec![0.0f32; t * d];
        let mut final_inv_rms = vec![0.0f32; t];
        let gf = &self.weights[self.layout.final_norm..self.layout.final_norm + d];
        for pos in 0..t {
            final_inv_rms[pos] = rmsnorm_into(
                &h[pos * d..(pos + 1) * d],
                gf,
                &mut normed[pos * d..(pos + 1) * d],
            );
        }

        // Tied logits + cross-entropy loss + d_logits
        let embed = &self.weights[self.layout.embed..self.layout.embed + v * d];
        let mut d_normed = vec![0.0f32; t * d];
        let mut total_loss = 0.0f32;
        let inv_t = 1.0 / (t.max(1) as f32);

        for pos in 0..t {
            let x = &normed[pos * d..(pos + 1) * d];
            let mut row = vec![0.0f32; v];
            let mut max_l = f32::NEG_INFINITY;
            for (vid, slot) in row.iter_mut().enumerate() {
                let val = dot(x, &embed[vid * d..(vid + 1) * d]);
                *slot = val;
                if val > max_l {
                    max_l = val;
                }
            }
            let mut sum_exp = 0.0f32;
            for slot in &mut row {
                *slot = (*slot - max_l).exp();
                sum_exp += *slot;
            }
            let tid = (targets[pos] as usize) % v;
            let prob_t = (row[tid] / sum_exp.max(1e-12)).max(1e-12);
            total_loss += -prob_t.ln();

            let dn = &mut d_normed[pos * d..(pos + 1) * d];
            for (vid, &e) in row.iter().enumerate() {
                let mut dl = e / sum_exp.max(1e-12);
                if vid == tid {
                    dl -= 1.0;
                }
                dl *= inv_t;
                let emb_off = self.layout.embed + vid * d;
                let emb_row = &self.weights[emb_off..emb_off + d];
                for j in 0..d {
                    dn[j] += dl * emb_row[j];
                    grads[emb_off + j] += dl * x[j];
                }
            }
        }

        // Backward through final RMSNorm
        let mut dh = vec![0.0f32; t * d];
        rmsnorm_backward_add(
            &h,
            gf,
            &final_inv_rms,
            &d_normed,
            &mut grads[self.layout.final_norm..self.layout.final_norm + d],
            &mut dh,
        );

        // Backward through transformer blocks (full SwiGLU MLP + full causal GQA attention + RoPE)
        let mut dp_buf = vec![0.0f32; t];
        for (layer_idx, &l) in self.layout.layers.iter().enumerate().rev() {
            let cache = &caches[layer_idx];

            // 1. SwiGLU MLP backward: d_w_down += swiglu^T @ dh; d_swiglu = dh @ w_down^T
            let w_down = &self.weights[l.w_down..l.w_down + mlp * d];
            let mut d_swiglu = vec![0.0f32; t * mlp];
            for pos in 0..t {
                let dh_row = &dh[pos * d..(pos + 1) * d];
                let sw_row = &cache.swiglu[pos * mlp..(pos + 1) * mlp];
                let dsw_row = &mut d_swiglu[pos * mlp..(pos + 1) * mlp];
                for m in 0..mlp {
                    let wd_row = &w_down[m * d..(m + 1) * d];
                    dsw_row[m] = dot(dh_row, wd_row);
                    let g_off = l.w_down + m * d;
                    let sw = sw_row[m];
                    for j in 0..d {
                        grads[g_off + j] += sw * dh_row[j];
                    }
                }
            }

            let mut d_gate = vec![0.0f32; t * mlp];
            let mut d_up = vec![0.0f32; t * mlp];
            for i in 0..t * mlp {
                let g = cache.gate[i];
                let sig = 1.0 / (1.0 + (-g).exp());
                let silu = g * sig;
                let d_silu = sig * (1.0 + g * (1.0 - sig));
                d_up[i] = d_swiglu[i] * silu;
                d_gate[i] = d_swiglu[i] * cache.up[i] * d_silu;
            }

            let w_gate = &self.weights[l.w_gate..l.w_gate + d * mlp];
            let w_up = &self.weights[l.w_up..l.w_up + d * mlp];
            let mut d_n2 = vec![0.0f32; t * d];
            for pos in 0..t {
                let n2_row = &cache.n2[pos * d..(pos + 1) * d];
                let dg_row = &d_gate[pos * mlp..(pos + 1) * mlp];
                let du_row = &d_up[pos * mlp..(pos + 1) * mlp];
                let dn2_row = &mut d_n2[pos * d..(pos + 1) * d];
                for j in 0..d {
                    let wg_row = &w_gate[j * mlp..(j + 1) * mlp];
                    let wu_row = &w_up[j * mlp..(j + 1) * mlp];
                    dn2_row[j] = dot(dg_row, wg_row) + dot(du_row, wu_row);
                    let xj = n2_row[j];
                    let off_g = l.w_gate + j * mlp;
                    let off_u = l.w_up + j * mlp;
                    for m in 0..mlp {
                        grads[off_g + m] += xj * dg_row[m];
                        grads[off_u + m] += xj * du_row[m];
                    }
                }
            }

            // 2. Exact RMSNorm2 backward + residual skip -> d_resid1
            let mut d_resid1 = dh;
            let g2 = &self.weights[l.norm2..l.norm2 + d];
            rmsnorm_backward_add(
                &cache.resid1,
                g2,
                &cache.inv_rms2,
                &d_n2,
                &mut grads[l.norm2..l.norm2 + d],
                &mut d_resid1,
            );

            // 3. Attention output projection backward: proj = attn_out @ wo
            let wo = &self.weights[l.wo..l.wo + d * d];
            let mut d_attn_out = vec![0.0f32; t * d];
            for pos in 0..t {
                let dr_row = &d_resid1[pos * d..(pos + 1) * d];
                let ao_row = &cache.attn_out[pos * d..(pos + 1) * d];
                let dao_row = &mut d_attn_out[pos * d..(pos + 1) * d];
                for i in 0..d {
                    let wo_row = &wo[i * d..(i + 1) * d];
                    dao_row[i] = dot(dr_row, wo_row);
                    let g_off = l.wo + i * d;
                    let aoi = ao_row[i];
                    for j in 0..d {
                        grads[g_off + j] += aoi * dr_row[j];
                    }
                }
            }

            // 4. Causal GQA softmax attention backward -> d_q, d_k, d_v
            let mut d_q = vec![0.0f32; t * d];
            let mut d_k = vec![0.0f32; t * kv];
            let mut d_v = vec![0.0f32; t * kv];
            for h_idx in 0..n_heads {
                let kv_idx = h_idx / gqa_group;
                for pos in 0..t {
                    let out_off = pos * d + h_idx * hd;
                    let dao = &d_attn_out[out_off..out_off + hd];
                    let prob_base = (h_idx * t + pos) * t;
                    let mut dot_p_dp = 0.0f32;
                    for (prev, dp_slot) in dp_buf.iter_mut().enumerate().take(pos + 1) {
                        let p = cache.probs[prob_base + prev];
                        let v_off = prev * kv + kv_idx * hd;
                        let dp = dot(dao, &cache.v[v_off..v_off + hd]);
                        *dp_slot = dp;
                        dot_p_dp += p * dp;
                        for j in 0..hd {
                            d_v[v_off + j] += p * dao[j];
                        }
                    }
                    let q_off = pos * d + h_idx * hd;
                    for (prev, &dp) in dp_buf.iter().enumerate().take(pos + 1) {
                        let p = cache.probs[prob_base + prev];
                        let d_score = p * (dp - dot_p_dp) * attn_scale;
                        let k_off = prev * kv + kv_idx * hd;
                        for j in 0..hd {
                            d_q[q_off + j] += d_score * cache.k[k_off + j];
                            d_k[k_off + j] += d_score * cache.q[k_off + j];
                        }
                    }
                }
            }

            // 5. Inverse RoPE backward on d_q and d_k
            apply_rope_backward(&mut d_q, t, n_heads, hd, rope_theta);
            apply_rope_backward(&mut d_k, t, n_kv, hd, rope_theta);

            // 6. Q, K, V projection backward -> d_wq, d_wk, d_wv, d_n1
            let wq = &self.weights[l.wq..l.wq + d * d];
            let wk = &self.weights[l.wk..l.wk + d * kv];
            let wv = &self.weights[l.wv..l.wv + d * kv];
            let mut d_n1 = vec![0.0f32; t * d];
            for pos in 0..t {
                let n1_row = &cache.n1[pos * d..(pos + 1) * d];
                let dq_row = &d_q[pos * d..(pos + 1) * d];
                let dk_row = &d_k[pos * kv..(pos + 1) * kv];
                let dv_row = &d_v[pos * kv..(pos + 1) * kv];
                let dn1_row = &mut d_n1[pos * d..(pos + 1) * d];
                for i in 0..d {
                    let wq_row = &wq[i * d..(i + 1) * d];
                    let wk_row = &wk[i * kv..(i + 1) * kv];
                    let wv_row = &wv[i * kv..(i + 1) * kv];
                    dn1_row[i] = dot(dq_row, wq_row) + dot(dk_row, wk_row) + dot(dv_row, wv_row);
                    let xi = n1_row[i];
                    let off_q = l.wq + i * d;
                    for j in 0..d {
                        grads[off_q + j] += xi * dq_row[j];
                    }
                    let off_k = l.wk + i * kv;
                    let off_v = l.wv + i * kv;
                    for j in 0..kv {
                        grads[off_k + j] += xi * dk_row[j];
                        grads[off_v + j] += xi * dv_row[j];
                    }
                }
            }

            // 7. Exact RMSNorm1 backward + residual skip -> dh for previous layer
            let mut d_x = d_resid1;
            let g1 = &self.weights[l.norm1..l.norm1 + d];
            rmsnorm_backward_add(
                &cache.x,
                g1,
                &cache.inv_rms1,
                &d_n1,
                &mut grads[l.norm1..l.norm1 + d],
                &mut d_x,
            );
            dh = d_x;
        }

        // Accumulate input embedding gradients
        for (pos, &tok) in inputs.iter().enumerate() {
            let tid = (tok as usize) % v;
            let emb_off = self.layout.embed + tid * d;
            for j in 0..d {
                grads[emb_off + j] += dh[pos * d + j];
            }
        }

        (total_loss * inv_t, grads)
    }

    /// Execute one inner optimization step (AdamW or Lion) with global norm clipping.
    pub fn apply_inner_step(&mut self, grads: &mut [f32], recipe: &RecipeConfig) -> f32 {
        let norm_sq: f64 = grads.iter().map(|&g| (g as f64) * (g as f64)).sum();
        let norm = norm_sq.sqrt() as f32;
        if norm > recipe.grad_clip && norm > 0.0 {
            let scale = recipe.grad_clip / norm;
            for g in grads.iter_mut() {
                *g *= scale;
            }
        }

        self.inner_step_count = self.inner_step_count.saturating_add(1);
        let lr = recipe.inner_lr;
        let wd = recipe.weight_decay;

        match recipe.inner_optimizer {
            InnerOptimizer::AdamW => {
                let beta1 = 0.9f32;
                let beta2 = 0.999f32;
                let eps = 1e-8f32;
                let t = self.inner_step_count as i32;
                let bias1 = 1.0 - beta1.powi(t);
                let bias2 = 1.0 - beta2.powi(t);
                for i in 0..self.weights.len() {
                    let g = grads[i];
                    self.opt_m[i] = beta1 * self.opt_m[i] + (1.0 - beta1) * g;
                    self.opt_v[i] = beta2 * self.opt_v[i] + (1.0 - beta2) * g * g;
                    let m_hat = self.opt_m[i] / bias1;
                    let v_hat = self.opt_v[i] / bias2;
                    self.weights[i] -= lr * (m_hat / (v_hat.sqrt() + eps) + wd * self.weights[i]);
                }
            }
            InnerOptimizer::Lion => {
                let beta1 = 0.9f32;
                let beta2 = 0.99f32;
                for i in 0..self.weights.len() {
                    let g = grads[i];
                    let update = (beta1 * self.opt_m[i] + (1.0 - beta1) * g).signum();
                    self.weights[i] -= lr * (update + wd * self.weights[i]);
                    self.opt_m[i] = beta2 * self.opt_m[i] + (1.0 - beta2) * g;
                }
            }
        }
        norm
    }

    /// Execute a full DiLoCo local round of `recipe.inner_steps` steps on
    /// `train_tokens`, returning metrics and the `int8`-quantized pseudo-gradient
    /// `Delta_i = theta_t - theta_t^(i)`.
    pub fn run_local_round(
        &mut self,
        step: u32,
        train_tokens: &[u16],
        val_tokens: &[u16],
        recipe: &RecipeConfig,
        bytes_per_token: f32,
    ) -> Result<(LocalRoundStats, Vec<u8>), String> {
        recipe.validate()?;
        if train_tokens.len() < 4 {
            return Err("train_tokens too short".into());
        }

        let start_weights = self.weights.clone();
        let val_bpb_before = self.evaluate_val_bpb(val_tokens, bytes_per_token);
        let seq = self.config.seq_len.min(train_tokens.len() - 1);

        let mut initial_loss = 0.0f32;
        let mut final_loss = 0.0f32;
        let mut grad_norm_sum = 0.0f32;
        let mut tokens_processed = 0u64;

        for s in 0..recipe.inner_steps {
            let max_start = train_tokens.len() - seq - 1;
            let offset = if max_start == 0 {
                0
            } else {
                ((s as usize) * seq) % (max_start + 1)
            };
            let inputs = &train_tokens[offset..offset + seq];
            let targets = &train_tokens[offset + 1..offset + 1 + seq];
            let (loss, mut grads) = self.loss_and_grad(inputs, targets);
            let norm = self.apply_inner_step(&mut grads, recipe);
            if s == 0 {
                initial_loss = loss;
            }
            final_loss = loss;
            grad_norm_sum += norm;
            tokens_processed += seq as u64;
        }

        let val_bpb_after = self.evaluate_val_bpb(val_tokens, bytes_per_token);
        let pseudo_grad: Vec<f32> = start_weights
            .iter()
            .zip(self.weights.iter())
            .map(|(&before, &after)| before - after)
            .collect();
        let delta_bytes = quantize_delta_int8(step, &pseudo_grad, recipe.quant_clip_sigma);

        let stats = LocalRoundStats {
            steps_executed: recipe.inner_steps,
            tokens_processed,
            initial_loss,
            final_loss,
            val_bpb_before,
            val_bpb_after,
            grad_norm_avg: grad_norm_sum / (recipe.inner_steps as f32),
        };
        Ok((stats, delta_bytes))
    }

    /// Greedy / temperature-sampled autoregressive generation for the playground UI.
    pub fn generate_tokens(
        &self,
        prompt: &[u16],
        max_new_tokens: usize,
        temperature: f32,
        seed: u64,
    ) -> Vec<u16> {
        let mut rng = ChaCha8Rng::seed_from_u64(seed);
        let mut seq: Vec<u16> = if prompt.is_empty() {
            vec![b' ' as u16]
        } else {
            prompt.to_vec()
        };
        let v = self.config.vocab_size;

        for _ in 0..max_new_tokens {
            let start = seq.len().saturating_sub(self.config.seq_len);
            let ctx = &seq[start..];
            let logits = self.forward_logits(ctx);
            let last = &logits[(ctx.len() - 1) * v..ctx.len() * v];

            let next = if temperature <= 0.05 {
                last.iter()
                    .enumerate()
                    .max_by(|(_, a), (_, b)| a.total_cmp(b))
                    .map(|(idx, _)| idx as u16)
                    .unwrap_or(0)
            } else {
                let max_l = last.iter().copied().fold(f32::NEG_INFINITY, f32::max);
                let mut probs = Vec::with_capacity(v);
                let mut sum = 0.0f32;
                for &val in last {
                    let p = ((val - max_l) / temperature).exp();
                    probs.push(p);
                    sum += p;
                }
                let mut draw = rng.gen_range(0.0..sum.max(1e-12));
                let mut chosen = 0u16;
                for (idx, &p) in probs.iter().enumerate() {
                    draw -= p;
                    if draw <= 0.0 {
                        chosen = idx as u16;
                        break;
                    }
                }
                chosen
            };
            seq.push(next);
        }
        seq
    }
}

fn dot(a: &[f32], b: &[f32]) -> f32 {
    a.iter().zip(b.iter()).map(|(&x, &y)| x * y).sum()
}

fn inv_rms_slice(x: &[f32]) -> f32 {
    let mean_sq = x.iter().map(|&v| v * v).sum::<f32>() / (x.len().max(1) as f32);
    1.0 / (mean_sq + 1e-5).sqrt()
}

fn rmsnorm_into(x: &[f32], g: &[f32], out: &mut [f32]) -> f32 {
    let inv = inv_rms_slice(x);
    for i in 0..x.len() {
        out[i] = x[i] * inv * g[i];
    }
    inv
}

/// Exact analytical backward pass for RMSNorm, accumulating into `d_g` and `d_x_acc`.
fn rmsnorm_backward_add(
    x: &[f32],
    g: &[f32],
    inv_rms: &[f32],
    d_out: &[f32],
    d_g: &mut [f32],
    d_x_acc: &mut [f32],
) {
    let d = g.len();
    let inv_d = 1.0 / (d.max(1) as f32);
    for (pos, &inv) in inv_rms.iter().enumerate() {
        let base = pos * d;
        let x_row = &x[base..base + d];
        let do_row = &d_out[base..base + d];
        let mut dot_dog_x = 0.0f32;
        for j in 0..d {
            let dog = do_row[j] * g[j];
            dot_dog_x += dog * x_row[j];
            d_g[j] += do_row[j] * x_row[j] * inv;
        }
        let coeff = inv * inv * inv_d * dot_dog_x;
        let dx_row = &mut d_x_acc[base..base + d];
        for j in 0..d {
            dx_row[j] += inv * (do_row[j] * g[j] - x_row[j] * coeff);
        }
    }
}

fn matmul(a: &[f32], m: usize, k: usize, b: &[f32], n: usize) -> Vec<f32> {
    let mut out = vec![0.0f32; m * n];
    for row in 0..m {
        let a_row = &a[row * k..(row + 1) * k];
        let o_row = &mut out[row * n..(row + 1) * n];
        for (i, &av) in a_row.iter().enumerate() {
            let b_row = &b[i * n..(i + 1) * n];
            for j in 0..n {
                o_row[j] += av * b_row[j];
            }
        }
    }
    out
}

fn apply_rope(x: &mut [f32], t: usize, n_heads: usize, head_dim: usize, theta: f32) {
    let half = head_dim / 2;
    let stride = n_heads * head_dim;
    for pos in 0..t {
        for h in 0..n_heads {
            let base = pos * stride + h * head_dim;
            for i in 0..half {
                let freq = 1.0 / theta.powf((2 * i) as f32 / (head_dim as f32));
                let angle = (pos as f32) * freq;
                let (sin, cos) = angle.sin_cos();
                let x0 = x[base + i];
                let x1 = x[base + half + i];
                x[base + i] = x0 * cos - x1 * sin;
                x[base + half + i] = x0 * sin + x1 * cos;
            }
        }
    }
}

/// Inverse (transpose) RoPE rotation for backpropagating `d_q` and `d_k`.
fn apply_rope_backward(x: &mut [f32], t: usize, n_heads: usize, head_dim: usize, theta: f32) {
    let half = head_dim / 2;
    let stride = n_heads * head_dim;
    for pos in 0..t {
        for h in 0..n_heads {
            let base = pos * stride + h * head_dim;
            for i in 0..half {
                let freq = 1.0 / theta.powf((2 * i) as f32 / (head_dim as f32));
                let angle = (pos as f32) * freq;
                let (sin, cos) = angle.sin_cos();
                let y0 = x[base + i];
                let y1 = x[base + half + i];
                x[base + i] = y0 * cos + y1 * sin;
                x[base + half + i] = -y0 * sin + y1 * cos;
            }
        }
    }
}

fn cross_entropy_nats(logits: &[f32], target: usize) -> f32 {
    let max_l = logits.iter().copied().fold(f32::NEG_INFINITY, f32::max);
    let sum_exp: f32 = logits.iter().map(|&x| (x - max_l).exp()).sum();
    -(logits[target] - max_l - sum_exp.ln())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn analytical_gradients_match_finite_differences() {
        let cfg = ModelConfig {
            version: "gradcheck".to_string(),
            num_layers: 2,
            hidden_dim: 8,
            num_heads: 2,
            num_kv_heads: 1,
            mlp_hidden_dim: 16,
            vocab_size: 16,
            seq_len: 8,
            micro_batch_size: 1,
            activation_checkpointing: false,
            rope_theta_x10: 100_000,
        };
        let mut model = Model::new_deterministic(cfg, 123).unwrap();
        let inputs = [1u16, 4, 2, 7, 3, 5];
        let targets = [4u16, 2, 7, 3, 5, 9];
        let (_, grads) = model.loss_and_grad(&inputs, &targets);

        let l0 = model.layout.layers[0];
        let l1 = model.layout.layers[1];
        let probe_indices = [
            model.layout.embed + 10,
            l0.norm1 + 3,
            l0.wq + 2 * 8 + 5,
            l0.wk + 6,
            l0.wv + 3 * 4 + 1,
            l0.wo + 4 * 8 + 3,
            l0.norm2 + 1,
            l0.w_gate + 2 * 16 + 7,
            l0.w_up + 5 * 16 + 3,
            l0.w_down + 6 * 8 + 2,
            l1.wq + 3 * 8 + 1,
            l1.wk + 2 * 4 + 3,
            l1.wv + 4,
            l1.wo + 6,
            model.layout.final_norm + 4,
        ];

        let eps = 1e-3f32;
        for idx in probe_indices {
            let orig = model.weights[idx];
            model.weights[idx] = orig + eps;
            let (loss_plus, _) = model.loss_and_grad(&inputs, &targets);
            model.weights[idx] = orig - eps;
            let (loss_minus, _) = model.loss_and_grad(&inputs, &targets);
            model.weights[idx] = orig;
            let num_grad = (loss_plus - loss_minus) / (2.0 * eps);
            let ana_grad = grads[idx];
            let err = (num_grad - ana_grad).abs();
            let scale = num_grad.abs().max(ana_grad.abs()).max(1.0);
            assert!(
                err / scale < 2e-2,
                "gradcheck mismatch at idx={idx}: analytical={ana_grad} numerical={num_grad} err={err}"
            );
        }
    }

    #[test]
    fn tiny_model_learns_sequence_order() {
        let cfg = ModelConfig {
            version: "seq-test".to_string(),
            num_layers: 2,
            hidden_dim: 24,
            num_heads: 4,
            num_kv_heads: 2,
            mlp_hidden_dim: 48,
            vocab_size: 128,
            seq_len: 32,
            micro_batch_size: 1,
            activation_checkpointing: false,
            rope_theta_x10: 100_000,
        };
        let mut model = Model::new_deterministic(cfg, 42).unwrap();
        let text = b"the cat sat on the mat. ".repeat(12);
        let tokens: Vec<u16> = text.iter().map(|&b| b as u16).collect();
        let recipe = RecipeConfig {
            inner_lr: 2e-2,
            inner_steps: 90,
            ..RecipeConfig::default()
        };
        let (stats, delta) = model
            .run_local_round(0, &tokens, &tokens[..48], &recipe, 1.0)
            .unwrap();
        assert!(
            stats.val_bpb_after < 0.8,
            "expected val_bpb to drop well below 0.8 with full attention backprop: before={} after={}",
            stats.val_bpb_before,
            stats.val_bpb_after
        );
        assert!(!delta.is_empty());

        let prompt: Vec<u16> = b"the cat ".iter().map(|&b| b as u16).collect();
        let gen = model.generate_tokens(&prompt, 14, 0.0, 1);
        let generated: String = gen.iter().map(|&t| (t as u8) as char).collect();
        assert!(
            generated.contains("sat on the"),
            "expected greedy generation to learn sequence continuation, got: {generated:?}"
        );
    }

    #[test]
    fn warm_inner_optimizer_preserved_across_patch_sync() {
        let cfg = ModelConfig::tiny_demo();
        let mut model = Model::new_deterministic(cfg, 7).unwrap();
        let base_w = model.weights.clone();
        let tokens: Vec<u16> = crate::corpus::VAL_TEXT
            .as_bytes()
            .iter()
            .map(|&b| b as u16)
            .collect();
        let recipe = RecipeConfig {
            inner_lr: 5e-3,
            inner_steps: 4,
            ..RecipeConfig::default()
        };
        model
            .run_local_round(0, &tokens, &tokens, &recipe, 1.0)
            .unwrap();
        assert_eq!(model.inner_step_count, 4);
        let m_before = model.opt_m.clone();
        let v_before = model.opt_v.clone();
        assert!(v_before.iter().any(|&x| x > 0.0));

        let patch_vec = vec![0.001f32; base_w.len()];
        let patch_bytes = crate::quant::encode_fp16_blob(crate::quant::MAGIC_PATCH, 1, &patch_vec);
        let step = model.apply_patch(&base_w, &patch_bytes).unwrap();
        assert_eq!(step, 1);
        assert_eq!(model.inner_step_count, 4);
        assert_eq!(model.opt_m, m_before);
        assert_eq!(model.opt_v, v_before);
    }
}
