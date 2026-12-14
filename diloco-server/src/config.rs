//! Immutable model geometry (`ModelConfig`) and mutable runtime training
//! hyperparameters (`RecipeConfig`).
//!
//! Keeping tensor geometry fixed across active browser contributors lets the
//! online `autoresearch` controller safely mutate `RecipeConfig` at runtime
//! without invalidating OPFS-cached `base_v1.bin` checkpoints or WASM binaries.

use serde::{Deserialize, Serialize};

/// Hard WebGPU VRAM budget enforced by Tier 1 offline `autoresearch` (1.2 GiB).
pub const MAX_WEBGPU_VRAM_BYTES: u64 = 1_288_490_188;

/// Inner optimizer family selectable by offline/online `autoresearch`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum InnerOptimizer {
    AdamW,
    Lion,
}

/// Immutable tensor geometry for a MobileLLM-inspired deep/thin transformer
/// (GQA, SwiGLU MLP, RoPE, RMSNorm, tied input/output embeddings).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModelConfig {
    pub version: String,
    pub num_layers: usize,
    pub hidden_dim: usize,
    pub num_heads: usize,
    pub num_kv_heads: usize,
    pub mlp_hidden_dim: usize,
    pub vocab_size: usize,
    pub seq_len: usize,
    pub micro_batch_size: usize,
    pub activation_checkpointing: bool,
    pub rope_theta_x10: u32,
}

impl ModelConfig {
    /// Production ~65M-parameter MobileLLM-inspired geometry from the design doc:
    /// 14 layers, 448 hidden dim, 8 Q heads, 2 KV heads (GQA 4:1), SwiGLU MLP
    /// (`mlp_hidden_dim = 2304`), RoPE, RMSNorm, 32,768 tied BPE vocabulary.
    pub fn production_65m() -> Self {
        Self {
            version: "v1".to_string(),
            num_layers: 14,
            hidden_dim: 448,
            num_heads: 8,
            num_kv_heads: 2,
            mlp_hidden_dim: 2304,
            vocab_size: 32_768,
            seq_len: 512,
            micro_batch_size: 4,
            activation_checkpointing: true,
            rope_theta_x10: 100_000,
        }
    }

    /// Compact byte-level configuration (~53K parameters) used for live
    /// browser training demos, unit tests, and CI smoke tests.
    pub fn tiny_demo() -> Self {
        Self {
            version: "tiny-v2".to_string(),
            num_layers: 2,
            hidden_dim: 48,
            num_heads: 4,
            num_kv_heads: 2,
            mlp_hidden_dim: 96,
            vocab_size: 256,
            seq_len: 48,
            micro_batch_size: 2,
            activation_checkpointing: false,
            rope_theta_x10: 100_000,
        }
    }

    pub fn head_dim(&self) -> usize {
        self.hidden_dim / self.num_heads
    }

    pub fn kv_dim(&self) -> usize {
        self.num_kv_heads * self.head_dim()
    }

    pub fn rope_theta(&self) -> f32 {
        self.rope_theta_x10 as f32 / 10.0
    }

    /// Validate structural invariants (GQA divisibility, even head dim for RoPE).
    pub fn validate(&self) -> Result<(), String> {
        if self.num_layers == 0 || self.hidden_dim == 0 || self.num_heads == 0 {
            return Err("layers, hidden_dim, and num_heads must be > 0".into());
        }
        if !self.hidden_dim.is_multiple_of(self.num_heads) {
            return Err("hidden_dim must be divisible by num_heads".into());
        }
        if self.num_kv_heads == 0 || !self.num_heads.is_multiple_of(self.num_kv_heads) {
            return Err("num_heads must be a positive multiple of num_kv_heads".into());
        }
        if !self.head_dim().is_multiple_of(2) {
            return Err("head_dim must be even for RoPE".into());
        }
        if self.vocab_size < 4 || self.seq_len < 4 || self.micro_batch_size == 0 {
            return Err("vocab_size/seq_len must be >= 4 and micro_batch_size >= 1".into());
        }
        Ok(())
    }

    /// Exact trainable parameter count (with tied input/output embeddings).
    pub fn param_count(&self) -> usize {
        let embed = self.vocab_size * self.hidden_dim;
        let q_proj = self.hidden_dim * self.hidden_dim;
        let k_proj = self.hidden_dim * self.kv_dim();
        let v_proj = self.hidden_dim * self.kv_dim();
        let o_proj = self.hidden_dim * self.hidden_dim;
        let mlp = 3 * self.hidden_dim * self.mlp_hidden_dim;
        let norms = 2 * self.hidden_dim;
        let per_layer = q_proj + k_proj + v_proj + o_proj + mlp + norms;
        let final_norm = self.hidden_dim;
        embed + self.num_layers * per_layer + final_norm
    }

    /// Size of the `fp16` base checkpoint payload in bytes (excluding header).
    pub fn fp16_checkpoint_bytes(&self) -> u64 {
        (self.param_count() as u64) * 2
    }

    /// Estimated peak WebGPU VRAM in bytes during inner training.
    ///
    /// Accounts for:
    /// - `fp16` weights (2 B/param) + `fp32` master/grad/AdamW states (12 B/param for AdamW, 8 B/param for Lion)
    /// - Activations under activation checkpointing (storing layer boundaries + recomputing one layer)
    /// - Logits buffer (`B * T * V * 2` bytes in fp16)
    pub fn estimated_vram_bytes(&self, optimizer: InnerOptimizer) -> u64 {
        let params = self.param_count() as u64;
        // fp16 weights (2B) + fp16 grads (2B) + optimizer states (fp32 m + fp16 v = 6B for AdamW, 4B for Lion)
        let per_param_bytes: u64 = match optimizer {
            InnerOptimizer::AdamW => 10,
            InnerOptimizer::Lion => 8,
        };
        let state_bytes = params * per_param_bytes;

        let bt = (self.micro_batch_size as u64) * (self.seq_len as u64);
        let d = self.hidden_dim as u64;
        let mlp = self.mlp_hidden_dim as u64;
        let layers = self.num_layers as u64;

        let activations_bytes = if self.activation_checkpointing {
            // Checkpoint residuals at each layer boundary (fp16) + 1 active layer's intermediates (fp16)
            let boundaries = layers * bt * d * 2;
            let active_layer = bt * (4 * d + 3 * mlp) * 2
                + (self.micro_batch_size as u64)
                    * (self.num_heads as u64)
                    * (self.seq_len as u64)
                    * (self.seq_len as u64)
                    * 2;
            boundaries + active_layer
        } else {
            layers * bt * (4 * d + 3 * mlp) * 2
        };

        let logits_bytes = bt * (self.vocab_size as u64) * 2;
        state_bytes + activations_bytes + logits_bytes
    }
}

fn default_true() -> bool {
    true
}

/// Mutable training hyperparameters leased to browser contributors and mutated
/// by the Tier 2 online `autoresearch` canary controller.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RecipeConfig {
    pub recipe_id: String,
    pub inner_optimizer: InnerOptimizer,
    pub inner_lr: f32,
    pub weight_decay: f32,
    pub inner_steps: u32,
    pub grad_clip: f32,
    pub quant_clip_sigma: f32,
    pub outer_lr: f32,
    pub outer_momentum: f32,
    pub shard_difficulty_mix: f32,
    #[serde(default = "default_true")]
    pub warm_inner_optimizer: bool,
    #[serde(default = "default_true")]
    pub interleaved_fragments: bool,
}

impl Default for RecipeConfig {
    fn default() -> Self {
        Self {
            recipe_id: "recipe-v1-baseline".to_string(),
            inner_optimizer: InnerOptimizer::AdamW,
            inner_lr: 3e-4,
            weight_decay: 0.01,
            inner_steps: 64,
            grad_clip: 1.0,
            quant_clip_sigma: 3.0,
            outer_lr: 0.7,
            outer_momentum: 0.9,
            shard_difficulty_mix: 0.5,
            warm_inner_optimizer: true,
            interleaved_fragments: true,
        }
    }
}

impl RecipeConfig {
    /// Model-appropriate baseline recipe: larger inner LR and shorter inner
    /// rounds for compact browser models (`tiny-*`), and conservative DiLoCo
    /// defaults for the 65M model.
    pub fn default_for_model(cfg: &ModelConfig) -> Self {
        if cfg.version.starts_with("tiny") {
            Self {
                recipe_id: format!("recipe-{}-baseline", cfg.version),
                inner_optimizer: InnerOptimizer::AdamW,
                inner_lr: 6e-3,
                weight_decay: 0.01,
                inner_steps: 16,
                grad_clip: 1.0,
                quant_clip_sigma: 3.0,
                outer_lr: 0.8,
                outer_momentum: 0.9,
                shard_difficulty_mix: 0.5,
                warm_inner_optimizer: true,
                interleaved_fragments: true,
            }
        } else {
            Self::default()
        }
    }

    /// Clamp and validate hyperparameters so mutated recipes cannot destabilize
    /// contributor tabs or produce NaNs.
    pub fn validate(&self) -> Result<(), String> {
        if !(1e-6..=5e-2).contains(&self.inner_lr) {
            return Err(format!("inner_lr out of range: {}", self.inner_lr));
        }
        if !(0.0..=0.5).contains(&self.weight_decay) {
            return Err(format!("weight_decay out of range: {}", self.weight_decay));
        }
        if !(1..=512).contains(&self.inner_steps) {
            return Err(format!("inner_steps out of range: {}", self.inner_steps));
        }
        if !(0.05..=20.0).contains(&self.grad_clip) {
            return Err(format!("grad_clip out of range: {}", self.grad_clip));
        }
        if !(1.0..=8.0).contains(&self.quant_clip_sigma) {
            return Err(format!(
                "quant_clip_sigma out of range: {}",
                self.quant_clip_sigma
            ));
        }
        if !(0.05..=2.0).contains(&self.outer_lr) {
            return Err(format!("outer_lr out of range: {}", self.outer_lr));
        }
        if !(0.0..=0.99).contains(&self.outer_momentum) {
            return Err(format!(
                "outer_momentum out of range: {}",
                self.outer_momentum
            ));
        }
        if !(0.0..=1.0).contains(&self.shard_difficulty_mix) {
            return Err(format!(
                "shard_difficulty_mix out of range: {}",
                self.shard_difficulty_mix
            ));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn production_65m_geometry_matches_design_spec() {
        let cfg = ModelConfig::production_65m();
        cfg.validate().unwrap();
        let params = cfg.param_count();
        assert!(
            (64_000_000..=66_000_000).contains(&params),
            "expected ~65M params, got {params}"
        );
        let ckpt_mb = cfg.fp16_checkpoint_bytes() as f64 / (1024.0 * 1024.0);
        assert!(
            (120.0..=135.0).contains(&ckpt_mb),
            "expected ~130 MB fp16 checkpoint, got {ckpt_mb:.1} MB"
        );
        let vram_bytes = cfg.estimated_vram_bytes(InnerOptimizer::AdamW);
        assert!(
            vram_bytes <= MAX_WEBGPU_VRAM_BYTES,
            "expected <= 1.2 GiB VRAM, got {:.2} GiB",
            vram_bytes as f64 / (1024.0 * 1024.0 * 1024.0)
        );
    }

    #[test]
    fn default_recipe_validates() {
        RecipeConfig::default().validate().unwrap();
    }
}
