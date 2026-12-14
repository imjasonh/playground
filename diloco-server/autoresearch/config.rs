//! Tier 1 Offline `autoresearch` — AGENT-EDITABLE CONFIGURATION.
//!
//! The autonomous `autoresearch` agent mutates ONLY this file between trials
//! (depth, width, GQA ratio, SwiGLU width, inner optimizer, autotune knobs)
//! to maximize `val_bpb` drop per second while staying under the 1.2 GiB
//! WebGPU VRAM ceiling enforced by `eval.rs`.

use diloco_server::config::{InnerOptimizer, ModelConfig, RecipeConfig};

/// Production architecture candidate evaluated against the 1.2 GiB VRAM cap.
pub fn candidate_production_model() -> ModelConfig {
    ModelConfig {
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

/// Scaled-down proxy geometry (preserving the same depth/GQA/SwiGLU ratios)
/// used when running fast CPU/smoke trials without a headless WebGPU adapter.
pub fn candidate_proxy_model() -> ModelConfig {
    ModelConfig {
        version: "proxy-v1".to_string(),
        num_layers: 2,
        hidden_dim: 32,
        num_heads: 4,
        num_kv_heads: 2,
        mlp_hidden_dim: 64,
        vocab_size: 256,
        seq_len: 32,
        micro_batch_size: 2,
        activation_checkpointing: false,
        rope_theta_x10: 100_000,
    }
}

/// Candidate inner optimizer & recipe hyperparameters for the 5-minute trial.
pub fn candidate_recipe() -> RecipeConfig {
    RecipeConfig {
        recipe_id: "offline-trial-v1".to_string(),
        inner_optimizer: InnerOptimizer::AdamW,
        inner_lr: 8e-3,
        weight_decay: 0.01,
        inner_steps: 16,
        grad_clip: 1.0,
        quant_clip_sigma: 3.0,
        outer_lr: 0.7,
        outer_momentum: 0.9,
        shard_difficulty_mix: 0.5,
        warm_inner_optimizer: true,
        interleaved_fragments: true,
    }
}
