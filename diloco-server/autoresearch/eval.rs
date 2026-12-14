//! Tier 1 Offline `autoresearch` — IMMUTABLE EVALUATOR.
//!
//! Do NOT modify this file during autonomous search loops.
//! Enforces:
//! 1. Structural validity and hard `< 1.2 GiB` WebGPU VRAM ceiling on
//!    `candidate_production_model()`.
//! 2. Fixed wall-clock budget training trial (`budget_secs`, default 300s).
//! 3. Deterministic `val_bpb` measurement before and after the trial, reporting
//!    `val_bpb_drop_per_sec` as the sole scalar objective.

use std::time::{Duration, Instant};

use diloco_server::config::{ModelConfig, RecipeConfig, MAX_WEBGPU_VRAM_BYTES};
use diloco_server::model::Model;
use serde::Serialize;

#[derive(Debug, Clone, Serialize)]
pub struct TrialReport {
    pub passed_vram_gate: bool,
    pub production_params: usize,
    pub estimated_vram_mib: f64,
    pub vram_limit_mib: f64,
    pub elapsed_secs: f64,
    pub steps_completed: u32,
    pub tokens_processed: u64,
    pub val_bpb_start: f32,
    pub val_bpb_end: f32,
    pub val_bpb_drop: f32,
    pub val_bpb_drop_per_sec: f64,
}

/// Deterministic validation + training token stream used when no external
/// `val.bin` shard path is supplied.
pub fn builtin_eval_corpus() -> (Vec<u16>, Vec<u16>) {
    let train_text = concat!(
        "Distributed low-communication training lets hundreds of browser contributors ",
        "collaborate on language models using WebGPU, OPFS checkpoints, and int8 pseudo-gradients. ",
        "Autoresearch mutates recipes on a shadow canary branch and promotes winners automatically. "
    )
    .repeat(16);
    let val_text = concat!(
        "Distributed low-communication training lets browser contributors ",
        "collaborate on language models using WebGPU and int8 pseudo-gradients."
    );
    let train: Vec<u16> = train_text.bytes().map(|b| b as u16).collect();
    let val: Vec<u16> = val_text.bytes().map(|b| b as u16).collect();
    (train, val)
}

/// Run one fixed-budget offline `autoresearch` trial.
pub fn run_fixed_budget_trial(
    prod_cfg: &ModelConfig,
    proxy_cfg: &ModelConfig,
    recipe: &RecipeConfig,
    budget: Duration,
) -> Result<TrialReport, String> {
    prod_cfg.validate()?;
    proxy_cfg.validate()?;
    recipe.validate()?;

    let vram_bytes = prod_cfg.estimated_vram_bytes(recipe.inner_optimizer);
    let vram_mib = (vram_bytes as f64) / (1024.0 * 1024.0);
    let limit_mib = (MAX_WEBGPU_VRAM_BYTES as f64) / (1024.0 * 1024.0);

    if vram_bytes > MAX_WEBGPU_VRAM_BYTES {
        return Ok(TrialReport {
            passed_vram_gate: false,
            production_params: prod_cfg.param_count(),
            estimated_vram_mib: vram_mib,
            vram_limit_mib: limit_mib,
            elapsed_secs: 0.0,
            steps_completed: 0,
            tokens_processed: 0,
            val_bpb_start: 0.0,
            val_bpb_end: 0.0,
            val_bpb_drop: 0.0,
            val_bpb_drop_per_sec: 0.0,
        });
    }

    let (train_tokens, val_tokens) = builtin_eval_corpus();
    let mut model = Model::new_deterministic(proxy_cfg.clone(), 1337)?;
    let val_bpb_start = model.evaluate_val_bpb(&val_tokens, 1.0);

    let start = Instant::now();
    let mut steps_completed = 0u32;
    let mut tokens_processed = 0u64;
    let seq = proxy_cfg.seq_len.min(train_tokens.len() - 1);
    let max_start = train_tokens.len() - seq - 1;

    while start.elapsed() < budget {
        let offset = if max_start == 0 {
            0
        } else {
            ((steps_completed as usize) * seq) % (max_start + 1)
        };
        let inputs = &train_tokens[offset..offset + seq];
        let targets = &train_tokens[offset + 1..offset + 1 + seq];
        let (_loss, mut grads) = model.loss_and_grad(inputs, targets);
        model.apply_inner_step(&mut grads, recipe);
        steps_completed += 1;
        tokens_processed += seq as u64;
    }

    let elapsed_secs = start.elapsed().as_secs_f64().max(1e-6);
    let val_bpb_end = model.evaluate_val_bpb(&val_tokens, 1.0);
    let val_bpb_drop = val_bpb_start - val_bpb_end;
    let val_bpb_drop_per_sec = (val_bpb_drop as f64) / elapsed_secs;

    Ok(TrialReport {
        passed_vram_gate: true,
        production_params: prod_cfg.param_count(),
        estimated_vram_mib: vram_mib,
        vram_limit_mib: limit_mib,
        elapsed_secs,
        steps_completed,
        tokens_processed,
        val_bpb_start,
        val_bpb_end,
        val_bpb_drop,
        val_bpb_drop_per_sec,
    })
}
