//! Browser Wasm bindings for `../diloco`.
//!
//! Built with `cargo build --no-default-features --features browser-wasm --target wasm32-unknown-unknown`.

use wasm_bindgen::prelude::*;

use crate::config::{ModelConfig, RecipeConfig};
use crate::model::Model;

#[wasm_bindgen]
pub struct BrowserTrainer {
    base_weights: Vec<f32>,
    model: Model,
    current_step: u32,
}

#[wasm_bindgen]
impl BrowserTrainer {
    #[wasm_bindgen(constructor)]
    pub fn new(preset: &str, seed: u64) -> Result<BrowserTrainer, JsValue> {
        let cfg = match preset {
            "production_65m" => ModelConfig::production_65m(),
            _ => ModelConfig::tiny_demo(),
        };
        let model = Model::new_deterministic(cfg, seed).map_err(|e| JsValue::from_str(&e))?;
        let base_weights = model.weights.clone();
        Ok(Self {
            base_weights,
            model,
            current_step: 0,
        })
    }

    pub fn param_count(&self) -> usize {
        self.model.param_count()
    }

    pub fn export_base_checkpoint(&self) -> Vec<u8> {
        self.model.encode_base_checkpoint(0)
    }

    pub fn load_base_checkpoint(&mut self, bytes: &[u8]) -> Result<u32, JsValue> {
        let step = self
            .model
            .load_base_checkpoint(bytes)
            .map_err(|e| JsValue::from_str(&e))?;
        self.base_weights = self.model.weights.clone();
        self.current_step = step;
        Ok(step)
    }

    pub fn apply_patch(&mut self, patch_bytes: &[u8]) -> Result<u32, JsValue> {
        let step = self
            .model
            .apply_patch(&self.base_weights, patch_bytes)
            .map_err(|e| JsValue::from_str(&e))?;
        self.current_step = step;
        Ok(step)
    }

    pub fn restore_base_weights_warm(&mut self) -> Result<(), JsValue> {
        self.model
            .restore_weights_warm(&self.base_weights)
            .map_err(|e| JsValue::from_str(&e))?;
        self.current_step = 0;
        Ok(())
    }

    pub fn inner_step_count(&self) -> u32 {
        self.model.inner_step_count
    }

    pub fn streaming_fragments(&self) -> usize {
        self.model.config.num_layers + 1
    }

    /// Execute `recipe.inner_steps` local steps on `train_tokens` (uint16 LE bytes)
    /// and return a JSON summary `{ stats, delta_base64_len }` while storing the
    /// latest `int8` delta for upload.
    pub fn run_round(
        &mut self,
        step: u32,
        train_tokens: &[u16],
        val_tokens: &[u16],
        recipe_json: &str,
        bytes_per_token: f32,
    ) -> Result<Vec<u8>, JsValue> {
        let recipe: RecipeConfig =
            serde_json::from_str(recipe_json).map_err(|e| JsValue::from_str(&e.to_string()))?;
        let (_stats, delta) = self
            .model
            .run_local_round(step, train_tokens, val_tokens, &recipe, bytes_per_token)
            .map_err(|e| JsValue::from_str(&e))?;
        Ok(delta)
    }

    pub fn evaluate_val_bpb(&self, val_tokens: &[u16], bytes_per_token: f32) -> f32 {
        self.model.evaluate_val_bpb(val_tokens, bytes_per_token)
    }

    pub fn generate_text(
        &self,
        prompt: &str,
        max_new_tokens: usize,
        temperature: f32,
        seed: u64,
    ) -> String {
        let prompt_tokens: Vec<u16> = prompt.bytes().map(|b| b as u16).collect();
        let prompt_len = prompt_tokens.len();
        let out = self
            .model
            .generate_tokens(&prompt_tokens, max_new_tokens, temperature, seed);
        let mut s = prompt.to_string();
        for tok in out.into_iter().skip(prompt_len) {
            let b = (tok & 0xff) as u8;
            if b == b'\n' || (0x20..=0x7e).contains(&b) {
                s.push(b as char);
            } else {
                s.push('.');
            }
        }
        s
    }
}
