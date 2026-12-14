//! Cloudflare Worker + `RunCoordinatorDo` Durable Object + R2 streaming
//! endpoints + Cron Trigger online `autoresearch` controller.
//!
//! Only compiled for `wasm32` when the `worker` feature is enabled.

use async_trait::async_trait;
use worker::{
    durable_object, event, Bucket, Context, DurableObject, Env, Error, Headers, Method, Range,
    Request, RequestInit, Response, Result, ScheduleContext, ScheduledEvent, State, Stub,
};

use crate::aggregator::{
    aggregate_chunked, default_chunk_params, ChunkReader, OuterAggregateRequest,
};
use crate::config::{ModelConfig, RecipeConfig};
use crate::coordinator::{AggregateTrigger, CommitRequest, CoordinatorState, LeaseRequest};
use crate::model::Model;
use crate::quant::{BinaryHeader, HEADER_BYTES, MAGIC_DELTA, QUANT_BLOCK_BYTES, QUANT_BLOCK_SIZE};

const STATE_STORAGE_KEY: &str = "coordinator_state_v1";
const COORDINATOR_DO_NAME: &str = "global-run-v1";
const BUCKET_BINDING: &str = "DILOCO_BUCKET";
const DO_BINDING: &str = "RUN_COORDINATOR";

fn active_model_config(env: &Env) -> ModelConfig {
    match env.var("MODEL_PRESET") {
        Ok(v) if v.to_string() == "production_65m" => ModelConfig::production_65m(),
        _ => ModelConfig::tiny_demo(),
    }
}

/// Deterministic synthetic `uint16` token shard used to auto-bootstrap an empty
/// R2 bucket in `tiny_demo` mode so fresh Cloudflare Worker deployments work
/// immediately out of the box.
fn synthetic_shard_bytes(seed_tag: &str, num_tokens: usize) -> Vec<u8> {
    let corpus = b"Distributed low-communication training lets browser contributors train language models using WebGPU, OPFS checkpoints, and int8 pseudo-gradients. ";
    let mut hash: usize = 5381;
    for b in seed_tag.bytes() {
        hash = hash.wrapping_mul(33).wrapping_add(b as usize);
    }
    let mut out = Vec::with_capacity(num_tokens * 2);
    for i in 0..num_tokens {
        let tok = corpus[(i + hash) % corpus.len()] as u16;
        out.extend_from_slice(&tok.to_le_bytes());
    }
    out
}

/// R2 byte-range reader backing [`aggregate_chunked`] inside the Worker's
/// 128 MB memory envelope.
struct R2RangeChunkReader<'a> {
    bucket: &'a Bucket,
}

#[async_trait(?Send)]
impl<'a> ChunkReader for R2RangeChunkReader<'a> {
    async fn read_range(
        &self,
        key: &str,
        offset: u64,
        length: u64,
    ) -> std::result::Result<Vec<u8>, String> {
        let obj = self
            .bucket
            .get(key)
            .range(Range::OffsetWithLength { offset, length })
            .execute()
            .await
            .map_err(|e| format!("R2 range GET {key} failed: {e}"))?
            .ok_or_else(|| format!("R2 object not found: {key}"))?;
        let body = obj
            .body()
            .ok_or_else(|| format!("R2 object missing body: {key}"))?;
        body.bytes()
            .await
            .map_err(|e| format!("R2 range read bytes {key} failed: {e}"))
    }
}

/// Durable Object holding authoritative `CoordinatorState` in SQLite-backed DO storage.
#[durable_object]
pub struct RunCoordinatorDo {
    state: State,
    env: Env,
}

impl DurableObject for RunCoordinatorDo {
    fn new(state: State, env: Env) -> Self {
        Self { state, env }
    }

    async fn fetch(&self, mut req: Request) -> Result<Response> {
        let path = req.path();
        let method = req.method();
        let now_ms = js_sys::Date::now() as u64;

        let mut coord = self.load_state().await?;

        match (method, path.as_str()) {
            (Method::Post, "/internal/lease") => {
                let body: LeaseRequest = req.json().await?;
                let grant = coord.issue_lease(now_ms, &body);
                self.save_state(&coord).await?;
                Response::from_json(&grant)
            }
            (Method::Get, p) if p.starts_with("/internal/lease/") => {
                let lease_id = p.trim_start_matches("/internal/lease/");
                match coord.get_active_lease(lease_id, now_ms) {
                    Some(lease) => Response::from_json(lease),
                    None => Response::error("lease not found or expired", 404),
                }
            }
            (Method::Post, "/internal/commit") => {
                let body: CommitRequest = req.json().await?;
                let res = match coord.commit_delta(now_ms, &body) {
                    Ok(r) => r,
                    Err(msg) => return Response::error(msg, 400),
                };
                self.save_state(&coord).await?;
                Response::from_json(&res)
            }
            (Method::Post, "/internal/aggregate/complete") => {
                let body: crate::coordinator::CompleteAggregationRequest = req.json().await?;
                coord.complete_aggregation(now_ms, body);
                self.save_state(&coord).await?;
                Response::from_json(&serde_json::json!({ "ok": true }))
            }
            (Method::Post, "/internal/canary/start") => {
                #[derive(serde::Deserialize)]
                struct StartCanaryReq {
                    recipe: RecipeConfig,
                    mutation_summary: String,
                }
                let body: StartCanaryReq = req.json().await?;
                match coord.start_canary(now_ms, body.recipe, body.mutation_summary) {
                    Ok(exp) => {
                        self.save_state(&coord).await?;
                        Response::from_json(&exp)
                    }
                    Err(msg) => Response::error(msg, 409),
                }
            }
            (Method::Post, "/internal/canary/resolve") => {
                #[derive(serde::Deserialize)]
                struct ResolveReq {
                    #[serde(default)]
                    force: bool,
                }
                let body: ResolveReq = req.json().await.unwrap_or(ResolveReq { force: false });
                match coord.resolve_canary(now_ms, body.force) {
                    Ok(entry) => {
                        self.save_state(&coord).await?;
                        Response::from_json(&entry)
                    }
                    Err(msg) => Response::error(msg, 409),
                }
            }
            (Method::Post, "/internal/cron") => {
                #[derive(serde::Deserialize)]
                struct CronReq {
                    #[serde(default)]
                    force_resolve: bool,
                }
                let body: CronReq = req.json().await.unwrap_or(CronReq {
                    force_resolve: false,
                });
                if body.force_resolve && coord.active_canary.is_some() {
                    let entry = match coord.resolve_canary(now_ms, true) {
                        Ok(e) => e,
                        Err(msg) => return Response::error(msg, 409),
                    };
                    self.save_state(&coord).await?;
                    return Response::from_json(&crate::coordinator::CronAction::ResolvedCanary(
                        entry,
                    ));
                }
                let action = match coord.cron_tick(now_ms) {
                    Ok(a) => a,
                    Err(msg) => return Response::error(msg, 500),
                };
                self.save_state(&coord).await?;
                Response::from_json(&action)
            }
            (Method::Post, "/internal/grace") => {
                let triggers = coord.check_grace_windows(now_ms);
                if !triggers.is_empty() {
                    self.save_state(&coord).await?;
                }
                Response::from_json(&triggers)
            }
            (Method::Get, "/internal/metrics") => {
                let viewer_id = req.url().ok().and_then(|u| {
                    u.query_pairs()
                        .find(|(k, _)| k == "worker_id")
                        .map(|(_, v)| v.into_owned())
                });
                let snap = coord.metrics_snapshot(now_ms, viewer_id.as_deref());
                Response::from_json(&snap)
            }
            _ => Response::error("not found", 404),
        }
    }
}

impl RunCoordinatorDo {
    async fn load_state(&self) -> Result<CoordinatorState> {
        if let Ok(Some(json)) = self.state.storage().get::<String>(STATE_STORAGE_KEY).await {
            if let Ok(parsed) = serde_json::from_str::<CoordinatorState>(&json) {
                return Ok(parsed);
            }
        }
        Ok(CoordinatorState::new(active_model_config(&self.env)))
    }

    async fn save_state(&self, coord: &CoordinatorState) -> Result<()> {
        let json = serde_json::to_string(coord).map_err(|e| Error::RustError(e.to_string()))?;
        self.state.storage().put(STATE_STORAGE_KEY, json).await
    }
}

fn coordinator_stub(env: &Env) -> Result<Stub> {
    let ns = env.durable_object(DO_BINDING)?;
    ns.id_from_name(COORDINATOR_DO_NAME)?.get_stub()
}

async fn with_cors(mut resp: Response) -> Result<Response> {
    let status = resp.status_code();
    let headers = Headers::new();
    for (k, v) in resp.headers().entries() {
        let _ = headers.set(&k, &v);
    }
    headers.set("Access-Control-Allow-Origin", "*")?;
    headers.set("Access-Control-Allow-Methods", "GET, POST, PUT, OPTIONS")?;
    headers.set("Access-Control-Allow-Headers", "Content-Type, Range")?;
    headers.set(
        "Access-Control-Expose-Headers",
        "Content-Length, Content-Range",
    )?;
    if status == 204 {
        return Ok(Response::empty()?.with_status(204).with_headers(headers));
    }
    let bytes = resp.bytes().await?;
    Ok(Response::from_bytes(bytes)?
        .with_status(status)
        .with_headers(headers))
}

async fn run_outer_aggregation(env: &Env, trigger: AggregateTrigger) -> Result<()> {
    let cfg = active_model_config(env);
    let param_count = cfg.param_count();
    let bucket = env.bucket(BUCKET_BINDING)?;
    let reader = R2RangeChunkReader { bucket: &bucket };
    let consumed_lease_ids: Vec<String> =
        trigger.deltas.iter().map(|d| d.lease_id.clone()).collect();

    let req = OuterAggregateRequest {
        param_count,
        current_step: trigger.current_step,
        outer_lr: trigger.outer_lr,
        outer_momentum: trigger.outer_momentum,
        wsd: crate::aggregator::WsdSchedule::default(),
        prev_patch_key: trigger.prev_patch_key,
        prev_momentum_key: trigger.prev_momentum_key,
        deltas: trigger.deltas,
        chunk_params: default_chunk_params(),
    };

    let result = aggregate_chunked(&reader, &req)
        .await
        .map_err(Error::RustError)?;

    let patch_key = format!(
        "models/{}/delta_{}.bin",
        trigger.track.as_str(),
        result.new_step
    );
    let mom_key = format!(
        "models/{}/momentum_{}.bin",
        trigger.track.as_str(),
        result.new_step
    );

    // For tiny_demo, compute exact validation val_bpb on the aggregated checkpoint.
    let eval_val_bpb = if cfg.version.starts_with("tiny") {
        let base_key = format!("models/base_{}.bin", cfg.version);
        if let Ok(mut model) = Model::new_deterministic(cfg.clone(), 42) {
            if let Ok(Some(base_obj)) = bucket.get(&base_key).execute().await {
                if let Some(body) = base_obj.body() {
                    if let Ok(base_bytes) = body.bytes().await {
                        let _ = model.load_base_checkpoint(&base_bytes);
                    }
                }
            }
            let base_w = model.weights.clone();
            if model.apply_patch(&base_w, &result.patch_bytes).is_ok() {
                let val_bytes = synthetic_shard_bytes("shards/val.bin", 128);
                let val_tokens: Vec<u16> = val_bytes
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .map(|c| u16::from_le_bytes(*c))
                    .collect();
                Some(model.evaluate_val_bpb(&val_tokens, 1.0))
            } else {
                None
            }
        } else {
            None
        }
    } else {
        None
    };

    bucket.put(&patch_key, result.patch_bytes).execute().await?;
    bucket
        .put(&mom_key, result.momentum_bytes)
        .execute()
        .await?;

    let stub = coordinator_stub(env)?;
    let payload = serde_json::json!({
        "track": trigger.track,
        "new_step": result.new_step,
        "patch_r2_key": patch_key,
        "momentum_r2_key": mom_key,
        "consumed_lease_ids": consumed_lease_ids,
        "eval_val_bpb": eval_val_bpb,
    });
    let mut init = RequestInit::new();
    init.with_method(Method::Post);
    init.with_body(Some(payload.to_string().into()));
    let do_req = Request::new_with_init("https://do.internal/internal/aggregate/complete", &init)?;
    let _ = stub.fetch_with_request(do_req).await?;
    Ok(())
}

/// Auto-provision `base_tiny-v1.bin` and synthetic `shards/*.bin` into an empty
/// R2 bucket when `MODEL_PRESET != "production_65m"`.
async fn maybe_bootstrap_artifact(
    env: &Env,
    bucket: &Bucket,
    key: &str,
) -> Result<Option<Vec<u8>>> {
    let cfg = active_model_config(env);
    if !cfg.version.starts_with("tiny") {
        return Ok(None);
    }
    let expected_base = format!("models/base_{}.bin", cfg.version);
    if key == expected_base {
        let model = Model::new_deterministic(cfg, 42).map_err(Error::RustError)?;
        let bytes = model.encode_base_checkpoint(0);
        bucket.put(key, bytes.clone()).execute().await?;
        return Ok(Some(bytes));
    }
    if key == "shards/val.bin" || (key.starts_with("shards/fw_") && key.ends_with(".bin")) {
        let num_tokens = if key == "shards/val.bin" { 128 } else { 512 };
        let bytes = synthetic_shard_bytes(key, num_tokens);
        bucket.put(key, bytes.clone()).execute().await?;
        return Ok(Some(bytes));
    }
    Ok(None)
}

async fn handle_fetch(mut req: Request, env: Env, ctx: Context) -> Result<Response> {
    if req.method() == Method::Options {
        return Ok(Response::empty()?.with_status(204));
    }

    let path = req.path();
    let method = req.method();
    let stub = coordinator_stub(&env)?;

    match (method, path.as_str()) {
        (Method::Get, "/health") => Response::ok("ok"),
        (Method::Get, "/v1/metrics") => {
            let mut grace_init = RequestInit::new();
            grace_init.with_method(Method::Post);
            if let Ok(grace_req) =
                Request::new_with_init("https://do.internal/internal/grace", &grace_init)
            {
                if let Ok(mut grace_resp) = stub.fetch_with_request(grace_req).await {
                    if let Ok(triggers) = grace_resp.json::<Vec<AggregateTrigger>>().await {
                        for trigger in triggers {
                            let env_clone = env.clone();
                            ctx.wait_until(async move {
                                let _ = run_outer_aggregation(&env_clone, trigger).await;
                            });
                        }
                    }
                }
            }
            let metrics_url = match req
                .url()
                .ok()
                .and_then(|u| u.query().map(|q| q.to_string()))
            {
                Some(q) if !q.is_empty() => format!("https://do.internal/internal/metrics?{q}"),
                _ => "https://do.internal/internal/metrics".to_string(),
            };
            stub.fetch_with_str(&metrics_url).await
        }
        (Method::Post, "/v1/lease") => {
            let body = req.text().await?;
            let mut init = RequestInit::new();
            init.with_method(Method::Post);
            init.with_body(Some(body.into()));
            let do_req = Request::new_with_init("https://do.internal/internal/lease", &init)?;
            stub.fetch_with_request(do_req).await
        }
        (Method::Put, p) if p.starts_with("/v1/deltas/") => {
            let lease_id = p.trim_start_matches("/v1/deltas/");
            let check = stub
                .fetch_with_str(&format!("https://do.internal/internal/lease/{lease_id}"))
                .await?;
            if check.status_code() != 200 {
                return Response::error("invalid or expired lease", 403);
            }
            let mut check = check;
            let lease: crate::coordinator::ActiveLease = check.json().await?;
            let bytes = req.bytes().await?;

            // Validate DLCODLTA binary header and exact length before storing in R2.
            let expected_params = active_model_config(&env).param_count();
            let header = match BinaryHeader::decode(&bytes, MAGIC_DELTA) {
                Ok(h) => h,
                Err(msg) => return Response::error(format!("invalid delta header: {msg}"), 400),
            };
            if header.param_count as usize != expected_params {
                return Response::error(
                    format!(
                        "delta param_count mismatch: got {}, expected {expected_params}",
                        header.param_count
                    ),
                    400,
                );
            }
            let expected_bytes =
                HEADER_BYTES + expected_params.div_ceil(QUANT_BLOCK_SIZE) * QUANT_BLOCK_BYTES;
            if bytes.len() != expected_bytes {
                return Response::error(
                    format!(
                        "delta byte length mismatch: got {}, expected {expected_bytes}",
                        bytes.len()
                    ),
                    400,
                );
            }

            let bucket = env.bucket(BUCKET_BINDING)?;
            let byte_len = bytes.len();
            bucket.put(&lease.delta_r2_key, bytes).execute().await?;
            Response::from_json(&serde_json::json!({
                "uploaded": true,
                "r2_key": lease.delta_r2_key,
                "bytes": byte_len,
            }))
        }
        (Method::Post, "/v1/commit") => {
            let body = req.text().await?;
            let mut init = RequestInit::new();
            init.with_method(Method::Post);
            init.with_body(Some(body.into()));
            let do_req = Request::new_with_init("https://do.internal/internal/commit", &init)?;
            let mut do_resp = stub.fetch_with_request(do_req).await?;
            if do_resp.status_code() == 200 {
                let commit_res: crate::coordinator::CommitResponse = do_resp.json().await?;
                if let Some(trigger) = commit_res.trigger.clone() {
                    let env_clone = env.clone();
                    ctx.wait_until(async move {
                        let _ = run_outer_aggregation(&env_clone, trigger).await;
                    });
                }
                Response::from_json(&commit_res)
            } else {
                Ok(do_resp)
            }
        }
        (Method::Post, "/v1/cron") => {
            let body = req.text().await.unwrap_or_default();
            let mut init = RequestInit::new();
            init.with_method(Method::Post);
            if !body.is_empty() {
                init.with_body(Some(body.into()));
            }
            let do_req = Request::new_with_init("https://do.internal/internal/cron", &init)?;
            stub.fetch_with_request(do_req).await
        }
        (Method::Post, "/v1/canary/start") => {
            let body = req.text().await?;
            let mut init = RequestInit::new();
            init.with_method(Method::Post);
            init.with_body(Some(body.into()));
            let do_req =
                Request::new_with_init("https://do.internal/internal/canary/start", &init)?;
            stub.fetch_with_request(do_req).await
        }
        (Method::Post, "/v1/canary/resolve") => {
            let body = req.text().await?;
            let mut init = RequestInit::new();
            init.with_method(Method::Post);
            init.with_body(Some(body.into()));
            let do_req =
                Request::new_with_init("https://do.internal/internal/canary/resolve", &init)?;
            stub.fetch_with_request(do_req).await
        }
        (Method::Get, p) if p.starts_with("/v1/artifacts/") => {
            let key = p.trim_start_matches("/v1/artifacts/");
            let bucket = env.bucket(BUCKET_BINDING)?;
            let bytes = match bucket.get(key).execute().await? {
                Some(obj) => {
                    obj.body()
                        .ok_or_else(|| Error::RustError("empty R2 body".into()))?
                        .bytes()
                        .await?
                }
                None => match maybe_bootstrap_artifact(&env, &bucket, key).await? {
                    Some(generated) => generated,
                    None => return Response::error("artifact not found", 404),
                },
            };
            let mut resp = Response::from_bytes(bytes)?;
            resp.headers_mut()
                .set("Content-Type", "application/octet-stream")?;
            resp.headers_mut()
                .set("Cache-Control", "public, max-age=31536000, immutable")?;
            Ok(resp)
        }
        _ => Response::error("not found", 404),
    }
}

/// Public HTTP Worker router (guarantees CORS headers on all responses, including errors).
#[event(fetch)]
pub async fn fetch(req: Request, env: Env, ctx: Context) -> Result<Response> {
    let resp = match handle_fetch(req, env, ctx).await {
        Ok(r) => r,
        Err(err) => Response::error(format!("internal error: {err}"), 500)?,
    };
    with_cors(resp).await
}

/// Cloudflare Worker Cron Trigger: runs Tier 2 online `autoresearch` every 45 minutes.
#[event(scheduled)]
pub async fn scheduled(_event: ScheduledEvent, env: Env, _ctx: ScheduleContext) {
    if let Ok(stub) = coordinator_stub(&env) {
        let mut init = RequestInit::new();
        init.with_method(Method::Post);
        if let Ok(req) = Request::new_with_init("https://do.internal/internal/cron", &init) {
            let _ = stub.fetch_with_request(req).await;
        }
    }
}
