// Live HTTP client for the Cloudflare Worker DiLoCo coordinator (`diloco-server`).
// Fails loudly on any non-2xx response with the HTTP status and response text.

async function readErrorBody(res) {
  try {
    const text = await res.text();
    return text ? `: ${text.slice(0, 200)}` : "";
  } catch {
    return "";
  }
}

const DEFAULT_TIMEOUT_MS = 30_000;

async function fetchWithTimeout(url, options = {}) {
  const init = { ...options };
  if (!init.signal && typeof AbortSignal !== "undefined" && typeof AbortSignal.timeout === "function") {
    init.signal = AbortSignal.timeout(DEFAULT_TIMEOUT_MS);
  }
  return fetch(url, init);
}

export class LiveCoordinatorClient {
  constructor(baseUrl) {
    this.baseUrl = baseUrl.replace(/\/$/, "");
  }

  async getMetrics(workerId = null) {
    const query = workerId ? `?worker_id=${encodeURIComponent(workerId)}` : "";
    const res = await fetchWithTimeout(`${this.baseUrl}/v1/metrics${query}`);
    if (!res.ok) {
      throw new Error(`GET /v1/metrics failed (${res.status})${await readErrorBody(res)}`);
    }
    return res.json();
  }

  async requestLease(workerId) {
    const res = await fetchWithTimeout(`${this.baseUrl}/v1/lease`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ worker_id: workerId }),
    });
    if (!res.ok) {
      throw new Error(`POST /v1/lease failed (${res.status})${await readErrorBody(res)}`);
    }
    return res.json();
  }

  async uploadDelta(uploadPath, deltaBytes) {
    const url = uploadPath.startsWith("http")
      ? uploadPath
      : `${this.baseUrl}${uploadPath}`;
    const res = await fetchWithTimeout(url, {
      method: "PUT",
      headers: { "Content-Type": "application/octet-stream" },
      body: deltaBytes,
    });
    if (!res.ok) {
      throw new Error(`PUT delta failed (${res.status})${await readErrorBody(res)}`);
    }
    return res.json();
  }

  async commitDelta(payload) {
    const res = await fetchWithTimeout(`${this.baseUrl}/v1/commit`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(payload),
    });
    if (!res.ok) {
      throw new Error(`POST /v1/commit failed (${res.status})${await readErrorBody(res)}`);
    }
    return res.json();
  }

  async fetchArtifact(path) {
    const url = path.startsWith("http") ? path : `${this.baseUrl}${path}`;
    const res = await fetchWithTimeout(url);
    if (!res.ok) {
      throw new Error(`GET ${path} failed (${res.status})${await readErrorBody(res)}`);
    }
    return new Uint8Array(await res.arrayBuffer());
  }

  async triggerCron(forceResolve = false) {
    const res = await fetchWithTimeout(`${this.baseUrl}/v1/cron`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ force_resolve: forceResolve }),
    });
    if (!res.ok) {
      throw new Error(`POST /v1/cron failed (${res.status})${await readErrorBody(res)}`);
    }
    return res.json();
  }
}
