//! [`HttpTransport`] over the browser's `fetch()`, and [`RequestSigner`] over a
//! JavaScript callback.

use crate::auth::SignableRequest;
use crate::browser::http::HttpResponse;
use crate::browser::http::HttpTransport;
use crate::browser::http::RequestSigner;
use crate::store::BoxFuture;
use crate::store::StoreError;
use js_sys::Array;
use js_sys::Function;
use js_sys::Object;
use js_sys::Promise;
use js_sys::Reflect;
use js_sys::Uint8Array;
use wasm_bindgen::JsCast;
use wasm_bindgen::JsValue;
use wasm_bindgen_futures::JsFuture;
use web_sys::Headers;
use web_sys::RequestCache;
use web_sys::RequestInit;
use web_sys::Response;

/// Sends requests with `fetch()`: the global one, or a function with the same
/// signature that the page supplies.
///
/// A cross-origin bucket must allow the page's origin in its CORS rules and
/// expose the `ETag` and `Last-Modified` response headers.
#[derive(Debug, Clone, Default)]
pub struct FetchTransport {
    fetch: Option<Function>,
}

impl FetchTransport {
    /// Uses `globalThis.fetch`, looked up on each request.
    pub fn global() -> Self {
        Self::default()
    }

    /// Uses `fetch`, called as `fetch(url, init)`.
    pub fn with_function(fetch: Function) -> Self {
        Self { fetch: Some(fetch) }
    }

    async fn send_request(&self, req: SignableRequest) -> Result<HttpResponse, StoreError> {
        let init = RequestInit::new();
        init.set_method(req.method.as_str());
        // Refs, leases, and manifests change in place, and without
        // Cache-Control the HTTP cache may still reuse a stale copy.
        init.set_cache(RequestCache::NoStore);
        let headers = Headers::new().map_err(|e| js_error("Headers", &e))?;
        for (name, value) in &req.headers {
            headers
                .set(name, value)
                .map_err(|e| js_error("Headers.set", &e))?;
        }
        init.set_headers(&headers);
        if !req.body.is_empty() {
            init.set_body(&Uint8Array::from(req.body.as_slice()));
        }
        let url = JsValue::from_str(&req.url);
        let called = match &self.fetch {
            Some(fetch) => fetch.call2(&JsValue::NULL, &url, &init),
            None => {
                let global = js_sys::global();
                let fetch: Function = Reflect::get(&global, &JsValue::from_str("fetch"))
                    .ok()
                    .and_then(|f| f.dyn_into().ok())
                    .ok_or_else(|| StoreError::Permanent("fetch() is unavailable".to_string()))?;
                fetch.call2(&global, &url, &init)
            }
        };
        let promise = Promise::resolve(&called.map_err(|e| js_error("fetch", &e))?);
        let response: Response = JsFuture::from(promise)
            .await
            .map_err(|e| js_error("fetch", &e))?
            .dyn_into()
            .map_err(|_| StoreError::Permanent("fetch() didn't return a Response".to_string()))?;
        let mut headers = Vec::new();
        let entries = response.headers().entries();
        while let Ok(step) = entries.next() {
            if step.done() {
                break;
            }
            let pair = Array::from(&step.value());
            if let (Some(name), Some(value)) = (pair.get(0).as_string(), pair.get(1).as_string()) {
                headers.push((name, value));
            }
        }
        let buffer = response
            .array_buffer()
            .map_err(|e| js_error("Response.arrayBuffer", &e))?;
        let buffer = JsFuture::from(buffer)
            .await
            .map_err(|e| js_error("Response.arrayBuffer", &e))?;
        Ok(HttpResponse {
            status: response.status(),
            headers,
            body: Uint8Array::new(&buffer).to_vec(),
        })
    }
}

impl HttpTransport for FetchTransport {
    fn send<'a>(&'a self, req: SignableRequest) -> BoxFuture<'a, Result<HttpResponse, StoreError>> {
        Box::pin(self.send_request(req))
    }
}

/// Signs requests with a page-supplied function.
///
/// The function gets `{method, url, headers}`, where `headers` is an object of
/// header names to values, and returns `{url, headers}` or a promise of it.
/// The returned `url` replaces the request URL, and each returned header is set
/// on the request. Both members are optional. A thrown error or a rejected
/// promise fails the request as retryable.
#[derive(Debug, Clone)]
pub struct JsSigner {
    sign: Function,
}

impl JsSigner {
    pub fn new(sign: Function) -> Self {
        Self { sign }
    }

    async fn sign_request(&self, mut req: SignableRequest) -> Result<SignableRequest, StoreError> {
        let headers = Object::new();
        for (name, value) in &req.headers {
            set(&headers, name, &JsValue::from_str(value))?;
        }
        let arg = Object::new();
        set(&arg, "method", &JsValue::from_str(req.method.as_str()))?;
        set(&arg, "url", &JsValue::from_str(&req.url))?;
        set(&arg, "headers", &headers)?;
        let returned = self
            .sign
            .call1(&JsValue::NULL, &arg)
            .map_err(|e| js_error("sign", &e))?;
        let signed = JsFuture::from(Promise::resolve(&returned))
            .await
            .map_err(|e| js_error("sign", &e))?;
        if signed.is_object() {
            if let Some(url) = get(&signed, "url").as_string() {
                req.url = url;
            }
            let headers = get(&signed, "headers");
            if headers.is_object() {
                for entry in Object::entries(headers.unchecked_ref()).iter() {
                    let pair = Array::from(&entry);
                    let name = pair.get(0).as_string().unwrap_or_default();
                    let Some(value) = pair.get(1).as_string() else {
                        return Err(StoreError::Permanent(format!(
                            "sign() returned a non-string value for header {name}"
                        )));
                    };
                    req.set_header(&name, value);
                }
            }
        } else if !signed.is_undefined() {
            return Err(StoreError::Permanent(
                "sign() must return an object or nothing".to_string(),
            ));
        }
        Ok(req)
    }
}

impl RequestSigner for JsSigner {
    fn sign<'a>(
        &'a self,
        req: SignableRequest,
    ) -> BoxFuture<'a, Result<SignableRequest, StoreError>> {
        Box::pin(self.sign_request(req))
    }
}

fn get(target: &JsValue, name: &str) -> JsValue {
    Reflect::get(target, &JsValue::from_str(name)).unwrap_or(JsValue::UNDEFINED)
}

fn set(target: &Object, name: &str, value: &JsValue) -> Result<(), StoreError> {
    Reflect::set(target, &JsValue::from_str(name), value)
        .map(drop)
        .map_err(|e| js_error("Reflect.set", &e))
}

/// Returns a retryable error for a rejected promise or thrown exception, such
/// as the `TypeError` that `fetch()` throws for a network or CORS failure.
pub(crate) fn js_error(op: &str, err: &JsValue) -> StoreError {
    StoreError::Transient(format!("{op}: {}", describe(err)))
}

/// Returns the message of a JavaScript error, or its string form.
pub(crate) fn describe(err: &JsValue) -> String {
    err.dyn_ref::<js_sys::Error>()
        .map(|e| String::from(e.message()))
        .or_else(|| err.as_string())
        .unwrap_or_else(|| format!("{err:?}"))
}
