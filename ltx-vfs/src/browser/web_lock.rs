//! Exclusive Web Locks (`navigator.locks`) held by a Rust guard.
//!
//! web-sys gates `LockManager` behind `web_sys_unstable_apis`, so this module
//! calls it through `Reflect`.

use crate::browser::fetch::describe;
use crate::store::StoreError;
use js_sys::Array;
use js_sys::Function;
use js_sys::Promise;
use js_sys::Reflect;
use wasm_bindgen::closure::Closure;
use wasm_bindgen::JsCast;
use wasm_bindgen::JsValue;
use wasm_bindgen_futures::JsFuture;

/// An exclusive Web Lock, released when dropped.
///
/// The lock is shared by every tab and worker of the origin. If the tab
/// closes or crashes, the browser releases it.
#[must_use = "the lock is released when the guard drops"]
#[derive(Debug)]
pub struct WebLock {
    release: Function,
}

impl Drop for WebLock {
    fn drop(&mut self) {
        drop(self.release.call0(&JsValue::NULL));
    }
}

/// Waits for the exclusive lock `name`.
///
/// Dropping the returned future before it finishes gives the lock back as
/// soon as the browser grants it.
pub async fn acquire_exclusive(name: &str) -> Result<WebLock, StoreError> {
    let locks = lock_manager()?;
    let request: Function = Reflect::get(&locks, &JsValue::from_str("request"))
        .ok()
        .and_then(|f| f.dyn_into().ok())
        .ok_or_else(|| StoreError::Permanent("navigator.locks.request is missing".to_string()))?;

    // The browser holds the lock until the promise the grant callback
    // returns settles, so the guard owns that promise's resolver.
    let (held, release) = deferred();
    let guard = WebLock { release };
    let (granted, grant) = deferred();
    let on_grant = Closure::once_into_js(move |_lock: JsValue| -> JsValue {
        drop(grant.call0(&JsValue::NULL));
        held.into()
    });
    let pending = request
        .call2(&locks, &JsValue::from_str(name), &on_grant)
        .map_err(|e| lock_error(name, &e))?;
    // `pending` rejects if the browser refuses the request before granting it.
    JsFuture::from(Promise::race(&Array::of2(&granted, &pending)))
        .await
        .map_err(|e| lock_error(name, &e))?;
    Ok(guard)
}

/// Returns a new promise and the function that resolves it.
fn deferred() -> (Promise, Function) {
    let mut resolver = None;
    let promise = Promise::new(&mut |resolve, _reject| resolver = Some(resolve));
    let resolve = resolver.expect("Promise runs its executor synchronously");
    (promise, resolve)
}

/// Returns `navigator.locks` from a window or a worker.
fn lock_manager() -> Result<JsValue, StoreError> {
    let navigator = Reflect::get(&js_sys::global(), &"navigator".into()).unwrap_or_default();
    let locks = Reflect::get(&navigator, &"locks".into()).unwrap_or_default();
    if locks.is_object() {
        Ok(locks)
    } else {
        Err(StoreError::Permanent(
            "navigator.locks is unavailable; Web Locks need a secure context".to_string(),
        ))
    }
}

fn lock_error(name: &str, err: &JsValue) -> StoreError {
    StoreError::Transient(format!("Web Lock {name}: {}", describe(err)))
}
