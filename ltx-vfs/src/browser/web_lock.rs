//! Exclusive Web Locks (`navigator.locks`) held by a Rust guard.
//!
//! web-sys gates `LockManager` behind `web_sys_unstable_apis`, so this module
//! calls it through `Reflect`.

use crate::browser::fetch::describe;
use crate::store::StoreError;
use js_sys::Function;
use js_sys::Object;
use js_sys::Promise;
use js_sys::Reflect;
use std::cell::RefCell;
use std::rc::Rc;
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

    // The lock is held until `held` settles; the guard owns its resolver.
    let release_slot = Rc::new(RefCell::new(None));
    let slot = Rc::clone(&release_slot);
    let held = Promise::new(&mut |resolve, _reject| *slot.borrow_mut() = Some(resolve));
    let guard = WebLock {
        release: release_slot
            .take()
            .expect("Promise runs its executor synchronously"),
    };

    let callbacks = Rc::new(RefCell::new(None));
    let slot = Rc::clone(&callbacks);
    let acquired =
        Promise::new(&mut |resolve, reject| *slot.borrow_mut() = Some((resolve, reject)));
    let (granted, failed) = callbacks
        .take()
        .expect("Promise runs its executor synchronously");
    let on_grant = Closure::once_into_js(move |_lock: JsValue| -> JsValue {
        drop(granted.call0(&JsValue::NULL));
        held.into()
    });

    let options = Object::new();
    Reflect::set(&options, &"mode".into(), &"exclusive".into())
        .map_err(|e| lock_error(name, &e))?;
    let pending = request
        .call3(&locks, &JsValue::from_str(name), &options, &on_grant)
        .map_err(|e| lock_error(name, &e))?;
    // A request the browser rejects before granting, such as one for a
    // reserved name, must not leave the caller waiting forever.
    if let Ok(then) = Reflect::get(&pending, &"then".into()).and_then(|f| f.dyn_into::<Function>())
    {
        drop(then.call2(&pending, &JsValue::UNDEFINED, &failed));
    }

    JsFuture::from(acquired)
        .await
        .map_err(|e| lock_error(name, &e))?;
    Ok(guard)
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
