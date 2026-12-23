//! [`spawn_blocking`], for code that hands blocking work to tokio's pool.

use std::future::Future;

/// Runs `f`, which may block, off the async executor, and returns a future
/// of its result.
///
/// Natively, this is [`tokio::task::spawn_blocking`], so it must be called
/// from within a tokio runtime. On Wasm there are no threads, and tokio's
/// `spawn_blocking` panics, so `f` runs inline, before this returns. Either
/// way `f` starts whether or not the future is awaited, as tokio's does.
///
/// The future resolves to `f`'s result, not to a `Result` with a
/// [`tokio::task::JoinError`]: if `f` panics, awaiting the future panics with
/// the same payload on both targets.
///
/// ```
/// # tokio::runtime::Builder::new_current_thread().build().unwrap().block_on(async {
/// let sum = uatu_sdk::spawn_blocking(|| (1..=10).sum::<u32>()).await;
/// assert_eq!(sum, 55);
/// # });
/// ```
pub fn spawn_blocking<F, R>(f: F) -> impl Future<Output = R> + Send + 'static
where
    F: FnOnce() -> R + Send + 'static,
    R: Send + 'static,
{
    #[cfg(target_family = "wasm")]
    {
        let result = f();
        async move { result }
    }
    #[cfg(not(target_family = "wasm"))]
    {
        let handle = tokio::task::spawn_blocking(f);
        async move {
            match handle.await {
                Ok(result) => result,
                Err(e) => match e.try_into_panic() {
                    Ok(payload) => std::panic::resume_unwind(payload),
                    Err(e) => panic!("uatu::spawn_blocking: {e}"),
                },
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::Arc;

    fn block_on<T>(f: impl Future<Output = T>) -> T {
        tokio::runtime::Builder::new_current_thread()
            .build()
            .unwrap()
            .block_on(f)
    }

    #[test]
    fn returns_the_result() {
        assert_eq!(block_on(async { spawn_blocking(|| 6 * 7).await }), 42);
    }

    #[test]
    fn runs_without_an_await() {
        let ran = Arc::new(AtomicBool::new(false));
        let r = ran.clone();
        block_on(async move {
            drop(spawn_blocking(move || r.store(true, Ordering::SeqCst)));
            // Natively the pool thread runs it; yield until it has.
            while !ran.load(Ordering::SeqCst) {
                tokio::task::yield_now().await;
            }
        });
    }

    #[test]
    #[should_panic(expected = "boom")]
    fn resumes_a_panic() {
        block_on(async { spawn_blocking(|| panic!("boom")).await });
    }
}
