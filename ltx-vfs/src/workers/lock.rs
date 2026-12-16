//! A mutex for one thread whose `lock` waits asynchronously.
//!
//! A Workers isolate runs on one thread but interleaves requests at every
//! `await`. [`LocalMutex`] keeps two requests from using the same
//! `LtxDatabase` across an `await`.

use std::cell::RefCell;
use std::future::Future;
use std::ops::Deref;
use std::ops::DerefMut;
use std::pin::Pin;
use std::task::Context;
use std::task::Poll;
use std::task::Waker;

pub(crate) struct LocalMutex<T> {
    slot: RefCell<Option<T>>,
    waiters: RefCell<Vec<Waker>>,
}

impl<T> LocalMutex<T> {
    pub(crate) fn new(value: T) -> Self {
        Self {
            slot: RefCell::new(Some(value)),
            waiters: RefCell::default(),
        }
    }

    pub(crate) fn lock(&self) -> Lock<'_, T> {
        Lock { mutex: self }
    }
}

pub(crate) struct Lock<'a, T> {
    mutex: &'a LocalMutex<T>,
}

impl<'a, T> Future for Lock<'a, T> {
    type Output = LocalGuard<'a, T>;

    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        let taken = self.mutex.slot.borrow_mut().take();
        match taken {
            Some(value) => Poll::Ready(LocalGuard {
                mutex: self.mutex,
                value: Some(value),
            }),
            None => {
                self.mutex.waiters.borrow_mut().push(cx.waker().clone());
                Poll::Pending
            }
        }
    }
}

pub(crate) struct LocalGuard<'a, T> {
    mutex: &'a LocalMutex<T>,
    value: Option<T>,
}

impl<T> Deref for LocalGuard<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        self.value
            .as_ref()
            .expect("guard holds the value until drop")
    }
}

impl<T> DerefMut for LocalGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        self.value
            .as_mut()
            .expect("guard holds the value until drop")
    }
}

impl<T> Drop for LocalGuard<'_, T> {
    fn drop(&mut self) {
        *self.mutex.slot.borrow_mut() = self.value.take();
        // Wake every waiter, because one that was dropped can't pass the lock on.
        let waiters = std::mem::take(&mut *self.mutex.waiters.borrow_mut());
        for waker in waiters {
            waker.wake();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicUsize;
    use std::sync::atomic::Ordering;
    use std::sync::Arc;
    use std::task::Wake;

    struct CountingWaker(AtomicUsize);

    impl Wake for CountingWaker {
        fn wake(self: Arc<Self>) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }

    #[test]
    fn second_locker_waits_until_the_first_guard_drops() {
        let mutex = LocalMutex::new(5);
        let counter = Arc::new(CountingWaker(AtomicUsize::new(0)));
        let waker = Waker::from(counter.clone());
        let mut cx = Context::from_waker(&waker);

        let mut first = Box::pin(mutex.lock());
        let Poll::Ready(mut guard) = first.as_mut().poll(&mut cx) else {
            panic!("an unlocked mutex must lock at once");
        };
        *guard += 1;

        let mut second = Box::pin(mutex.lock());
        assert!(second.as_mut().poll(&mut cx).is_pending());
        assert_eq!(counter.0.load(Ordering::SeqCst), 0);

        drop(guard);
        assert_eq!(counter.0.load(Ordering::SeqCst), 1);
        let Poll::Ready(guard) = second.as_mut().poll(&mut cx) else {
            panic!("the lock must be free after the guard drops");
        };
        assert_eq!(*guard, 6);
    }
}
