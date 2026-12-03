package uatu

import (
	"runtime"
	"sync"
	"testing"
	"time"

	"github.com/imjasonh/playground/kube/internal/queue"
	uatu "github.com/imjasonh/playground/uatu/go"
)

// TestUatuWorkQueue exercises kube/internal/queue under randomized concurrent
// interleavings of Add (High/Low), AddAfter, Retry, RetryAfter, Forget, and
// worker Get/Done, checking mutual exclusion per key, priority ordering, no
// lost updates, and clean shutdown.
func TestUatuWorkQueue(t *testing.T) {
	q := queue.New[int](queue.Options{
		BaseDelay: 2 * time.Millisecond,
		MaxDelay:  20 * time.Millisecond,
		Jitter:    -1, // deterministic backoff
	})

	const numKeys = 5
	numWorkers := 1 + uatu.Intn(3)

	var (
		mu             sync.Mutex
		inFlight       = map[int]int{}
		ver            = make([]int, numKeys) // logical version bumped on every Add/AddAfter/Retry
		processedVer   = make([]int, numKeys) // version observed when worker started processing
		priorityViol   bool
		concurrentViol bool
		dirtyHits      int
		retryHits      int
		highBeforeLow  int
	)

	// Start workers.
	var wg sync.WaitGroup
	for range numWorkers {
		wg.Go(func() {
			for {
				k, ok := q.Get()
				if !ok {
					return
				}
				mu.Lock()
				inFlight[k]++
				if inFlight[k] > 1 {
					concurrentViol = true
				}
				seen := ver[k]
				mu.Unlock()

				// Yield so another goroutine can Add(k) while k is processing
				// (testing the dirty map) or run another worker concurrently.
				runtime.Gosched()
				if uatu.Chance(1, 3) {
					time.Sleep(time.Millisecond)
				}

				mu.Lock()
				if seen > processedVer[k] {
					processedVer[k] = seen
				}
				inFlight[k]--
				mu.Unlock()

				q.Done(k)
			}
		})
	}

	const maxOps = 18
	for range maxOps {
		if !uatu.Chance(4, 5) {
			break
		}
		k := uatu.Intn(numKeys)
		switch uatu.Intn(6) {
		case 0: // Add High
			mu.Lock()
			if inFlight[k] > 0 {
				dirtyHits++
			}
			ver[k]++
			mu.Unlock()
			q.Add(k, queue.High)
			runtime.Gosched()
		case 1: // Add Low
			mu.Lock()
			if inFlight[k] > 0 {
				dirtyHits++
			}
			ver[k]++
			mu.Unlock()
			q.Add(k, queue.Low)
			runtime.Gosched()
		case 2: // AddAfter
			d := time.Duration(1+uatu.Intn(8)) * time.Millisecond
			mu.Lock()
			ver[k]++
			mu.Unlock()
			q.AddAfter(k, queue.Priority(uatu.Intn(2)), d)
		case 3: // Retry
			mu.Lock()
			ver[k]++
			retryHits++
			mu.Unlock()
			q.Retry(k, queue.High)
		case 4: // RetryAfter + Forget
			if uatu.Bool() {
				q.Forget(k)
			} else {
				mu.Lock()
				ver[k]++
				retryHits++
				mu.Unlock()
				q.RetryAfter(k, queue.High, time.Duration(1+uatu.Intn(5))*time.Millisecond)
			}
		case 5: // Let timers fire and workers drain a step
			time.Sleep(time.Duration(1+uatu.Intn(6)) * time.Millisecond)
		}
	}

	// Wait for all scheduled and queued work to drain.
	waitUntil(t, 5*time.Second, func() bool {
		h, l := q.Len()
		if h != 0 || l != 0 || q.Waiting() != 0 {
			return false
		}
		mu.Lock()
		defer mu.Unlock()
		for k := range numKeys {
			if inFlight[k] != 0 || processedVer[k] < ver[k] {
				return false
			}
		}
		return true
	})

	// Also verify strict priority ordering when no workers are racing:
	// shut down first queue, open a fresh one, enqueue Low then High, and
	// verify High always comes out first.
	q.ShutDown()
	wg.Wait()

	pq := queue.New[int](queue.Options{Jitter: -1})
	pq.Add(1, queue.Low)
	pq.Add(2, queue.High)
	pq.Add(1, queue.High) // upgrade Low -> High
	first, ok1 := pq.Get()
	second, ok2 := pq.Get()
	if !ok1 || !ok2 || first != 2 || second != 1 {
		priorityViol = true
	} else {
		highBeforeLow++
	}
	pq.Done(first)
	pq.Done(second)
	pq.ShutDown()

	mu.Lock()
	defer mu.Unlock()
	uatu.Always(t, "no_concurrent_key_processing", !concurrentViol, "two workers processed the same key concurrently")
	uatu.Always(t, "priority_order", !priorityViol, "High priority key was not dequeued before Low")
	for k := range numKeys {
		uatu.Always(t, "no_lost_wakeup", processedVer[k] == ver[k],
			"key %d processed version %d, want %d", k, processedVer[k], ver[k])
	}
	uatu.Sometimes("dirty_reenqueue_during_processing", dirtyHits > 0)
	uatu.Sometimes("retry_scheduled", retryHits > 0)
	uatu.Sometimes("high_before_low", highBeforeLow > 0)
}

// waitUntil polls cond until it returns true or timeout elapses. Under uatu
// (wasip1/wasm), time.Sleep advances virtual time immediately with zero real
// wall-clock delay.
func waitUntil(t *testing.T, timeout time.Duration, cond func() bool) bool {
	t.Helper()
	deadline := time.Now().Add(timeout)
	for !cond() {
		if time.Now().After(deadline) {
			return false
		}
		time.Sleep(5 * time.Millisecond)
	}
	return true
}
