// Command atefuzz is a deterministic mTLS gRPC workload driver for fuzzing
// multi-replica unmodified go.ate.dev/substrate/cmd/ateapi inside uatu::cluster::Cluster.
package main

import (
	"context"
	"crypto/tls"
	"crypto/x509"
	"flag"
	"fmt"
	"io"
	"math/rand"
	"net/http"
	"os"
	"strings"
	"sync"
	"time"

	ateapi "go.ate.dev/substrate/api/ateapi/v1"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials"
	"google.golang.org/grpc/status"
)

func main() {
	addrsFlag := flag.String("addrs", "10.96.0.2:443,10.96.0.4:443", "comma-separated ateapi gRPC addresses")
	relayAddrFlag := flag.String("relay-addr", "10.96.0.5:8086", "fake-atelet WorkerService relay address")
	modeFlag := flag.String("mode", "default", "workload mode: default, workercache-bug, dst, or actor-dst")
	seedFlag := flag.Int64("seed", 1, "PRNG seed for dst/actor-dst mode")
	opsFlag := flag.Int("ops", 40, "number of random ops for dst/actor-dst mode")
	caPath := flag.String("ca", "/certs/ca.crt", "CA cert PEM")
	certPath := flag.String("cert", "/certs/client.crt", "client cert PEM")
	keyPath := flag.String("key", "/certs/client.key", "client key PEM")
	flag.Parse()

	caPEM, err := os.ReadFile(*caPath)
	if err != nil {
		fatalf("read ca: %v", err)
	}
	pool := x509.NewCertPool()
	if !pool.AppendCertsFromPEM(caPEM) {
		fatalf("invalid ca pem")
	}
	cert, err := tls.LoadX509KeyPair(*certPath, *keyPath)
	if err != nil {
		fatalf("load client keypair: %v", err)
	}
	tlsCfg := &tls.Config{
		MinVersion:   tls.VersionTLS13,
		RootCAs:      pool,
		Certificates: []tls.Certificate{cert},
		ServerName:   "api.ate-system.svc",
	}

	var clients []ateapi.ControlClient
	for _, raw := range strings.Split(*addrsFlag, ",") {
		addr := strings.TrimSpace(raw)
		if addr == "" {
			continue
		}
		conn, err := grpc.NewClient(addr, grpc.WithTransportCredentials(credentials.NewTLS(tlsCfg)))
		if err != nil {
			fatalf("dial %s: %v", addr, err)
		}
		defer conn.Close()
		clients = append(clients, ateapi.NewControlClient(conn))
	}
	if len(clients) == 0 {
		fatalf("no ateapi addresses provided")
	}

	ctx := context.Background()

	// Wait until all ateapi replicas answer ListWorkers cleanly.
	for i, c := range clients {
		for attempt := 0; ; attempt++ {
			rctx, cancel := context.WithTimeout(ctx, 2*time.Second)
			_, err := c.ListWorkers(rctx, &ateapi.ListWorkersRequest{
				Options: &ateapi.ListOptions{PageSize: 10},
			})
			cancel()
			if err == nil {
				_, _ = fmt.Fprintf(os.Stdout, "ATEFUZZ_CONNECTED replica=%d attempt=%d\n", i, attempt)
				break
			}
			if attempt > 60 {
				fatalf("replica %d never became ready: %v", i, err)
			}
			time.Sleep(100 * time.Millisecond)
		}
	}

	switch *modeFlag {
	case "workercache-bug":
		runWorkerCacheBugRepro(ctx, clients[0])
		return
	case "dst":
		runDSTFuzzer(ctx, clients[0], *seedFlag, *opsFlag)
		return
	case "actor-dst":
		runActorDSTFuzzer(ctx, clients, *relayAddrFlag, pool, cert, *seedFlag, *opsFlag)
		return
	}

	c0 := clients[0]
	c1 := clients[len(clients)-1]

	// 1. Concurrent CreateAtespace race across replicas: exactly one OK, one AlreadyExists.
	nsName := "fuzz-ns"
	var wg sync.WaitGroup
	errs := make([]error, 2)
	for i, c := range []ateapi.ControlClient{c0, c1} {
		wg.Add(1)
		go func(idx int, cli ateapi.ControlClient) {
			defer wg.Done()
			_, errs[idx] = cli.CreateAtespace(ctx, &ateapi.CreateAtespaceRequest{
				Atespace: &ateapi.Atespace{
					Metadata: &ateapi.ResourceMetadata{Name: nsName},
				},
			})
		}(i, c)
	}
	wg.Wait()
	checkOneOKOneCode("CreateAtespace race", errs, codes.AlreadyExists)
	_, _ = fmt.Fprintln(os.Stdout, "ATEFUZZ_STEP create_atespace_race=ok")

	// 2. Create ActorTemplate on replica 0, read it on replica 1.
	tmplName := "fuzz-tmpl"
	_, err = c0.CreateActorTemplate(ctx, &ateapi.CreateActorTemplateRequest{
		ActorTemplate: &ateapi.ActorTemplate{
			Metadata: &ateapi.ResourceMetadata{Atespace: nsName, Name: tmplName},
			Containers: []*ateapi.Container{
				{
					Name:  "main",
					Image: "ghcr.io/example/agent@sha256:0000000000000000000000000000000000000000000000000000000000000001",
				},
			},
			Resources: &ateapi.ResourceRequirements{
				Limits: &ateapi.Resources{
					CpuMillicores: 1000,
					MemoryBytes:   512 * 1024 * 1024,
				},
			},
		},
	})
	if err != nil {
		fatalf("CreateActorTemplate: %v", err)
	}
	if _, err := c1.GetActorTemplate(ctx, &ateapi.GetActorTemplateRequest{
		ActorTemplate: &ateapi.ObjectRef{Atespace: nsName, Name: tmplName},
	}); err != nil {
		fatalf("GetActorTemplate on replica 1: %v", err)
	}
	_, _ = fmt.Fprintln(os.Stdout, "ATEFUZZ_STEP template_cross_replica=ok")

	// 3. Concurrent CreateActor + DeleteAtespace (must fail with FailedPrecondition while actors exist).
	actorName := "fuzz-actor-1"
	actor, err := c1.CreateActor(ctx, &ateapi.CreateActorRequest{
		Actor: &ateapi.Actor{
			Metadata:      &ateapi.ResourceMetadata{Atespace: nsName, Name: actorName},
			ActorTemplate: &ateapi.ObjectRef{Atespace: nsName, Name: tmplName},
		},
	})
	if err != nil {
		fatalf("CreateActor: %v", err)
	}
	if _, err := c0.DeleteAtespace(ctx, &ateapi.DeleteAtespaceRequest{
		Atespace: &ateapi.ObjectRef{Name: nsName},
	}); status.Code(err) != codes.FailedPrecondition && status.Code(err) != codes.Aborted {
		fatalf("DeleteAtespace with live actor: got %v, want FailedPrecondition or Aborted", err)
	}
	_, _ = fmt.Fprintln(os.Stdout, "ATEFUZZ_STEP delete_atespace_guard=ok")

	// 4. Concurrent CreateActorEgressPolicy race across replicas.
	for i, c := range []ateapi.ControlClient{c0, c1} {
		wg.Add(1)
		go func(idx int, cli ateapi.ControlClient) {
			defer wg.Done()
			_, errs[idx] = cli.CreateActorEgressPolicy(ctx, &ateapi.CreateActorEgressPolicyRequest{
				Actor: &ateapi.ObjectRef{Atespace: nsName, Name: actorName},
				EgressPolicy: &ateapi.EgressPolicy{
					Metadata: &ateapi.ResourceMetadata{Atespace: nsName, Name: "default"},
				},
			})
		}(i, c)
	}
	wg.Wait()
	checkOneOKOneCode("CreateActorEgressPolicy race", errs, codes.AlreadyExists)
	_, _ = fmt.Fprintln(os.Stdout, "ATEFUZZ_STEP egress_policy_race=ok")

	// 5. Concurrent DrainWorker vs MarkWorkerAvailable race across replicas.
	raceWorker := "fuzz-race-worker"
	_, err = c0.CreateWorker(ctx, &ateapi.CreateWorkerRequest{
		Worker: &ateapi.Worker{
			Metadata:        &ateapi.ResourceMetadata{Name: raceWorker},
			WorkerNamespace: "ate-system",
			WorkerPool:      "fuzz-pool",
			WorkerPod:       "fuzz-pod-1",
			WorkerPodUid:    "00000000-0000-4000-8000-000000000001",
			NodeName:        "sim-node-1",
			WorkerSpiffeId:  "spiffe://cluster.local/ns/ate-system/sa/ateworker",
		},
	})
	if err != nil {
		fatalf("CreateWorker(%s): %v", raceWorker, err)
	}
	if _, err := c1.MarkWorkerAvailable(ctx, &ateapi.MarkWorkerAvailableRequest{
		Worker: &ateapi.ObjectRef{Name: raceWorker},
	}); err != nil {
		fatalf("MarkWorkerAvailable(%s): %v", raceWorker, err)
	}

	// Race DrainWorker on c0 with MarkWorkerUnavailable on c1.
	for i, fn := range []func() error{
		func() error {
			_, e := c0.DrainWorker(ctx, &ateapi.DrainWorkerRequest{
				Worker: &ateapi.ObjectRef{Name: raceWorker},
			})
			return e
		},
		func() error {
			_, e := c1.MarkWorkerUnavailable(ctx, &ateapi.MarkWorkerUnavailableRequest{
				Worker: &ateapi.ObjectRef{Name: raceWorker},
			})
			return e
		},
	} {
		wg.Add(1)
		go func(idx int, f func() error) {
			defer wg.Done()
			errs[idx] = f()
		}(i, fn)
	}
	wg.Wait()
	// Ensure DrainWorker succeeds (retry on Aborted conflict).
	if status.Code(errs[0]) == codes.Aborted {
		if _, err := c0.DrainWorker(ctx, &ateapi.DrainWorkerRequest{
			Worker: &ateapi.ObjectRef{Name: raceWorker},
		}); err != nil {
			fatalf("DrainWorker retry: %v", err)
		}
	} else if errs[0] != nil {
		fatalf("DrainWorker: %v", errs[0])
	}
	// Once DRAINING, MarkWorkerAvailable MUST return FailedPrecondition (monotone!).
	if _, err := c1.MarkWorkerAvailable(ctx, &ateapi.MarkWorkerAvailableRequest{
		Worker: &ateapi.ObjectRef{Name: raceWorker},
	}); status.Code(err) != codes.FailedPrecondition {
		fatalf("BUG: MarkWorkerAvailable on DRAINING worker returned %v, want FailedPrecondition", err)
	}
	if _, err := c0.DeleteWorker(ctx, &ateapi.DeleteWorkerRequest{
		Worker: &ateapi.ObjectRef{Name: raceWorker},
	}); err != nil {
		fatalf("DeleteWorker(%s): %v", raceWorker, err)
	}
	_, _ = fmt.Fprintln(os.Stdout, "ATEFUZZ_STEP worker_drain_monotonicity=ok")

	// 6. Rapid Create -> MarkAvailable -> Delete -> Recreate same worker name within <50ms
	// to stress workercache + worker_outbox across both replicas.
	churnName := "fuzz-churn-worker"
	for round := 0; round < 3; round++ {
		w, err := c0.CreateWorker(ctx, &ateapi.CreateWorkerRequest{
			Worker: &ateapi.Worker{
				Metadata:        &ateapi.ResourceMetadata{Name: churnName},
				WorkerNamespace: "ate-system",
				WorkerPool:      "fuzz-pool",
				WorkerPod:       fmt.Sprintf("churn-pod-%d", round),
				WorkerPodUid:    fmt.Sprintf("00000000-0000-4000-8000-00000000001%d", round),
				NodeName:        "sim-node-1",
				WorkerSpiffeId:  "spiffe://cluster.local/ns/ate-system/sa/ateworker",
			},
		})
		if err != nil {
			fatalf("churn round %d CreateWorker: %v", round, err)
		}
		if _, err := c1.MarkWorkerAvailable(ctx, &ateapi.MarkWorkerAvailableRequest{
			Worker: &ateapi.ObjectRef{Name: churnName},
		}); err != nil {
			fatalf("churn round %d MarkWorkerAvailable: %v", round, err)
		}
		// Delete on c0 with UID precondition.
		if _, err := c0.DeleteWorker(ctx, &ateapi.DeleteWorkerRequest{
			Worker: &ateapi.ObjectRef{Name: churnName},
			Options: &ateapi.DeleteOptions{
				Uid: w.GetMetadata().GetUid(),
			},
		}); err != nil {
			fatalf("churn round %d DeleteWorker: %v", round, err)
		}
	}
	// Wait past outbox poll interval (50ms) and verify churnName is gone on both replicas.
	time.Sleep(120 * time.Millisecond)
	for i, c := range []ateapi.ControlClient{c0, c1} {
		if _, err := c.GetWorker(ctx, &ateapi.GetWorkerRequest{
			Worker: &ateapi.ObjectRef{Name: churnName},
		}); status.Code(err) != codes.NotFound {
			fatalf("churn worker still present on replica %d: %v", i, err)
		}
	}
	_, _ = fmt.Fprintln(os.Stdout, "ATEFUZZ_STEP worker_churn_cross_replica=ok")

	// 7. Concurrent DeleteActor race across replicas: one OK, one NotFound (or Aborted/lease conflict).
	for i, c := range []ateapi.ControlClient{c0, c1} {
		wg.Add(1)
		go func(idx int, cli ateapi.ControlClient) {
			defer wg.Done()
			_, errs[idx] = cli.DeleteActor(ctx, &ateapi.DeleteActorRequest{
				Actor: &ateapi.ObjectRef{Atespace: nsName, Name: actor.GetMetadata().GetName()},
			})
		}(i, c)
	}
	wg.Wait()
	// At least one must succeed; the other must be NotFound, Aborted, or ResourceExhausted (lease conflict).
	okCount := 0
	for _, e := range errs {
		if e == nil {
			okCount++
		} else if c := status.Code(e); c != codes.NotFound && c != codes.Aborted && c != codes.FailedPrecondition {
			fatalf("DeleteActor race unexpected error: %v", e)
		}
	}
	if okCount == 0 {
		fatalf("DeleteActor race: neither succeeded: %v", errs)
	}
	// Clean up template and atespace.
	if _, err := c0.DeleteActorTemplate(ctx, &ateapi.DeleteActorTemplateRequest{
		ActorTemplate: &ateapi.ObjectRef{Atespace: nsName, Name: tmplName},
	}); err != nil {
		fatalf("DeleteActorTemplate: %v", err)
	}
	if _, err := c1.DeleteAtespace(ctx, &ateapi.DeleteAtespaceRequest{
		Atespace: &ateapi.ObjectRef{Name: nsName},
	}); err != nil {
		fatalf("DeleteAtespace cleanup: %v", err)
	}

	_, _ = fmt.Fprintln(os.Stdout, "ATEFUZZ_DONE")
}

func checkOneOKOneCode(op string, errs []error, wantCode codes.Code) {
	okCount := 0
	codeCount := 0
	for _, e := range errs {
		if e == nil {
			okCount++
		} else if status.Code(e) == wantCode || status.Code(e) == codes.Aborted {
			codeCount++
		} else {
			fatalf("%s unexpected error: %v (all=%v)", op, e, errs)
		}
	}
	if okCount != 1 || codeCount != 1 {
		fatalf("%s expected 1 OK + 1 %v, got %v", op, wantCode, errs)
	}
}

func fatalf(format string, args ...any) {
	fmt.Fprintf(os.Stderr, "ATEFUZZ_FATAL: "+format+"\n", args...)
	os.Exit(1)
}

// runWorkerCacheBugRepro reproduces two real bugs in
// go.ate.dev/substrate@v1.0.1/cmd/ateapi/internal/workercache/workercache.go
// (applyEvent lacks a delete tombstone and a Metadata.Uid check):
//  1. Live worker erasure: a delayed outbox Delete(old_uid) wipes out a live
//     recreated worker with the same name (new_uid).
//  2. Zombie resurrection: a delayed outbox Created/Updated replays after
//     publishLocally(Deleted) and resurrects a deleted worker in workercache.
func runWorkerCacheBugRepro(ctx context.Context, c ateapi.ControlClient) {
	metricsURL := "http://10.96.0.2:9090/metrics"

	// --- Proof A: Live worker erasure via UID confusion ---
	w1, err := c.CreateWorker(ctx, &ateapi.CreateWorkerRequest{
		Worker: &ateapi.Worker{
			Metadata:        &ateapi.ResourceMetadata{Name: "wc-worker"},
			WorkerNamespace: "ate-system",
			WorkerPool:      "wc-pool",
			WorkerPod:       "wc-pod-1",
			WorkerPodUid:    "00000000-0000-4000-8000-0000000000a1",
			NodeName:        "sim-node-1",
			WorkerSpiffeId:  "spiffe://cluster.local/ns/ate-system/sa/ateworker",
		},
	})
	if err != nil {
		fatalf("CreateWorker(wc-worker vA): %v", err)
	}
	if _, err := c.MarkWorkerAvailable(ctx, &ateapi.MarkWorkerAvailableRequest{
		Worker: &ateapi.ObjectRef{Name: "wc-worker"},
	}); err != nil {
		fatalf("MarkWorkerAvailable(wc-worker vA): %v", err)
	}
	// Let outbox poll drain Created+Updated(vA).
	time.Sleep(100 * time.Millisecond)
	beforeCached := scrapeCachedWorkers(metricsURL, "wc-pool")
	_, _ = fmt.Fprintf(os.Stdout, "WORKERCACHE_A_BEFORE uid=%s metrics_cached=%d\n", w1.GetMetadata().GetUid(), beforeCached)

	// Delete wc-worker (outbox_count becomes 3; harness pins pg_snapshot_xmin here).
	if _, err := c.DeleteWorker(ctx, &ateapi.DeleteWorkerRequest{
		Worker: &ateapi.ObjectRef{Name: "wc-worker"},
	}); err != nil {
		fatalf("DeleteWorker(wc-worker vA): %v", err)
	}
	// Immediately recreate wc-worker with new UID and mark available.
	w2, err := c.CreateWorker(ctx, &ateapi.CreateWorkerRequest{
		Worker: &ateapi.Worker{
			Metadata:        &ateapi.ResourceMetadata{Name: "wc-worker"},
			WorkerNamespace: "ate-system",
			WorkerPool:      "wc-pool",
			WorkerPod:       "wc-pod-2",
			WorkerPodUid:    "00000000-0000-4000-8000-0000000000a2",
			NodeName:        "sim-node-1",
			WorkerSpiffeId:  "spiffe://cluster.local/ns/ate-system/sa/ateworker",
		},
	})
	if err != nil {
		fatalf("CreateWorker(wc-worker vB): %v", err)
	}
	if _, err := c.MarkWorkerAvailable(ctx, &ateapi.MarkWorkerAvailableRequest{
		Worker: &ateapi.ObjectRef{Name: "wc-worker"},
	}); err != nil {
		fatalf("MarkWorkerAvailable(wc-worker vB): %v", err)
	}
	// Wait >2 outbox poll ticks so delayed Deleted(vA) arrives while vB is behind xmin.
	time.Sleep(150 * time.Millisecond)
	gotLive, err := c.GetWorker(ctx, &ateapi.GetWorkerRequest{Worker: &ateapi.ObjectRef{Name: "wc-worker"}})
	if err != nil {
		fatalf("GetWorker(wc-worker vB): %v", err)
	}
	afterEraseCached := scrapeCachedWorkers(metricsURL, "wc-pool")
	_, _ = fmt.Fprintf(os.Stdout, "WORKERCACHE_A_AFTER created_uid=%s db_uid=%s db_state=%s metrics_cached=%d\n",
		w2.GetMetadata().GetUid(), gotLive.GetMetadata().GetUid(), gotLive.GetStatus().GetState().String(), afterEraseCached)

	// Clean up wc-worker for Proof B (harness unpins xmin once outbox_count >= 6).
	if _, err := c.DeleteWorker(ctx, &ateapi.DeleteWorkerRequest{
		Worker: &ateapi.ObjectRef{Name: "wc-worker"},
	}); err != nil {
		fatalf("DeleteWorker(wc-worker vB): %v", err)
	}
	time.Sleep(150 * time.Millisecond)

	// --- Proof B: Zombie resurrection ---
	// Create + MarkAvailable (outbox_count becomes 8; harness pins xmin right here).
	if _, err := c.CreateWorker(ctx, &ateapi.CreateWorkerRequest{
		Worker: &ateapi.Worker{
			Metadata:        &ateapi.ResourceMetadata{Name: "zombie-w"},
			WorkerNamespace: "ate-system",
			WorkerPool:      "zombie-pool",
			WorkerPod:       "zombie-pod-1",
			WorkerPodUid:    "00000000-0000-4000-8000-0000000000b1",
			NodeName:        "sim-node-1",
			WorkerSpiffeId:  "spiffe://cluster.local/ns/ate-system/sa/ateworker",
		},
	}); err != nil {
		fatalf("CreateWorker(zombie-w): %v", err)
	}
	if _, err := c.MarkWorkerAvailable(ctx, &ateapi.MarkWorkerAvailableRequest{
		Worker: &ateapi.ObjectRef{Name: "zombie-w"},
	}); err != nil {
		fatalf("MarkWorkerAvailable(zombie-w): %v", err)
	}
	// Delete zombie-w immediately (publishLocally deletes it; outbox_count becomes 9, behind xmin).
	if _, err := c.DeleteWorker(ctx, &ateapi.DeleteWorkerRequest{
		Worker: &ateapi.ObjectRef{Name: "zombie-w"},
	}); err != nil {
		fatalf("DeleteWorker(zombie-w): %v", err)
	}
	// Wait >2 outbox poll ticks so Created+Updated(zombie-w) replay from outbox while Deleted is behind xmin.
	time.Sleep(150 * time.Millisecond)
	_, getErr := c.GetWorker(ctx, &ateapi.GetWorkerRequest{Worker: &ateapi.ObjectRef{Name: "zombie-w"}})
	zombieCached := scrapeCachedWorkers(metricsURL, "zombie-pool")
	_, _ = fmt.Fprintf(os.Stdout, "WORKERCACHE_B_AFTER db_err_code=%s metrics_cached=%d\n", status.Code(getErr).String(), zombieCached)
	_, _ = fmt.Fprintln(os.Stdout, "ATEFUZZ_WORKERCACHE_DONE")
}

func scrapeCachedWorkers(metricsURL, pool string) int {
	resp, err := http.Get(metricsURL)
	if err != nil {
		fatalf("GET %s: %v", metricsURL, err)
	}
	defer resp.Body.Close()
	body, err := io.ReadAll(resp.Body)
	if err != nil {
		fatalf("read %s: %v", metricsURL, err)
	}
	total := 0
	for _, line := range strings.Split(string(body), "\n") {
		if strings.HasPrefix(line, "#") || !strings.Contains(line, "ate_workerpool_workers") {
			continue
		}
		if !strings.Contains(line, `="`+pool+`"`) {
			continue
		}
		fields := strings.Fields(line)
		if len(fields) >= 2 {
			var v float64
			if _, err := fmt.Sscanf(fields[len(fields)-1], "%f", &v); err == nil {
				total += int(v)
			}
		}
	}
	return total
}

// runDSTFuzzer executes an unscripted, seed-driven random stream of worker
// lifecycle RPCs against unmodified cmd/ateapi while checking the generic
// single-replica invariant: workercache count (from /metrics) == ListWorkers()
// DB count. It has zero knowledge of workercache internals or outbox counts.
func runDSTFuzzer(ctx context.Context, c ateapi.ControlClient, seed int64, maxOps int) {
	rng := rand.New(rand.NewSource(seed))
	metricsURL := "http://10.96.0.2:9090/metrics"
	const pool = "dst-pool"
	workers := []string{"dst-w-0", "dst-w-1"}
	var history []string

	for step := 0; step < maxOps; step++ {
		name := workers[rng.Intn(len(workers))]
		op := rng.Intn(5)
		var opDesc string
		var err error
		switch op {
		case 0:
			opDesc = fmt.Sprintf("CreateWorker(%s)", name)
			_, err = c.CreateWorker(ctx, &ateapi.CreateWorkerRequest{
				Worker: &ateapi.Worker{
					Metadata:        &ateapi.ResourceMetadata{Name: name},
					WorkerNamespace: "ate-system",
					WorkerPool:      pool,
					WorkerPod:       fmt.Sprintf("%s-pod-%d", name, step),
					WorkerPodUid:    fmt.Sprintf("00000000-0000-4000-8000-%012x", step+1),
					NodeName:        "sim-node-1",
					WorkerSpiffeId:  "spiffe://cluster.local/ns/ate-system/sa/ateworker",
				},
			})
		case 1:
			opDesc = fmt.Sprintf("MarkWorkerAvailable(%s)", name)
			_, err = c.MarkWorkerAvailable(ctx, &ateapi.MarkWorkerAvailableRequest{
				Worker: &ateapi.ObjectRef{Name: name},
			})
		case 2:
			opDesc = fmt.Sprintf("MarkWorkerUnavailable(%s)", name)
			_, err = c.MarkWorkerUnavailable(ctx, &ateapi.MarkWorkerUnavailableRequest{
				Worker: &ateapi.ObjectRef{Name: name},
			})
		case 3:
			opDesc = fmt.Sprintf("DrainWorker(%s)", name)
			_, err = c.DrainWorker(ctx, &ateapi.DrainWorkerRequest{
				Worker: &ateapi.ObjectRef{Name: name},
			})
		case 4:
			opDesc = fmt.Sprintf("DeleteWorker(%s)", name)
			_, err = c.DeleteWorker(ctx, &ateapi.DeleteWorkerRequest{
				Worker: &ateapi.ObjectRef{Name: name},
			})
		}
		history = append(history, fmt.Sprintf("step=%d %s -> %s", step, opDesc, status.Code(err)))

		// Random inter-operation virtual delay (0..90ms).
		if d := rng.Intn(90); d > 0 {
			time.Sleep(time.Duration(d) * time.Millisecond)
		}

		// Generic invariant check: on a single ateapi replica, workercache
		// (published locally on commit + polled via outbox) must agree with
		// the authoritative DB worker list.
		listResp, listErr := c.ListWorkers(ctx, &ateapi.ListWorkersRequest{
			Options: &ateapi.ListOptions{PageSize: 50},
		})
		if listErr != nil {
			continue
		}
		dbCount := 0
		for _, w := range listResp.GetWorkers() {
			if w.GetWorkerPool() == pool {
				dbCount++
			}
		}
		cachedCount := scrapeCachedWorkers(metricsURL, pool)
		if cachedCount != dbCount {
			_, _ = fmt.Fprintf(os.Stdout,
				"DST_INVARIANT_VIOLATION seed=%d step=%d db_count=%d cached_count=%d\n",
				seed, step, dbCount, cachedCount)
			start := len(history) - 10
			if start < 0 {
				start = 0
			}
			for _, h := range history[start:] {
				_, _ = fmt.Fprintf(os.Stdout, "  %s\n", h)
			}
			os.Exit(2)
		}
	}
	_, _ = fmt.Fprintf(os.Stdout, "DST_OK seed=%d ops=%d\n", seed, maxOps)
}

func runActorDSTFuzzer(ctx context.Context, clients []ateapi.ControlClient, relayAddr string, caPool *x509.CertPool, clientCert tls.Certificate, seed int64, maxOps int) {
	c0 := clients[0]

	// 1. Dial ateletsim's WorkerService relay (mTLS) to report worker capacity & sandbox runtimes.
	relayTLS := &tls.Config{
		MinVersion:         tls.VersionTLS13,
		RootCAs:            caPool,
		Certificates:       []tls.Certificate{clientCert},
		InsecureSkipVerify: true, // ateletsim cert carries SPIFFE SAN + PodIdentity, dialed by IP
	}
	relayConn, err := grpc.NewClient(relayAddr, grpc.WithTransportCredentials(credentials.NewTLS(relayTLS)))
	if err != nil {
		fatalf("dial relay %s: %v", relayAddr, err)
	}
	defer relayConn.Close()
	relayCli := ateapi.NewWorkerServiceClient(relayConn)

	// 3. Create atespace + 2 templates (small and large).
	const ns = "actor-dst-ns"
	const pool = "actor-dst-pool"
	if _, err := c0.CreateAtespace(ctx, &ateapi.CreateAtespaceRequest{
		Atespace: &ateapi.Atespace{Metadata: &ateapi.ResourceMetadata{Name: ns}},
	}); err != nil {
		fatalf("CreateAtespace(%s): %v", ns, err)
	}
	templates := []struct {
		name string
		cpu  int64
		mem  int64
	}{
		{"tmpl-small", 500, 256 << 20},
		{"tmpl-large", 1500, 512 << 20},
	}
	for _, t := range templates {
		if _, err := c0.CreateActorTemplate(ctx, &ateapi.CreateActorTemplateRequest{
			ActorTemplate: &ateapi.ActorTemplate{
				Metadata: &ateapi.ResourceMetadata{Atespace: ns, Name: t.name},
				Containers: []*ateapi.Container{{
					Name:  "main",
					Image: "ghcr.io/example/agent@sha256:0000000000000000000000000000000000000000000000000000000000000001",
				}},
				Resources: &ateapi.ResourceRequirements{
					Limits: &ateapi.Resources{
						CpuMillicores: t.cpu,
						MemoryBytes:   t.mem,
					},
				},
			},
		}); err != nil {
			fatalf("CreateActorTemplate(%s): %v", t.name, err)
		}
	}

	// 4. Create & register 2 workers (named by their pod UID, matching ateletsim's epoch map).
	workerIDs := []string{
		"00000000-0000-4000-8000-000000000101",
		"00000000-0000-4000-8000-000000000102",
	}
	for i, wid := range workerIDs {
		if err := registerWorkerOnRelay(ctx, c0, relayCli, wid, pool, fmt.Sprintf("dst-worker-pod-%d", i)); err != nil {
			fatalf("initial %v", err)
		}
	}
	_, _ = fmt.Fprintln(os.Stdout, "ACTOR_DST_REGISTERED_WORKERS")
	// Let ateapi's AteletInformer & workercache observe both workers and the atelet pod.
	time.Sleep(150 * time.Millisecond)

	// 5. Run unscripted concurrent randomized actor-lifecycle operations + invariant checks.
	rng := rand.New(rand.NewSource(seed))
	actorNames := []string{"actor-0", "actor-1", "actor-2"}
	var (
		mu         sync.Mutex
		history    []string
		resumesOK  int
		suspendsOK int
		revertsOK  int
		updatesOK  int
		deletesOK  int
		wDeletesOK int
	)

	for step := 0; step < maxOps; step++ {
		// Launch 2 concurrent operations per step to exercise races (e.g. Resume vs Delete,
		// Suspend vs Revert, UpdateActor vs Resume, DeleteWorker while actors are active).
		var wg sync.WaitGroup
		type chosenOp struct {
			cliIdx int
			actor  string
			op     int
			tmpl   string
			wIdx   int
		}
		ops := make([]chosenOp, 2)
		for j := 0; j < 2; j++ {
			ops[j] = chosenOp{
				cliIdx: rng.Intn(len(clients)),
				actor:  actorNames[rng.Intn(len(actorNames))],
				op:     rng.Intn(10),
				tmpl:   templates[rng.Intn(len(templates))].name,
				wIdx:   rng.Intn(len(workerIDs)),
			}
		}
		for _, co := range ops {
			wg.Add(1)
			go func(co chosenOp) {
				defer wg.Done()
				cli := clients[co.cliIdx]
				ref := &ateapi.ObjectRef{Atespace: ns, Name: co.actor}
				rctx, cancel := context.WithTimeout(ctx, 45*time.Second)
				defer cancel()
				var desc string
				var err error
				switch co.op {
				case 0, 1:
					desc = fmt.Sprintf("CreateActor(%s,%s)", co.actor, co.tmpl)
					_, err = cli.CreateActor(rctx, &ateapi.CreateActorRequest{
						Actor: &ateapi.Actor{
							Metadata:      &ateapi.ResourceMetadata{Atespace: ns, Name: co.actor},
							ActorTemplate: &ateapi.ObjectRef{Atespace: ns, Name: co.tmpl},
						},
					})
				case 2, 3:
					desc = fmt.Sprintf("ResumeActor(%s)", co.actor)
					_, err = cli.ResumeActor(rctx, &ateapi.ResumeActorRequest{Actor: ref})
					if err == nil {
						mu.Lock()
						resumesOK++
						mu.Unlock()
					}
				case 4, 5:
					desc = fmt.Sprintf("SuspendActor(%s)", co.actor)
					_, err = cli.SuspendActor(rctx, &ateapi.SuspendActorRequest{Actor: ref})
					if err == nil {
						mu.Lock()
						suspendsOK++
						mu.Unlock()
					}
				case 6:
					desc = fmt.Sprintf("RevertActor(%s)", co.actor)
					_, err = cli.RevertActor(rctx, &ateapi.RevertActorRequest{Actor: ref})
					if err == nil {
						mu.Lock()
						revertsOK++
						mu.Unlock()
					}
				case 7:
					desc = fmt.Sprintf("UpdateActor(%s->%s)", co.actor, co.tmpl)
					if cur, gerr := cli.GetActor(rctx, &ateapi.GetActorRequest{Actor: ref}); gerr != nil {
						err = gerr
					} else {
						cur.ActorTemplate = &ateapi.ObjectRef{Atespace: ns, Name: co.tmpl}
						_, err = cli.UpdateActor(rctx, &ateapi.UpdateActorRequest{Actor: cur})
						if err == nil {
							mu.Lock()
							updatesOK++
							mu.Unlock()
						}
					}
				case 8:
					desc = fmt.Sprintf("DeleteActor(%s)", co.actor)
					_, err = cli.DeleteActor(rctx, &ateapi.DeleteActorRequest{Actor: ref})
					if err == nil {
						mu.Lock()
						deletesOK++
						mu.Unlock()
					}
				case 9:
					wid := workerIDs[co.wIdx]
					desc = fmt.Sprintf("BounceWorker(%s)", wid[len(wid)-4:])
					_, err = cli.DeleteWorker(rctx, &ateapi.DeleteWorkerRequest{
						Worker: &ateapi.ObjectRef{Name: wid},
					})
					if err == nil {
						mu.Lock()
						wDeletesOK++
						mu.Unlock()
						err = registerWorkerOnRelay(rctx, c0, relayCli, wid, pool, fmt.Sprintf("dst-worker-pod-%d-%d", co.wIdx, step))
					}
				}
				mu.Lock()
				history = append(history, fmt.Sprintf("step=%d r=%d %s -> %s", step, co.cliIdx, desc, status.Code(err)))
				if status.Code(err) == codes.Internal {
					_, _ = fmt.Fprintf(os.Stdout, "ACTOR_DST_INTERNAL_ERR seed=%d step=%d r=%d op=%s err=%v\n", seed, step, co.cliIdx, desc, err)
				}
				mu.Unlock()
			}(co)
		}
		wg.Wait()

		if d := rng.Intn(40); d > 0 {
			time.Sleep(time.Duration(d) * time.Millisecond)
		}

		// Generic safety invariant check on every step.
		checkActorInvariants(ctx, clients[step%len(clients)], ns, pool, seed, step, history)
	}

	// 6. Quiescence check: advance virtual clock past the 30s PostgreSQL lease TTL
	// so any lease orphaned by a cold ateapi restart expires naturally, then delete
	// all remaining actors and verify zero leaked worker capacity!
	time.Sleep(32 * time.Second)
	for _, a := range actorNames {
		var lastErr error
		for attempt := 0; attempt < 20; attempt++ {
			cli := clients[attempt%len(clients)]
			_, lastErr = cli.DeleteActor(ctx, &ateapi.DeleteActorRequest{
				Actor: &ateapi.ObjectRef{Atespace: ns, Name: a},
			})
			if lastErr == nil || status.Code(lastErr) == codes.NotFound {
				lastErr = nil
				break
			}
			time.Sleep(50 * time.Millisecond)
		}
		if lastErr != nil {
			reportActorViolation("undeletable_actor", seed, maxOps, fmt.Sprintf("actor=%s err=%v", a, lastErr), history)
		}
	}
	var wList *ateapi.ListWorkersResponse
	for attempt := 0; attempt < 10; attempt++ {
		cli := clients[attempt%len(clients)]
		wList, err = cli.ListWorkers(ctx, &ateapi.ListWorkersRequest{Options: &ateapi.ListOptions{PageSize: 50}})
		if err == nil {
			break
		}
		time.Sleep(50 * time.Millisecond)
	}
	if err != nil {
		fatalf("final ListWorkers: %v", err)
	}
	for _, w := range wList.GetWorkers() {
		if w.GetWorkerPool() != pool {
			continue
		}
		alloc := w.GetStatus().GetAllocated()
		if alloc.GetActors() != 0 || alloc.GetCpuMillicores() != 0 || alloc.GetMemoryBytes() != 0 {
			reportActorViolation("leaked_capacity", seed, maxOps, fmt.Sprintf("worker=%s alloc=%s", w.GetMetadata().GetName(), alloc.String()), history)
		}
	}

	_, _ = fmt.Fprintf(os.Stdout,
		"ACTOR_DST_DONE seed=%d ops=%d resumes=%d suspends=%d reverts=%d updates=%d deletes=%d w_bounces=%d\n",
		seed, maxOps, resumesOK, suspendsOK, revertsOK, updatesOK, deletesOK, wDeletesOK)
}

func checkActorInvariants(ctx context.Context, c ateapi.ControlClient, ns, pool string, seed int64, step int, history []string) {
	wResp, err := c.ListWorkers(ctx, &ateapi.ListWorkersRequest{Options: &ateapi.ListOptions{PageSize: 50}})
	if err != nil {
		return
	}
	liveWorkers := make(map[string]*ateapi.Worker)
	for _, w := range wResp.GetWorkers() {
		if w.GetWorkerPool() != pool {
			continue
		}
		liveWorkers[w.GetMetadata().GetName()] = w
		capRes := w.GetStatus().GetCapacity()
		alloc := w.GetStatus().GetAllocated()
		if alloc.GetActors() < 0 || alloc.GetCpuMillicores() < 0 || alloc.GetMemoryBytes() < 0 {
			reportActorViolation("negative_allocation", seed, step, fmt.Sprintf("worker=%s alloc=%s", w.GetMetadata().GetName(), alloc.String()), history)
		}
		if capRes != nil && (alloc.GetActors() > capRes.GetActors() ||
			alloc.GetCpuMillicores() > capRes.GetCpuMillicores() ||
			alloc.GetMemoryBytes() > capRes.GetMemoryBytes()) {
			reportActorViolation("over_capacity", seed, step, fmt.Sprintf("worker=%s alloc=%s cap=%s", w.GetMetadata().GetName(), alloc.String(), capRes.String()), history)
		}
	}

	aResp, err := c.ListActors(ctx, &ateapi.ListActorsRequest{Atespace: ns, Options: &ateapi.ListOptions{PageSize: 50}})
	if err != nil {
		return
	}
	for _, a := range aResp.GetActors() {
		st := a.GetStatus().GetState()
		if a.GetMetadata().GetDeleteTime() != nil && st == ateapi.ActorState_ACTOR_STATE_RUNNING {
			reportActorViolation("deleting_actor_running", seed, step, fmt.Sprintf("actor=%s state=%s delete_time=%s", a.GetMetadata().GetName(), st, a.GetMetadata().GetDeleteTime()), history)
		}
		if st == ateapi.ActorState_ACTOR_STATE_RUNNING {
			wName := a.GetStatus().GetWorkerAssignment().GetWorker().GetName()
			if wName == "" {
				reportActorViolation("running_without_worker", seed, step, fmt.Sprintf("actor=%s", a.GetMetadata().GetName()), history)
			} else if _, ok := liveWorkers[wName]; !ok {
				reportActorViolation("running_on_missing_worker", seed, step, fmt.Sprintf("actor=%s worker=%s", a.GetMetadata().GetName(), wName), history)
			}
		}
	}
}

func reportActorViolation(kind string, seed int64, step int, detail string, history []string) {
	_, _ = fmt.Fprintf(os.Stdout, "ACTOR_DST_INVARIANT_VIOLATION kind=%s seed=%d step=%d %s\n", kind, seed, step, detail)
	start := len(history) - 12
	if start < 0 {
		start = 0
	}
	for _, h := range history[start:] {
		_, _ = fmt.Fprintf(os.Stdout, "  %s\n", h)
	}
	os.Exit(2)
}

func registerWorkerOnRelay(ctx context.Context, ctrl ateapi.ControlClient, relay ateapi.WorkerServiceClient, workerID, pool, podName string) error {
	if _, err := ctrl.CreateWorker(ctx, &ateapi.CreateWorkerRequest{
		Worker: &ateapi.Worker{
			Metadata:        &ateapi.ResourceMetadata{Name: workerID},
			WorkerNamespace: "ate-system",
			WorkerPool:      pool,
			WorkerPod:       podName,
			WorkerPodUid:    workerID,
			NodeName:        "sim-node-1",
			WorkerSpiffeId:  "spiffe://cluster.local/ns/ate-system/sa/ateworker",
		},
	}); err != nil && status.Code(err) != codes.AlreadyExists {
		return fmt.Errorf("CreateWorker(%s): %w", workerID, err)
	}
	if _, err := ctrl.MarkWorkerAvailable(ctx, &ateapi.MarkWorkerAvailableRequest{
		Worker: &ateapi.ObjectRef{Name: workerID},
	}); err != nil {
		return fmt.Errorf("MarkWorkerAvailable(%s): %w", workerID, err)
	}
	ref := &ateapi.ObjectRef{Name: workerID}
	var epoch int64
	for attempt := 0; attempt < 10; attempt++ {
		epResp, err := relay.AcquireWorkerEpoch(ctx, &ateapi.AcquireWorkerEpochRequest{Worker: ref})
		if err == nil {
			epoch = epResp.GetEpoch()
			break
		}
		if attempt == 9 {
			return fmt.Errorf("AcquireWorkerEpoch(%s): %w", workerID, err)
		}
		time.Sleep(30 * time.Millisecond)
	}
	for attempt := 0; attempt < 5; attempt++ {
		_, err := relay.RegisterWorker(ctx, &ateapi.RegisterWorkerRequest{
			Worker: ref,
			Epoch:  epoch,
			Ips:    []string{"10.96.0.5"},
			Capacity: &ateapi.WorkerResources{
				Actors:        2,
				CpuMillicores: 1500,
				MemoryBytes:   1 << 30,
			},
		})
		if err == nil {
			break
		}
		if status.Code(err) != codes.Aborted || attempt == 4 {
			return fmt.Errorf("RegisterWorker(%s): %w", workerID, err)
		}
		time.Sleep(20 * time.Millisecond)
	}
	for attempt := 0; attempt < 5; attempt++ {
		_, err := relay.SetWorkerSandboxRuntimes(ctx, &ateapi.SetWorkerSandboxRuntimesRequest{
			Worker: ref,
			Epoch:  epoch,
			SandboxClasses: []*ateapi.WorkerSandboxClass{{
				SandboxClass: "gvisor",
				DefaultRuntime: &ateapi.WorkerSandboxRuntime{
					Version: &ateapi.VersionedSandboxCompat{
						SchemaVersion: "v1",
						Attributes: []*ateapi.AttributeEntry{
							{Key: "architecture", Value: "amd64"},
							{Key: "sandbox_bundle_hash", Value: "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},
						},
					},
				},
			}},
		})
		if err == nil {
			return nil
		}
		if status.Code(err) != codes.Aborted || attempt == 4 {
			return fmt.Errorf("SetWorkerSandboxRuntimes(%s): %w", workerID, err)
		}
		time.Sleep(20 * time.Millisecond)
	}
	return nil
}
