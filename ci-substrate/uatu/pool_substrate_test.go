package uatu

import (
	"context"
	"fmt"
	"net/http"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	longrunning "cloud.google.com/go/longrunning/autogen/longrunningpb"
	repb "github.com/bazelbuild/remote-apis/build/bazel/remote/execution/v2"
	ateapi "go.ate.dev/substrate/api/ateapi/v1"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/metadata"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/known/anypb"

	workerv1 "github.com/imjasonh/playground/ci-substrate/api/worker/v1"
	"github.com/imjasonh/playground/ci-substrate/internal/actioncache"
	"github.com/imjasonh/playground/ci-substrate/internal/actorpool"
	"github.com/imjasonh/playground/ci-substrate/internal/blob"
	"github.com/imjasonh/playground/ci-substrate/internal/digest"
	ciexec "github.com/imjasonh/playground/ci-substrate/internal/exec"
	"github.com/imjasonh/playground/ci-substrate/internal/platform"
	"github.com/imjasonh/playground/ci-substrate/internal/substrate"
	"github.com/imjasonh/playground/ci-substrate/internal/tenant"
	"github.com/imjasonh/playground/ci-substrate/internal/workerpool"
	uatu "github.com/imjasonh/playground/uatu/go"
)

const testEgressPolicyYAML = `
rules:
  - http:
      hostnames:
        - cas.ci-substrate.svc.cluster.local
      ports:
        all: {}
`

// inProcExecuteStream captures Execute / WaitExecution server stream messages
// in-process without TCP sockets.
type inProcExecuteStream struct {
	grpc.ServerStream
	ctx  context.Context // pasta:ignore
	mu   sync.Mutex
	ops  []*longrunning.Operation
	done chan struct{}
}

func newInProcExecuteStream(ctx context.Context) *inProcExecuteStream {
	return &inProcExecuteStream{ctx: ctx, done: make(chan struct{})}
}

func (s *inProcExecuteStream) Context() context.Context { return s.ctx }

func (s *inProcExecuteStream) Send(op *longrunning.Operation) error {
	s.mu.Lock()
	s.ops = append(s.ops, op)
	s.mu.Unlock()
	return nil
}

func (s *inProcExecuteStream) last() *longrunning.Operation {
	s.mu.Lock()
	defer s.mu.Unlock()
	if len(s.ops) == 0 {
		return nil
	}
	return s.ops[len(s.ops)-1]
}

func incomingTenantCtx(ctx context.Context, tok string) context.Context {
	return metadata.NewIncomingContext(ctx, metadata.Pairs(tenant.MetadataKey, tok))
}

// schedulerQueue adapts *ciexec.Scheduler to actorpool.Queue, PlatformQueue,
// and DirtyCleaner the same way cmd/pool does over gRPC.
type schedulerQueue struct {
	sched     *ciexec.Scheduler
	token     string
	instances []string
}

func (q *schedulerQueue) Status(ctx context.Context) (int, []string, error) {
	byPlatform, busy, _, err := q.StatusByPlatform(ctx)
	if err != nil {
		return 0, nil, err
	}
	return byPlatform[""], busy, nil
}

func (q *schedulerQueue) StatusByPlatform(ctx context.Context) (map[string]int, []string, []string, error) {
	resp, err := q.sched.Status(incomingTenantCtx(ctx, q.token), &workerv1.StatusRequest{InstanceNames: q.instances})
	if err != nil {
		return nil, nil, nil, err
	}
	out := make(map[string]int, len(resp.GetQueuedByPlatform()))
	for k, v := range resp.GetQueuedByPlatform() {
		out[k] = int(v)
	}
	if _, ok := out[""]; !ok && resp.GetQueued() > 0 {
		out[""] = int(resp.GetQueued())
	}
	return out, resp.GetBusyBotIds(), resp.GetDirtyBotIds(), nil
}

func (q *schedulerQueue) ClearDirty(ctx context.Context, botID string) error {
	_, err := q.sched.ClearDirty(incomingTenantCtx(ctx, q.token), &workerv1.ClearDirtyRequest{
		BotId:         botID,
		InstanceNames: q.instances,
	})
	return err
}

func (q *schedulerQueue) Watch(ctx context.Context, _ func()) error {
	<-ctx.Done()
	return ctx.Err()
}

// putAction stores a minimal RBE Action in blobs with the given platform spec
// and salt so each submitted action has a distinct digest.
func putAction(blobs *blob.Store, salt string, spec platform.Spec, doNotCache bool) (*repb.Digest, error) {
	var props []*repb.Platform_Property
	if spec.Env != "" {
		props = append(props, &repb.Platform_Property{Name: platform.PropEnv, Value: spec.Env})
	}
	if spec.Isolation != "" {
		props = append(props, &repb.Platform_Property{Name: platform.PropIsolation, Value: spec.Isolation})
	}
	cmdBytes := []byte("cmd-" + salt)
	cmdDigest := digest.FromBytes(cmdBytes)
	if err := blobs.Put(cmdDigest, cmdBytes); err != nil {
		return nil, err
	}
	act := &repb.Action{
		CommandDigest: cmdDigest,
		DoNotCache:    doNotCache,
	}
	if len(props) > 0 {
		act.Platform = &repb.Platform{Properties: props}
	}
	raw, err := proto.Marshal(act)
	if err != nil {
		return nil, err
	}
	d := digest.FromBytes(raw)
	if err := blobs.Put(d, raw); err != nil {
		return nil, err
	}
	return d, nil
}

// TestUatuPoolSubstrateLifecycle runs a full closed-loop deterministic
// simulation of ci-substrate's real actorpool.Pool, substrate.Actors,
// workerpool.Scaler, and exec.Scheduler on top of simulated Agent Substrate
// (ateapi) and Kubernetes (WorkerPool /scale + Worker Pods).
func TestUatuPoolSubstrateLifecycle(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	const (
		atespace    = "tenant-a"
		tokenA      = "tok-a"
		prefix      = "ci-runner-"
		defaultTmpl = "ci-runner"
		envTmpl     = "ci-runner-env"
		basePool    = "ate-system/base"
		burstPool   = "ci-substrate-workers/ci-runner"
	)

	warm := uatu.IntRange(0, 2)
	maxActors := warm + uatu.IntRange(2, 4)
	baseSlots := uatu.IntRange(1, 2)
	actorsPerWorker := uatu.IntRange(1, 2)
	maxWorkers := uatu.IntRange(2, 3)

	cluster := newSimCluster(atespace, defaultTmpl, envTmpl, basePool, burstPool, baseSlots, actorsPerWorker)
	cluster.faults = simFaults{
		enabled:             true,
		k8sErrorChance:      15,
		ateErrorChance:      12,
		egressFailChance:    15,
		resumeFailChance:    10,
		actorCrashChance:    8,
		workerPreemptChance: 6,
		asyncTransitionMax:  2,
		podStartupMaxTicks:  2,
		listPageSize:        uatu.IntRange(1, 3),
		preferBasePlacement: uatu.Bool(),
	}

	ctrlClient := &simControlClient{cluster: cluster}
	// NewActors verifies template existence once at startup (without faults).
	ctrlClient.allowNoFaults = true
	actors, err := substrate.NewActors(ctx, ctrlClient, atespace, defaultTmpl, []byte(testEgressPolicyYAML))
	if err != nil {
		t.Fatalf("NewActors: %v", err)
	}
	actors.SetEnvTemplate(envTmpl)
	ctrlClient.allowNoFaults = false

	scaler, err := workerpool.NewWithClient(
		&http.Client{Transport: cluster},
		"k8s.internal", "443",
		cluster.clientToken,
		burstPool,
	)
	if err != nil {
		t.Fatalf("workerpool.NewWithClient: %v", err)
	}

	blobs := blob.NewMemoryStore()
	ac := actioncache.NewMemoryStore()
	tenants := tenant.NewRegistry()
	tenants.Allow(tokenA, atespace)
	sched := ciexec.New(blobs, ac, tenants, 2*time.Second, nil)
	go sched.Run(ctx)

	now := time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC)
	idleAfter := 20 * time.Second
	nextActorNum := 0

	newPool := func() *actorpool.Pool {
		ctrlClient.allowNoFaults = true
		a, err := substrate.NewActors(ctx, ctrlClient, atespace, defaultTmpl, []byte(testEgressPolicyYAML))
		if err != nil {
			t.Fatalf("NewActors: %v", err)
		}
		a.SetEnvTemplate(envTmpl)
		ctrlClient.allowNoFaults = false

		p, err := actorpool.New(actorpool.Config{
			Actors:    a,
			Queue:     &schedulerQueue{sched: sched, token: tokenA, instances: []string{atespace}},
			Prefix:    prefix,
			Warm:      warm,
			Max:       maxActors,
			IdleAfter: idleAfter,
			Now:       func() time.Time { return now },
			NewName: func() string {
				nextActorNum++
				return fmt.Sprintf("%s%04d", prefix, nextActorNum)
			},
			Burst: &actorpool.Burst{
				Workers:         scaler,
				Name:            burstPool,
				BaseSlots:       baseSlots,
				ActorsPerWorker: actorsPerWorker,
				MaxWorkers:      maxWorkers,
			},
		})
		if err != nil {
			t.Fatalf("actorpool.New: %v", err)
		}
		return p
	}
	pool := newPool()

	type trackedExec struct {
		salt   string
		stream *inProcExecuteStream
		errCh  chan error
	}
	var submitted []*trackedExec

	// Track in-flight leased jobs per running actor (botID -> jobID + ticks left).
	type leasedJob struct {
		jobID     string
		ticksLeft int
		clean     bool
	}
	activeLeases := map[string]*leasedJob{}
	// Track the revertGen at which each clean-isolation actor completed its
	// last job; it must reach a strictly higher revertGen (or be replaced)
	// before leasing another job.
	cleanCompletedGen := map[string]int{}
	var poolRestarted bool

	submitJob := func(salt string, spec platform.Spec) {
		d, err := putAction(blobs, salt, spec, true)
		if err != nil {
			t.Fatalf("putAction: %v", err)
		}
		st := newInProcExecuteStream(incomingTenantCtx(ctx, tokenA))
		errCh := make(chan error, 1)
		go func() {
			errCh <- sched.Execute(&repb.ExecuteRequest{
				InstanceName:    atespace,
				ActionDigest:    d,
				SkipCacheLookup: true,
			}, st)
		}()
		// Yield once so Execute registers the job in the scheduler queue.
		time.Sleep(time.Millisecond)
		submitted = append(submitted, &trackedExec{salt: salt, stream: st, errCh: errCh})
	}

	stepRunners := func() {
		running := cluster.runningActorNames()
		runningSet := map[string]bool{}
		for _, name := range running {
			runningSet[name] = true
		}
		// Drop local runner state for any actor that stopped/crashed.
		for botID := range activeLeases {
			if !runningSet[botID] {
				delete(activeLeases, botID)
			}
		}

		// Check scheduler dirty list so clean-isolation runners don't lease
		// again while waiting to be reverted (just like real cmd/runner).
		statusResp, _ := sched.Status(incomingTenantCtx(ctx, tokenA), &workerv1.StatusRequest{InstanceNames: []string{atespace}})
		dirtySet := map[string]bool{}
		for _, id := range statusResp.GetDirtyBotIds() {
			dirtySet[id] = true
		}

		for _, botID := range running {
			if lj, busy := activeLeases[botID]; busy {
				if lj.ticksLeft > 0 {
					lj.ticksLeft--
					_, _ = sched.Heartbeat(incomingTenantCtx(ctx, tokenA), &workerv1.HeartbeatRequest{
						BotId: botID,
						JobId: lj.jobID,
					})
					continue
				}
				arAny, _ := anypb.New(&repb.ActionResult{ExitCode: 0})
				_, _ = sched.Complete(incomingTenantCtx(ctx, tokenA), &workerv1.CompleteRequest{
					BotId:        botID,
					JobId:        lj.jobID,
					ActionResult: arAny,
				})
				delete(activeLeases, botID)
				if lj.clean {
					cluster.mu.Lock()
					if a, ok := cluster.actors[botID]; ok {
						cleanCompletedGen[botID] = a.revertGen
					}
					cluster.mu.Unlock()
					if cluster.faults.enabled && uatu.Chance(1, 3) {
						// Simulate clean-isolation runner exiting after one action
						// (which Substrate reports as CRASHED so pool reverts it).
						cluster.crashActor(botID)
					}
				}
				continue
			}
			if dirtySet[botID] {
				continue
			}
			spec, _ := platform.ParseActorName(prefix, botID)
			lctx, lcancel := context.WithTimeout(incomingTenantCtx(ctx, tokenA), time.Millisecond)
			lresp, lerr := sched.Lease(lctx, &workerv1.LeaseRequest{
				BotId:         botID,
				InstanceNames: []string{atespace},
				PlatformKey:   spec.Key(),
			})
			lcancel()
			if lerr == nil && lresp.GetJob() != nil {
				if lastGen, ranBefore := cleanCompletedGen[botID]; ranBefore {
					cluster.mu.Lock()
					curGen := -1
					if a, ok := cluster.actors[botID]; ok {
						curGen = a.revertGen
					}
					cluster.mu.Unlock()
					uatu.Always(t, "clean_isolation_single_use", curGen > lastGen,
						"clean-isolation actor %s leased a second job at revertGen=%d (last completed at %d)", botID, curGen, lastGen)
				}
				ticks := 0
				if cluster.faults.enabled {
					ticks = uatu.Intn(2)
				}
				activeLeases[botID] = &leasedJob{
					jobID:     lresp.GetJob().GetId(),
					ticksLeft: ticks,
					clean:     spec.Isolation == platform.IsolationClean,
				}
			}
		}
	}

	reconcileAndCheckBusy := func(phase string) error {
		stBefore, _ := sched.Status(incomingTenantCtx(ctx, tokenA), &workerv1.StatusRequest{InstanceNames: []string{atespace}})
		var runningBusy []string
		cluster.mu.Lock()
		for _, botID := range stBefore.GetBusyBotIds() {
			if a, ok := cluster.actors[botID]; ok && a.state == ateapi.ActorState_ACTOR_STATE_RUNNING {
				runningBusy = append(runningBusy, botID)
			}
		}
		cluster.mu.Unlock()
		err := pool.Reconcile(ctx)
		cluster.mu.Lock()
		for _, botID := range runningBusy {
			if a, ok := cluster.actors[botID]; ok {
				uatu.Always(t, "never_suspend_or_delete_busy_actor",
					a.state != ateapi.ActorState_ACTOR_STATE_SUSPENDING && a.state != ateapi.ActorState_ACTOR_STATE_SUSPENDED && a.state != ateapi.ActorState_ACTOR_STATE_DELETING && a.state != ateapi.ActorState_ACTOR_STATE_REVERTING,
					"%s: running busy actor %s moved to %v during Reconcile", phase, botID, a.state)
			}
		}
		cluster.mu.Unlock()
		return err
	}

	checkInvariants := func(phase string) {
		slotErr := cluster.checkWorkerSlots()
		uatu.Always(t, "worker_slots_consistent", slotErr == "", "%s: %s", phase, slotErr)

		cluster.mu.Lock()
		defer cluster.mu.Unlock()

		uatu.Always(t, "no_foreign_actor_touched", cluster.touchedForeignActor == "",
			"%s: touched foreign actor %s", phase, cluster.touchedForeignActor)
		uatu.Always(t, "no_actor_name_reuse", cluster.reusedActorName == "",
			"%s: reused deleted actor name %s", phase, cluster.reusedActorName)
		uatu.Always(t, "no_scale_down_while_occupied", !cluster.scaleDownWhileOccupied,
			"%s: burst WorkerPool scaled down while occupied by an owned actor", phase)
		uatu.Always(t, "no_actor_ran_without_egress_policy", cluster.ranWithoutEgressPolicy == "",
			"%s: actor %s resumed/ran without egress policy", phase, cluster.ranWithoutEgressPolicy)
		uatu.Always(t, "tag_uses_env_template", cluster.wrongTemplateForTag == "",
			"%s: tag-cloned actor %s used wrong template", phase, cluster.wrongTemplateForTag)
		uatu.Always(t, "burst_replicas_bounded", cluster.burstReplicas >= 0 && cluster.burstReplicas <= maxWorkers,
			"%s: burstReplicas=%d outside [0,%d]", phase, cluster.burstReplicas, maxWorkers)

		ownedNonCrashed := 0
		for name, a := range cluster.actors {
			if !strings.HasPrefix(name, prefix) {
				continue
			}
			if a.state != ateapi.ActorState_ACTOR_STATE_CRASHED && a.state != ateapi.ActorState_ACTOR_STATE_DELETING {
				ownedNonCrashed++
			}
		}
		uatu.Always(t, "owned_actors_bounded", ownedNonCrashed <= maxActors,
			"%s: ownedNonCrashed=%d > max=%d", phase, ownedNonCrashed, maxActors)
	}

	platforms := []platform.Spec{
		{},
		{Env: "warm-go"},
		{Isolation: platform.IsolationClean},
		{Env: "warm-go", Isolation: platform.IsolationClean},
	}

	// Active phase: submit work across platforms, inject faults, rotate K8s
	// token, occasionally restart cmd/pool, reconcile pool, and step K8s +
	// Substrate + runners.
	jobSeq := 0
	tokenGen := 0
	for step := 0; step < 30 && uatu.Chance(4, 5); step++ {
		if uatu.Chance(2, 3) {
			burst := uatu.IntRange(1, 3)
			for range burst {
				jobSeq++
				spec := uatu.Pick(platforms)
				submitJob(fmt.Sprintf("step%d-job%d", step, jobSeq), spec)
			}
		}
		if uatu.Chance(1, 8) {
			tokenGen++
			cluster.rotateK8sToken(tokenGen)
		}
		if uatu.Chance(1, 12) {
			pool = newPool()
			poolRestarted = true
		}
		now = now.Add(time.Duration(uatu.IntRange(1, 8)) * time.Second)
		cluster.stepK8sAndSubstrate()
		_ = reconcileAndCheckBusy(fmt.Sprintf("step-%d", step))
		stepRunners()
		// Let scheduler lease expiry ticker advance if any actor crashed mid-job.
		time.Sleep(600 * time.Millisecond)
		checkInvariants(fmt.Sprintf("step-%d", step))
	}

	// Quiet / drain phase: disable faults and verify every submitted action
	// completes and the pool settles back to Warm suspended actors + 0 burst workers.
	cluster.mu.Lock()
	cluster.faults.enabled = false
	cluster.k8sClientToken = cluster.k8sServerToken
	cluster.mu.Unlock()

	allDone := func() bool {
		for _, te := range submitted {
			op := te.stream.last()
			if op == nil || !op.GetDone() {
				return false
			}
		}
		return true
	}

	for tick := 0; tick < 80; tick++ {
		now = now.Add(5 * time.Second)
		cluster.stepK8sAndSubstrate()
		if err := reconcileAndCheckBusy(fmt.Sprintf("drain-%d", tick)); err != nil {
			// A resume may still see ResourceExhausted while a newly scaled
			// burst worker is starting.
			if tick > 60 {
				t.Fatalf("drain tick %d: unexpected Reconcile error: %v", tick, err)
			}
		}
		stepRunners()
		time.Sleep(600 * time.Millisecond)
		checkInvariants(fmt.Sprintf("drain-%d", tick))
		if allDone() {
			break
		}
	}

	// Every submitted job must have completed without error.
	for _, te := range submitted {
		op := te.stream.last()
		uatu.Always(t, "job_completed", op != nil && op.GetDone(),
			"job %s did not complete during drain", te.salt)
		if op != nil && op.GetDone() {
			resp := &repb.ExecuteResponse{}
			err := op.GetResponse().UnmarshalTo(resp)
			uatu.Always(t, "job_response_ok", err == nil && status.FromProto(resp.GetStatus()).Code() == codes.OK && resp.GetResult().GetExitCode() == 0,
				"job %s failed: err=%v status=%v exit=%d", te.salt, err, resp.GetStatus(), resp.GetResult().GetExitCode())
		}
	}

	// Idle settle phase: advance past IdleAfter so running actors suspend,
	// surplus actors delete, and burst WorkerPool scales back to 0.
	for tick := 0; tick < 20; tick++ {
		now = now.Add(idleAfter + time.Second)
		cluster.stepK8sAndSubstrate()
		if err := reconcileAndCheckBusy(fmt.Sprintf("settle-%d", tick)); err != nil {
			t.Fatalf("settle tick %d: Reconcile: %v", tick, err)
		}
		checkInvariants(fmt.Sprintf("settle-%d", tick))
	}

	cluster.mu.Lock()
	var ownedSuspended, ownedOther int
	for name, a := range cluster.actors {
		if !strings.HasPrefix(name, prefix) {
			continue
		}
		if a.state == ateapi.ActorState_ACTOR_STATE_SUSPENDED {
			ownedSuspended++
		} else {
			ownedOther++
		}
	}
	burstFinal := cluster.burstReplicas
	foreignCount := 0
	for foreign := range cluster.foreignActors {
		if _, ok := cluster.actors[foreign]; ok {
			foreignCount++
		}
	}
	cluster.mu.Unlock()

	uatu.Always(t, "settled_to_warm_suspended", ownedSuspended == warm && ownedOther == 0,
		"settled owned actors: suspended=%d other=%d, want suspended=%d other=0", ownedSuspended, ownedOther, warm)
	uatu.Always(t, "settled_burst_zero", burstFinal == 0,
		"settled burstReplicas=%d, want 0", burstFinal)
	uatu.Always(t, "foreign_actors_preserved", foreignCount == len(cluster.foreignActors),
		"foreign actors=%d, want %d", foreignCount, len(cluster.foreignActors))

	// Reachability properties across runs.
	uatu.Sometimes("burst_scaled_up", cluster.burstScaledUp)
	uatu.Sometimes("burst_scaled_back_to_zero", cluster.burstScaledBackToZero)
	uatu.Sometimes("hit_resource_exhausted", cluster.hitResourceExhausted)
	uatu.Sometimes("recovered_from_crash", cluster.recoveredFromCrash)
	uatu.Sometimes("reverted_clean_actor", cluster.revertedCleanActor)
	uatu.Sometimes("created_from_tag", cluster.createdFromTag)
	uatu.Sometimes("k8s_token_rotated", cluster.k8sTokenRotatedAndRetried)
	uatu.Sometimes("list_paginated", cluster.listPaginated)
	uatu.Sometimes("pool_restarted", poolRestarted)

	// Drain any remaining Execute goroutines cleanly before test exit.
	cancel()
	for _, te := range submitted {
		<-te.errCh
	}
	// Ensure sorted actor list check doesn't leave unused imports.
	_ = slices.Sort[[]string]
}
