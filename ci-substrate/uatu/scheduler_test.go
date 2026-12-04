package uatu

import (
	"context"
	"fmt"
	"testing"
	"time"

	longrunning "cloud.google.com/go/longrunning/autogen/longrunningpb"
	repb "github.com/bazelbuild/remote-apis/build/bazel/remote/execution/v2"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/types/known/anypb"

	workerv1 "github.com/imjasonh/playground/ci-substrate/api/worker/v1"
	"github.com/imjasonh/playground/ci-substrate/internal/actioncache"
	"github.com/imjasonh/playground/ci-substrate/internal/blob"
	"github.com/imjasonh/playground/ci-substrate/internal/digest"
	ciexec "github.com/imjasonh/playground/ci-substrate/internal/exec"
	"github.com/imjasonh/playground/ci-substrate/internal/platform"
	"github.com/imjasonh/playground/ci-substrate/internal/tenant"
	uatu "github.com/imjasonh/playground/uatu/go"
)

// TestUatuSchedulerMultiTenant exercises exec.Scheduler under multi-tenant
// traffic, priority ordering, in-flight deduplication, doNotCache,
// CancelOperation, lease expiration & retry up to maxAttempts, clean-isolation
// dirty bot tracking, and CAS output eviction invalidating ActionCache hits.
func TestUatuSchedulerMultiTenant(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	const (
		instA = "tenant-a"
		instB = "tenant-b"
		tokA  = "tok-a"
		tokB  = "tok-b"
	)

	blobs := blob.NewMemoryStore()
	ac := actioncache.NewMemoryStore()
	reg := tenant.NewRegistry()
	reg.Allow(tokA, instA)
	reg.Allow(tokB, instB)

	leaseDur := 400 * time.Millisecond
	sched := ciexec.New(blobs, ac, reg, leaseDur, nil)
	go sched.Run(ctx)

	type execHandle struct {
		inst   string
		tok    string
		stream *inProcExecuteStream
		errCh  chan error
	}
	var handles []*execHandle

	startExec := func(inst, tok string, d *repb.Digest, prio int32, skipCache bool) *execHandle {
		st := newInProcExecuteStream(incomingTenantCtx(ctx, tok))
		errCh := make(chan error, 1)
		go func() {
			errCh <- sched.Execute(&repb.ExecuteRequest{
				InstanceName:    inst,
				ActionDigest:    d,
				SkipCacheLookup: skipCache,
				ExecutionPolicy: &repb.ExecutionPolicy{Priority: prio},
			}, st)
		}()
		time.Sleep(time.Millisecond)
		h := &execHandle{inst: inst, tok: tok, stream: st, errCh: errCh}
		handles = append(handles, h)
		return h
	}

	leaseOnce := func(tok, inst, botID, pkey string) (*workerv1.Job, error) {
		lctx, lcancel := context.WithTimeout(incomingTenantCtx(ctx, tok), time.Millisecond)
		defer lcancel()
		resp, err := sched.Lease(lctx, &workerv1.LeaseRequest{
			BotId:         botID,
			InstanceNames: []string{inst},
			PlatformKey:   pkey,
		})
		if err != nil {
			return nil, err
		}
		return resp.GetJob(), nil
	}

	var (
		sawMerged             bool
		sawCacheHit           bool
		sawEvictedMiss        bool
		sawCancelled          bool
		sawCancelledExecuting bool
		sawNonZeroNotCached   bool
		sawDoNotCacheNoMerge  bool
		sawWaitExec           bool
		sawLeaseRetry         bool
		sawMaxAttempts        bool
		sawPriorityWin        bool
		sawDirtyTracked       bool
	)

	// 1. Multi-tenant isolation + priority ordering + in-flight deduplication.
	dShared, err := putAction(blobs, "shared-action", platform.Spec{}, false)
	if err != nil {
		t.Fatal(err)
	}
	dUrgent, err := putAction(blobs, "urgent-action", platform.Spec{}, false)
	if err != nil {
		t.Fatal(err)
	}
	dLow, err := putAction(blobs, "low-action", platform.Spec{}, false)
	if err != nil {
		t.Fatal(err)
	}

	// Queue a low-priority job then an urgent-priority job for tenant-a, plus
	// a job for tenant-b with the same digest as tenant-a's shared action.
	hLow := startExec(instA, tokA, dLow, 10, false)
	hUrgent := startExec(instA, tokA, dUrgent, -5, false)
	hSharedA1 := startExec(instA, tokA, dShared, 0, false)
	hSharedA2 := startExec(instA, tokA, dShared, 0, false) // must merge with hSharedA1
	hSharedB := startExec(instB, tokB, dShared, 0, false)  // different tenant: must NOT merge

	// Verify cross-tenant isolation on GetOperation and CancelOperation.
	if opA := hSharedA1.stream.last(); opA != nil {
		_, err := sched.GetOperation(incomingTenantCtx(ctx, tokB), &longrunning.GetOperationRequest{Name: opA.GetName()})
		uatu.Always(t, "cross_tenant_get_op_denied", status.Code(err) == codes.PermissionDenied,
			"tenant-b GetOperation on tenant-a op = %v, want PermissionDenied", err)
		_, err = sched.CancelOperation(incomingTenantCtx(ctx, tokB), &longrunning.CancelOperationRequest{Name: opA.GetName()})
		uatu.Always(t, "cross_tenant_cancel_op_denied", status.Code(err) == codes.PermissionDenied,
			"tenant-b CancelOperation on tenant-a op = %v, want PermissionDenied", err)
		// WaitExecution from tenant-b must also be denied.
		wsB := newInProcExecuteStream(incomingTenantCtx(ctx, tokB))
		err = sched.WaitExecution(&repb.WaitExecutionRequest{Name: opA.GetName()}, wsB)
		uatu.Always(t, "cross_tenant_wait_exec_denied", status.Code(err) == codes.PermissionDenied,
			"tenant-b WaitExecution on tenant-a op = %v, want PermissionDenied", err)
	}

	// Verify in-flight merge in same tenant vs separate op in other tenant.
	opA1, opA2, opB := hSharedA1.stream.last(), hSharedA2.stream.last(), hSharedB.stream.last()
	if opA1 != nil && opA2 != nil && opB != nil {
		uatu.Always(t, "same_tenant_inflight_merged", opA1.GetName() == opA2.GetName(),
			"same-tenant identical actions got different ops %q vs %q", opA1.GetName(), opA2.GetName())
		uatu.Always(t, "cross_tenant_never_merged", opA1.GetName() != opB.GetName(),
			"cross-tenant identical actions merged into op %q", opA1.GetName())
		sawMerged = true
	}

	// Verify doNotCache actions NEVER merge in-flight even in the same tenant.
	if uatu.Bool() {
		dNoCache, err := putAction(blobs, "no-cache-action", platform.Spec{}, true)
		if err != nil {
			t.Fatal(err)
		}
		hNC1 := startExec(instA, tokA, dNoCache, 5, false)
		hNC2 := startExec(instA, tokA, dNoCache, 5, false)
		if o1, o2 := hNC1.stream.last(), hNC2.stream.last(); o1 != nil && o2 != nil {
			uatu.Always(t, "do_not_cache_never_merged", o1.GetName() != o2.GetName(),
				"doNotCache actions wrongly merged into op %q", o1.GetName())
			sawDoNotCacheNoMerge = true
		}
	}

	// Tenant-a runner must dequeue urgent (-5) before shared (0) and low (10),
	// and must NEVER receive tenant-b's job.
	j1, err := leaseOnce(tokA, instA, "bot-a-1", "")
	uatu.Always(t, "lease_urgent_ok", err == nil && j1 != nil, "first tenant-a lease: %v, %v", j1, err)
	if j1 != nil {
		uatu.Always(t, "tenant_a_only_leases_a", j1.GetInstanceName() == instA, "tenant-a leased %q", j1.GetInstanceName())
		uatu.Always(t, "priority_order_respected", j1.GetActionDigest().GetHash() == dUrgent.GetHash(),
			"expected urgent action first, got %s", j1.GetActionDigest().GetHash())
		sawPriorityWin = true

		// Cross-tenant Heartbeat and Complete on j1 must be denied.
		_, hbErr := sched.Heartbeat(incomingTenantCtx(ctx, tokB), &workerv1.HeartbeatRequest{BotId: "bot-a-1", JobId: j1.GetId()})
		uatu.Always(t, "cross_tenant_heartbeat_denied", status.Code(hbErr) == codes.PermissionDenied,
			"tenant-b Heartbeat on tenant-a job = %v, want PermissionDenied", hbErr)
		arAny, _ := anypb.New(&repb.ActionResult{ExitCode: 0})
		_, compErr := sched.Complete(incomingTenantCtx(ctx, tokB), &workerv1.CompleteRequest{BotId: "bot-a-1", JobId: j1.GetId(), ActionResult: arAny})
		uatu.Always(t, "cross_tenant_complete_denied", status.Code(compErr) == codes.PermissionDenied,
			"tenant-b Complete on tenant-a job = %v, want PermissionDenied", compErr)
	}

	// Attach a WaitExecution watcher on j1 from tenant-a before completing it.
	waitStream := newInProcExecuteStream(incomingTenantCtx(ctx, tokA))
	waitErrCh := make(chan error, 1)
	go func() {
		waitErrCh <- sched.WaitExecution(&repb.WaitExecutionRequest{Name: j1.GetId()}, waitStream)
	}()
	time.Sleep(time.Millisecond)

	// Complete urgent job with an output file in CAS, then verify cache hit
	// and cache invalidation when output blob is evicted from CAS.
	outBytes := []byte("output-payload-urgent")
	outDigest := digest.FromBytes(outBytes)
	if err := blobs.Put(outDigest, outBytes); err != nil {
		t.Fatal(err)
	}
	arUrgent, _ := anypb.New(&repb.ActionResult{
		ExitCode:    0,
		OutputFiles: []*repb.OutputFile{{Path: "out.txt", Digest: outDigest}},
	})
	_, err = sched.Complete(incomingTenantCtx(ctx, tokA), &workerv1.CompleteRequest{
		BotId:        "bot-a-1",
		JobId:        j1.GetId(),
		ActionResult: arUrgent,
	})
	uatu.Always(t, "complete_urgent_ok", err == nil, "Complete urgent: %v", err)
	time.Sleep(5 * time.Millisecond)

	// WaitExecution watcher must observe COMPLETED.
	uatu.Always(t, "wait_execution_completed", <-waitErrCh == nil && waitStream.last() != nil && waitStream.last().GetDone(),
		"WaitExecution did not complete for %s", j1.GetId())
	sawWaitExec = true

	// Re-executing dUrgent for tenant-a must be an immediate cache hit.
	hCached := startExec(instA, tokA, dUrgent, 0, false)
	if op := hCached.stream.last(); op != nil && op.GetDone() {
		resp := &repb.ExecuteResponse{}
		_ = op.GetResponse().UnmarshalTo(resp)
		uatu.Always(t, "cached_result_flag", resp.GetCachedResult(), "expected CachedResult=true")
		sawCacheHit = true
	} else {
		uatu.Always(t, "cached_result_immediate", false, "expected immediate cache hit for dUrgent")
	}

	// Evicting output blob from CAS must prevent stale cache hit on next Execute.
	if err := blobs.Delete(outDigest); err != nil {
		t.Fatal(err)
	}
	hEvicted := startExec(instA, tokA, dUrgent, 0, false)
	if op := hEvicted.stream.last(); op != nil {
		uatu.Always(t, "evicted_output_not_served_cached", !op.GetDone(),
			"action with evicted output blob was wrongly served from cache")
		sawEvictedMiss = true
	}

	// Non-zero exit code must NEVER be cached in ActionCache.
	if uatu.Bool() {
		dFail, err := putAction(blobs, "nonzero-exit-action", platform.Spec{}, false)
		if err != nil {
			t.Fatal(err)
		}
		_ = startExec(instB, tokB, dFail, -20, false)
		jFail, err := leaseOnce(tokB, instB, "bot-b-fail", "")
		uatu.Always(t, "lease_nonzero_ok", err == nil && jFail != nil, "lease nonzero: %v, %v", jFail, err)
		if jFail != nil {
			arFail, _ := anypb.New(&repb.ActionResult{ExitCode: 2})
			_, err = sched.Complete(incomingTenantCtx(ctx, tokB), &workerv1.CompleteRequest{
				BotId: "bot-b-fail", JobId: jFail.GetId(), ActionResult: arFail,
			})
			uatu.Always(t, "complete_nonzero_ok", err == nil, "Complete nonzero: %v", err)
			time.Sleep(5 * time.Millisecond)
			hRetry := startExec(instB, tokB, dFail, 0, false)
			if op := hRetry.stream.last(); op != nil {
				uatu.Always(t, "nonzero_exit_never_cached", !op.GetDone(),
					"non-zero exit code action was wrongly served from ActionCache")
				sawNonZeroNotCached = true
			}
		}
	}

	// Cancelling an EXECUTING job must signal HeartbeatResponse.Cancelled=true
	// and reject a late Complete with NotFound.
	if uatu.Bool() {
		dRunCancel, err := putAction(blobs, "cancel-while-running", platform.Spec{}, true)
		if err != nil {
			t.Fatal(err)
		}
		_ = startExec(instB, tokB, dRunCancel, -30, true)
		jRC, err := leaseOnce(tokB, instB, "bot-b-cancel", "")
		uatu.Always(t, "lease_for_cancel_ok", err == nil && jRC != nil, "lease for cancel: %v, %v", jRC, err)
		if jRC != nil {
			_, err = sched.CancelOperation(incomingTenantCtx(ctx, tokB), &longrunning.CancelOperationRequest{Name: jRC.GetId()})
			uatu.Always(t, "cancel_executing_ok", err == nil, "CancelOperation executing: %v", err)
			hb, err := sched.Heartbeat(incomingTenantCtx(ctx, tokB), &workerv1.HeartbeatRequest{BotId: "bot-b-cancel", JobId: jRC.GetId()})
			uatu.Always(t, "heartbeat_observes_cancel", err == nil && hb.GetCancelled(),
				"Heartbeat after cancel = %v, %v; want Cancelled=true", hb, err)
			arOK, _ := anypb.New(&repb.ActionResult{ExitCode: 0})
			_, compErr := sched.Complete(incomingTenantCtx(ctx, tokB), &workerv1.CompleteRequest{
				BotId: "bot-b-cancel", JobId: jRC.GetId(), ActionResult: arOK,
			})
			uatu.Always(t, "complete_after_cancel_not_found", status.Code(compErr) == codes.NotFound,
				"Complete after cancel = %v, want NotFound", compErr)
			sawCancelledExecuting = true
		}
	}

	// Randomly exercise CancelOperation on queued job, lease expiration + retry,
	// maxAttempts failure, and clean-isolation dirty bot tracking.
	if uatu.Bool() {
		// Cancel hLow while still queued.
		if opLow := hLow.stream.last(); opLow != nil {
			_, err := sched.CancelOperation(incomingTenantCtx(ctx, tokA), &longrunning.CancelOperationRequest{Name: opLow.GetName()})
			uatu.Always(t, "cancel_queued_ok", err == nil, "CancelOperation: %v", err)
			time.Sleep(5 * time.Millisecond)
			got := hLow.stream.last()
			resp := &repb.ExecuteResponse{}
			if got != nil && got.GetDone() {
				_ = got.GetResponse().UnmarshalTo(resp)
			}
			uatu.Always(t, "cancelled_status", status.FromProto(resp.GetStatus()).Code() == codes.Canceled,
				"cancelled job status = %v, want Canceled", resp.GetStatus())
			sawCancelled = true
		}
	}

	if uatu.Bool() {
		// Exercise lease expiration + retry (and optionally maxAttempts=3 failure).
		dExpire, err := putAction(blobs, fmt.Sprintf("expire-%d", uatu.Intn(100)), platform.Spec{}, true)
		if err != nil {
			t.Fatal(err)
		}
		hExp := startExec(instB, tokB, dExpire, -10, true)
		attemptsToDrop := uatu.IntRange(1, 3)
		for a := 0; a < attemptsToDrop; a++ {
			j, err := leaseOnce(tokB, instB, fmt.Sprintf("flaky-bot-%d", a), "")
			uatu.Always(t, "lease_for_expiry_ok", err == nil && j != nil, "attempt %d lease: %v, %v", a, j, err)
			// Let the lease expire without heartbeating.
			time.Sleep(leaseDur + 200*time.Millisecond)
		}
		if attemptsToDrop == 3 {
			got := hExp.stream.last()
			resp := &repb.ExecuteResponse{}
			if got != nil && got.GetDone() {
				_ = got.GetResponse().UnmarshalTo(resp)
			}
			uatu.Always(t, "max_attempts_unavailable", got != nil && got.GetDone() && status.FromProto(resp.GetStatus()).Code() == codes.Unavailable,
				"after 3 expired leases: done=%v status=%v", got != nil && got.GetDone(), resp.GetStatus())
			sawMaxAttempts = true
		} else {
			// Subsequent attempt must still be re-queued and completable.
			j, err := leaseOnce(tokB, instB, "good-bot-b", "")
			uatu.Always(t, "requeued_after_expiry", err == nil && j != nil && j.GetActionDigest().GetHash() == dExpire.GetHash(),
				"expected requeued job after %d expiry, got %v, %v", attemptsToDrop, j, err)
			if j != nil {
				arOK, _ := anypb.New(&repb.ActionResult{ExitCode: 0})
				_, err = sched.Complete(incomingTenantCtx(ctx, tokB), &workerv1.CompleteRequest{
					BotId: "good-bot-b", JobId: j.GetId(), ActionResult: arOK,
				})
				uatu.Always(t, "complete_after_retry_ok", err == nil, "Complete after retry: %v", err)
				sawLeaseRetry = true
			}
		}
	}

	if uatu.Bool() {
		// Clean-isolation action must mark bot dirty on Complete and clear on ClearDirty.
		cleanSpec := platform.Spec{Isolation: platform.IsolationClean}
		dClean, err := putAction(blobs, "clean-action", cleanSpec, true)
		if err != nil {
			t.Fatal(err)
		}
		_ = startExec(instA, tokA, dClean, 0, true)
		jClean, err := leaseOnce(tokA, instA, "clean-bot-1", cleanSpec.Key())
		uatu.Always(t, "lease_clean_ok", err == nil && jClean != nil, "lease clean: %v, %v", jClean, err)
		if jClean != nil {
			arOK, _ := anypb.New(&repb.ActionResult{ExitCode: 0})
			_, err = sched.Complete(incomingTenantCtx(ctx, tokA), &workerv1.CompleteRequest{
				BotId: "clean-bot-1", JobId: jClean.GetId(), ActionResult: arOK,
			})
			uatu.Always(t, "complete_clean_ok", err == nil, "complete clean: %v", err)
			stA, _ := sched.Status(incomingTenantCtx(ctx, tokA), &workerv1.StatusRequest{InstanceNames: []string{instA}})
			stB, _ := sched.Status(incomingTenantCtx(ctx, tokB), &workerv1.StatusRequest{InstanceNames: []string{instB}})
			uatu.Always(t, "dirty_visible_to_owner", len(stA.GetDirtyBotIds()) == 1 && stA.GetDirtyBotIds()[0] == "clean-bot-1",
				"tenant-a dirty=%v, want [clean-bot-1]", stA.GetDirtyBotIds())
			uatu.Always(t, "dirty_hidden_from_other_tenant", len(stB.GetDirtyBotIds()) == 0,
				"tenant-b saw dirty=%v", stB.GetDirtyBotIds())
			_, err = sched.ClearDirty(incomingTenantCtx(ctx, tokA), &workerv1.ClearDirtyRequest{
				BotId: "clean-bot-1", InstanceNames: []string{instA},
			})
			uatu.Always(t, "clear_dirty_ok", err == nil, "ClearDirty: %v", err)
			stA2, _ := sched.Status(incomingTenantCtx(ctx, tokA), &workerv1.StatusRequest{InstanceNames: []string{instA}})
			uatu.Always(t, "dirty_cleared", len(stA2.GetDirtyBotIds()) == 0, "dirty after clear=%v", stA2.GetDirtyBotIds())
			sawDirtyTracked = true
		}
	}

	// Drain any remaining queued jobs across both tenants.
	for range 30 {
		progressed := false
		for _, pair := range []struct{ tok, inst, bot string }{
			{tokA, instA, "drain-a"},
			{tokB, instB, "drain-b"},
		} {
			j, err := leaseOnce(pair.tok, pair.inst, pair.bot, "")
			if err == nil && j != nil {
				uatu.Always(t, "drain_tenant_isolation", j.GetInstanceName() == pair.inst,
					"bot %s for %s leased job from %s", pair.bot, pair.inst, j.GetInstanceName())
				arOK, _ := anypb.New(&repb.ActionResult{ExitCode: 0})
				_, _ = sched.Complete(incomingTenantCtx(ctx, pair.tok), &workerv1.CompleteRequest{
					BotId: pair.bot, JobId: j.GetId(), ActionResult: arOK,
				})
				progressed = true
			}
		}
		if !progressed {
			break
		}
	}

	uatu.Sometimes("scheduler_merged_inflight", sawMerged)
	uatu.Sometimes("scheduler_cache_hit", sawCacheHit)
	uatu.Sometimes("scheduler_evicted_output_miss", sawEvictedMiss)
	uatu.Sometimes("scheduler_cancelled_queued", sawCancelled)
	uatu.Sometimes("scheduler_cancelled_executing", sawCancelledExecuting)
	uatu.Sometimes("scheduler_nonzero_not_cached", sawNonZeroNotCached)
	uatu.Sometimes("scheduler_donotcache_no_merge", sawDoNotCacheNoMerge)
	uatu.Sometimes("scheduler_wait_execution", sawWaitExec)
	uatu.Sometimes("scheduler_lease_expired_retry", sawLeaseRetry)
	uatu.Sometimes("scheduler_max_attempts_failed", sawMaxAttempts)
	uatu.Sometimes("scheduler_priority_ordered", sawPriorityWin)
	uatu.Sometimes("scheduler_dirty_bot_lifecycle", sawDirtyTracked)

	cancel()
	for _, h := range handles {
		<-h.errCh
	}
	_ = hUrgent
	_ = hEvicted
}
