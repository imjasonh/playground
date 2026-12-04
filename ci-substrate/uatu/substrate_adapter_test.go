package uatu

import (
	"testing"

	ateapi "go.ate.dev/substrate/api/ateapi/v1"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"

	"github.com/imjasonh/playground/ci-substrate/internal/actorpool"
	"github.com/imjasonh/playground/ci-substrate/internal/substrate"
	uatu "github.com/imjasonh/playground/uatu/go"
)

// TestUatuSubstrateAdapterAndDirectory exercises substrate.Actors and
// substrate.Directory against simulated Agent Substrate behaviors: paginated
// ListActors, PermissionDenied propagation, interrupted Create (actor created
// before egress policy failed, retried idempotently), Delete NotFound
// idempotency, and full ActorState mapping.
func TestUatuSubstrateAdapterAndDirectory(t *testing.T) {
	ctx := t.Context()
	const (
		atespace    = "tenant-a"
		deniedSpace = "tenant-b"
		defaultTmpl = "ci-runner"
		envTmpl     = "ci-runner-env"
	)

	cluster := newSimCluster(atespace, defaultTmpl, envTmpl, "ate-system/base", "ci-substrate-workers/ci-runner", 4, 2)
	cluster.faults = simFaults{
		enabled:          true,
		egressFailChance: 50,
		listPageSize:     uatu.IntRange(1, 3),
	}

	ctrl := &simControlClient{
		cluster:       cluster,
		denyAtespaces: map[string]bool{deniedSpace: true},
	}

	actors, err := substrate.NewActors(ctx, ctrl, atespace, defaultTmpl, []byte(testEgressPolicyYAML))
	if err != nil {
		t.Fatalf("NewActors: %v", err)
	}
	actors.SetEnvTemplate(envTmpl)
	dir := substrate.NewDirectory(ctrl)

	var created []string
	var retriedEgress bool
	var deletedMissing bool

	for i := 0; i < 12 && uatu.Bool(); i++ {
		name := "ci-runner-" + string(rune('a'+i))
		useTag := uatu.Bool()
		var createErr error
		if useTag {
			createErr = actors.CreateFromTag(ctx, name, "warm-go")
		} else {
			createErr = actors.Create(ctx, name)
		}
		if createErr != nil {
			// Egress policy creation failed after CreateActor succeeded; a
			// retry must hit AlreadyExists on CreateActor and succeed on
			// CreateActorEgressPolicy.
			cluster.faults.egressFailChance = 0
			if useTag {
				createErr = actors.CreateFromTag(ctx, name, "warm-go")
			} else {
				createErr = actors.Create(ctx, name)
			}
			uatu.Always(t, "create_retry_succeeds", createErr == nil, "retry Create(%s) failed: %v", name, createErr)
			cluster.faults.egressFailChance = 50
			retriedEgress = true
		}
		created = append(created, name)

		// Verify Directory.InAtespace finds the actor's UID across pages.
		cluster.mu.Lock()
		uid := cluster.actors[name].uid
		hasPolicy := cluster.actors[name].hasEgressPolicy
		cluster.mu.Unlock()
		uatu.Always(t, "egress_policy_attached", hasPolicy, "actor %s missing egress policy", name)

		found, err := dir.InAtespace(ctx, atespace, uid)
		uatu.Always(t, "directory_finds_uid", err == nil && found, "InAtespace(%s, %s) = %v, %v", atespace, uid, found, err)

		// Missing UID must return (false, nil).
		foundMissing, err := dir.InAtespace(ctx, atespace, "uid-does-not-exist")
		uatu.Always(t, "directory_missing_uid_false", err == nil && !foundMissing, "InAtespace missing = %v, %v", foundMissing, err)

		// Unauthorized atespace must propagate PermissionDenied (not false, nil).
		_, permErr := dir.InAtespace(ctx, deniedSpace, uid)
		uatu.Always(t, "directory_propagates_permission_denied", status.Code(permErr) == codes.PermissionDenied,
			"InAtespace denied = %v, want PermissionDenied", permErr)

		// Exercise Delete idempotency (second delete hits NotFound -> nil).
		if uatu.Chance(1, 3) {
			err := actors.Delete(ctx, name)
			uatu.Always(t, "delete_succeeds", err == nil, "Delete(%s): %v", name, err)
			err = actors.Delete(ctx, name)
			uatu.Always(t, "delete_notfound_idempotent", err == nil, "second Delete(%s): %v", name, err)
			deletedMissing = true
		}
	}

	// Verify List returns every remaining actor across all pages.
	listed, err := actors.List(ctx)
	uatu.Always(t, "list_succeeds", err == nil, "List: %v", err)
	cluster.mu.Lock()
	wantCount := len(cluster.actors)
	cluster.mu.Unlock()
	uatu.Always(t, "list_complete_across_pages", len(listed) == wantCount,
		"List returned %d actors, want %d", len(listed), wantCount)

	// Verify State mapping covers transitional states as StateUnknown.
	uatu.Always(t, "state_reverting_unknown", substrate.State(ateapi.ActorState_ACTOR_STATE_REVERTING) == actorpool.StateUnknown, "REVERTING should map to StateUnknown")
	uatu.Always(t, "state_deleting_unknown", substrate.State(ateapi.ActorState_ACTOR_STATE_DELETING) == actorpool.StateUnknown, "DELETING should map to StateUnknown")

	uatu.Sometimes("retried_interrupted_create", retriedEgress)
	uatu.Sometimes("deleted_missing_idempotently", deletedMissing)
	uatu.Sometimes("adapter_list_paginated", cluster.listPaginated)
	_ = created
}
