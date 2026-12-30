package substrate_test

import (
	"context"
	"errors"
	"os"
	"slices"
	"testing"

	ateapi "go.ate.dev/substrate/api/ateapi/v1"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/encoding/protojson"
	"sigs.k8s.io/yaml"

	"github.com/imjasonh/playground/ci-substrate/internal/actorpool"
	"github.com/imjasonh/playground/ci-substrate/internal/substrate"
)

func TestParsesDeployedEgressPolicy(t *testing.T) {
	manifest, err := os.ReadFile("../../deploy/substrate/egress-cas.yaml")
	if err != nil {
		t.Fatal(err)
	}
	policy, err := substrate.ParseEgressPolicy(manifest)
	if err != nil {
		t.Fatal(err)
	}
	// Inputs come from the node, so the actor reaches only cas, which gets
	// the tenant token, and the collector, which gets no credential.
	rules := map[string]*ateapi.HttpRule{}
	for _, rule := range policy.GetRules() {
		hosts := rule.GetHttp().GetHostnames()
		if len(hosts) != 1 {
			t.Fatalf("rule %v names %d hosts, want 1", rule, len(hosts))
		}
		rules[hosts[0]] = rule.GetHttp()
	}
	if len(rules) != 2 {
		t.Fatalf("rules %v, want cas and the collector", policy.GetRules())
	}
	headers := rules["cas.ci-substrate.svc.cluster.local"].GetEffects().GetReplaceHeaders()
	if len(headers) != 1 || headers[0].GetHeader() != "x-ci-substrate-tenant" {
		t.Errorf("cas rule %v does not inject the tenant header", rules["cas.ci-substrate.svc.cluster.local"])
	}
	if jwt := headers[0].GetActorJwt(); jwt == nil || !slices.Contains(jwt.GetAudiences(), "cas.ci-substrate.svc.cluster.local") {
		t.Errorf("cas rule %v does not inject an Actor JWT for cas", headers[0])
	}
	collector, ok := rules["otel-collector.ci-substrate.svc.cluster.local"]
	if !ok {
		t.Fatalf("no rule for the collector in %v", policy.GetRules())
	}
	if collector.GetEffects() != nil {
		t.Errorf("collector rule %v has effects; it must not carry a credential", collector)
	}
}

func TestRejectsBadManifests(t *testing.T) {
	for name, manifest := range map[string]string{
		"metadata":  "metadata: {atespace: a, name: default}\nrules:\n- http: {hostnames: ['*'], ports: {all: {}}}\n",
		"no rules":  "rules: []\n",
		"not yaml":  ": :\n",
		"bad field": "rules:\n- http: {hostname: x}\n",
	} {
		if _, err := substrate.ParseEgressPolicy([]byte(manifest)); err == nil {
			t.Errorf("%s: parsed", name)
		}
	}
}

func TestStateMapping(t *testing.T) {
	for in, want := range map[ateapi.ActorState]actorpool.State{
		ateapi.ActorState_ACTOR_STATE_SUSPENDED:   actorpool.StateSuspended,
		ateapi.ActorState_ACTOR_STATE_RESUMING:    actorpool.StateResuming,
		ateapi.ActorState_ACTOR_STATE_RUNNING:     actorpool.StateRunning,
		ateapi.ActorState_ACTOR_STATE_SUSPENDING:  actorpool.StateSuspending,
		ateapi.ActorState_ACTOR_STATE_CRASHED:     actorpool.StateCrashed,
		ateapi.ActorState_ACTOR_STATE_DELETING:    actorpool.StateUnknown,
		ateapi.ActorState_ACTOR_STATE_REVERTING:   actorpool.StateUnknown,
		ateapi.ActorState_ACTOR_STATE_UNSPECIFIED: actorpool.StateUnknown,
	} {
		if got := substrate.State(in); got != want {
			t.Errorf("State(%v) = %v, want %v", in, got, want)
		}
	}
}

type actorControl struct {
	ateapi.UnimplementedControlServer
	actors  []*ateapi.Actor
	created []*ateapi.Actor
}

func (c *actorControl) GetActorTemplate(context.Context, *ateapi.GetActorTemplateRequest) (*ateapi.ActorTemplate, error) {
	return &ateapi.ActorTemplate{}, nil
}

func (c *actorControl) ListActors(context.Context, *ateapi.ListActorsRequest) (*ateapi.ListActorsResponse, error) {
	return &ateapi.ListActorsResponse{Actors: c.actors}, nil
}

func (c *actorControl) CreateActor(_ context.Context, req *ateapi.CreateActorRequest) (*ateapi.Actor, error) {
	c.created = append(c.created, req.GetActor())
	return req.GetActor(), nil
}

func (c *actorControl) CreateActorEgressPolicy(_ context.Context, req *ateapi.CreateActorEgressPolicyRequest) (*ateapi.EgressPolicy, error) {
	return req.GetEgressPolicy(), nil
}

func TestListReportsWorkerPool(t *testing.T) {
	client := serve(t, &actorControl{actors: []*ateapi.Actor{{
		Metadata: &ateapi.ResourceMetadata{Name: "ci-runner-0"},
		Status: &ateapi.ActorStatus{
			State:            ateapi.ActorState_ACTOR_STATE_RUNNING,
			WorkerAssignment: &ateapi.WorkerAssignment{WorkerNamespace: "ci-substrate-workers", WorkerPool: "ci-runner"},
		},
	}, {
		Metadata: &ateapi.ResourceMetadata{Name: "ci-runner-1"},
		Status:   &ateapi.ActorStatus{State: ateapi.ActorState_ACTOR_STATE_SUSPENDED, AssignedNode: "node-a"},
	}}})
	manifest, err := os.ReadFile("../../deploy/substrate/egress-cas.yaml")
	if err != nil {
		t.Fatal(err)
	}
	actors, err := substrate.NewActors(t.Context(), client, "tenant-a", "ci-runner", manifest)
	if err != nil {
		t.Fatal(err)
	}
	got, err := actors.List(t.Context())
	if err != nil {
		t.Fatal(err)
	}
	// A suspended actor pinned to a node holds no worker.
	want := []actorpool.Actor{
		{Name: "ci-runner-0", State: actorpool.StateRunning, WorkerPool: "ci-substrate-workers/ci-runner"},
		{Name: "ci-runner-1", State: actorpool.StateSuspended},
	}
	if !slices.Equal(got, want) {
		t.Errorf("List() = %v, want %v", got, want)
	}
}

func TestCreateFromTagUsesEnvTemplate(t *testing.T) {
	ctrl := &actorControl{}
	client := serve(t, ctrl)
	manifest, err := os.ReadFile("../../deploy/substrate/egress-cas.yaml")
	if err != nil {
		t.Fatal(err)
	}
	actors, err := substrate.NewActors(t.Context(), client, "tenant-a", "ci-runner", manifest)
	if err != nil {
		t.Fatal(err)
	}
	actors.SetEnvTemplate("ci-runner-env")

	if err := actors.Create(t.Context(), "ci-runner-1"); err != nil {
		t.Fatalf("Create: %v", err)
	}
	if err := actors.CreateFromTag(t.Context(), "ci-runner-env-warm--1", "warm"); err != nil {
		t.Fatalf("CreateFromTag: %v", err)
	}
	if len(ctrl.created) != 2 {
		t.Fatalf("created %d actors, want 2", len(ctrl.created))
	}
	if got := ctrl.created[0].GetActorTemplate().GetName(); got != "ci-runner" {
		t.Errorf("Create template = %q, want ci-runner", got)
	}
	if ctrl.created[0].GetSourceTag() != nil {
		t.Errorf("Create sourceTag = %v, want nil", ctrl.created[0].GetSourceTag())
	}
	if got := ctrl.created[1].GetActorTemplate().GetName(); got != "ci-runner-env" {
		t.Errorf("CreateFromTag template = %q, want ci-runner-env", got)
	}
	if got := ctrl.created[1].GetSourceTag().GetName(); got != "warm" {
		t.Errorf("CreateFromTag sourceTag = %q, want warm", got)
	}
}

type lifecycleControl struct {
	ateapi.UnimplementedControlServer
	actors     []*ateapi.Actor
	resumeReq  *ateapi.ResumeActorRequest
	suspendReq *ateapi.SuspendActorRequest
	revertReq  *ateapi.RevertActorRequest
	deleteReq  *ateapi.DeleteActorRequest
	resumeErr  error
}

func (c *lifecycleControl) GetActorTemplate(context.Context, *ateapi.GetActorTemplateRequest) (*ateapi.ActorTemplate, error) {
	return &ateapi.ActorTemplate{}, nil
}

func (c *lifecycleControl) ListActors(context.Context, *ateapi.ListActorsRequest) (*ateapi.ListActorsResponse, error) {
	return &ateapi.ListActorsResponse{Actors: c.actors}, nil
}

func (c *lifecycleControl) CreateActorEgressPolicy(_ context.Context, req *ateapi.CreateActorEgressPolicyRequest) (*ateapi.EgressPolicy, error) {
	return req.GetEgressPolicy(), nil
}

func (c *lifecycleControl) ResumeActor(_ context.Context, req *ateapi.ResumeActorRequest) (*ateapi.ResumeActorResponse, error) {
	c.resumeReq = req
	if c.resumeErr != nil {
		return nil, c.resumeErr
	}
	return &ateapi.ResumeActorResponse{Actor: &ateapi.Actor{
		Metadata: &ateapi.ResourceMetadata{Name: req.GetActor().GetName(), Uid: "uid-1", Version: 3},
	}}, nil
}

func (c *lifecycleControl) SuspendActor(_ context.Context, req *ateapi.SuspendActorRequest) (*ateapi.SuspendActorResponse, error) {
	c.suspendReq = req
	return &ateapi.SuspendActorResponse{Actor: &ateapi.Actor{
		Metadata: &ateapi.ResourceMetadata{Name: req.GetActor().GetName(), Uid: "uid-1", Version: 4},
	}}, nil
}

func (c *lifecycleControl) RevertActor(_ context.Context, req *ateapi.RevertActorRequest) (*ateapi.RevertActorResponse, error) {
	c.revertReq = req
	return &ateapi.RevertActorResponse{Actor: &ateapi.Actor{
		Metadata: &ateapi.ResourceMetadata{Name: req.GetActor().GetName(), Uid: "uid-1", Version: 5},
	}}, nil
}

func (c *lifecycleControl) DeleteActor(_ context.Context, req *ateapi.DeleteActorRequest) (*ateapi.Actor, error) {
	c.deleteReq = req
	return &ateapi.Actor{}, nil
}

func TestLifecycleSendsPreconditions(t *testing.T) {
	ctrl := &lifecycleControl{actors: []*ateapi.Actor{{
		Metadata: &ateapi.ResourceMetadata{Name: "ci-runner-0", Uid: "uid-1", Version: 2},
		Status:   &ateapi.ActorStatus{State: ateapi.ActorState_ACTOR_STATE_SUSPENDED},
	}}}
	client := serve(t, ctrl)
	manifest, err := os.ReadFile("../../deploy/substrate/egress-cas.yaml")
	if err != nil {
		t.Fatal(err)
	}
	actors, err := substrate.NewActors(t.Context(), client, "tenant-a", "ci-runner", manifest)
	if err != nil {
		t.Fatal(err)
	}
	list, err := actors.List(t.Context())
	if err != nil {
		t.Fatal(err)
	}
	if len(list) != 1 || list[0].UID != "uid-1" || list[0].Version != 2 {
		t.Fatalf("List() = %+v, want UID=uid-1 Version=2", list)
	}

	if err := actors.Resume(t.Context(), "ci-runner-0"); err != nil {
		t.Fatalf("Resume: %v", err)
	}
	if got := ctrl.resumeReq.GetOptions(); got.GetUid() != "uid-1" || got.GetVersion() != 2 {
		t.Errorf("Resume options = %v, want uid=uid-1 version=2", got)
	}

	if err := actors.Suspend(t.Context(), "ci-runner-0"); err != nil {
		t.Fatalf("Suspend: %v", err)
	}
	if got := ctrl.suspendReq.GetOptions(); got.GetUid() != "uid-1" || got.GetVersion() != 3 {
		t.Errorf("Suspend options = %v, want uid=uid-1 version=3", got)
	}

	if err := actors.Revert(t.Context(), "ci-runner-0"); err != nil {
		t.Fatalf("Revert: %v", err)
	}
	if got := ctrl.revertReq.GetOptions(); got.GetUid() != "uid-1" || got.GetVersion() != 4 {
		t.Errorf("Revert options = %v, want uid=uid-1 version=4", got)
	}

	if err := actors.Delete(t.Context(), "ci-runner-0"); err != nil {
		t.Fatalf("Delete: %v", err)
	}
	if got := ctrl.deleteReq.GetOptions(); got.GetUid() != "uid-1" || got.GetVersion() != 5 {
		t.Errorf("Delete options = %v, want uid=uid-1 version=5", got)
	}
}

func TestResumeFailedPreconditionWrapsErrActorDoesNotFit(t *testing.T) {
	manifest, err := os.ReadFile("../../deploy/substrate/egress-cas.yaml")
	if err != nil {
		t.Fatal(err)
	}
	t.Run("oversized", func(t *testing.T) {
		ctrl := &lifecycleControl{
			resumeErr: status.Error(codes.FailedPrecondition, "the actor is larger than every eligible worker"),
		}
		actors, err := substrate.NewActors(t.Context(), serve(t, ctrl), "tenant-a", "ci-runner", manifest)
		if err != nil {
			t.Fatal(err)
		}
		if err := actors.Resume(t.Context(), "ci-runner-0"); !errors.Is(err, actorpool.ErrActorDoesNotFit) {
			t.Fatalf("Resume error = %v, want errors.Is(_, actorpool.ErrActorDoesNotFit)", err)
		}
	})
	t.Run("state_mismatch", func(t *testing.T) {
		ctrl := &lifecycleControl{
			resumeErr: status.Error(codes.FailedPrecondition, "actor is RESUMING, not SUSPENDED"),
		}
		actors, err := substrate.NewActors(t.Context(), serve(t, ctrl), "tenant-a", "ci-runner", manifest)
		if err != nil {
			t.Fatal(err)
		}
		if err := actors.Resume(t.Context(), "ci-runner-0"); err == nil || errors.Is(err, actorpool.ErrActorDoesNotFit) {
			t.Fatalf("Resume error = %v, want non-ErrActorDoesNotFit error", err)
		}
	})
}

func TestParsesAllDeployedEgressPolicies(t *testing.T) {
	for _, file := range []string{
		"../../deploy/substrate/egress-cas.yaml",
		"../../deploy/substrate/egress-cas-tls.yaml",
		"../../deploy/substrate/egress-bazel-driver.yaml",
		"../../deploy/substrate/egress-bazel-driver-token-exchange.yaml",
	} {
		t.Run(file, func(t *testing.T) {
			raw, err := os.ReadFile(file)
			if err != nil {
				t.Fatal(err)
			}
			policy, err := substrate.ParseEgressPolicy(raw)
			if err != nil {
				t.Fatalf("ParseEgressPolicy(%s): %v", file, err)
			}
			if len(policy.GetRules()) == 0 {
				t.Fatalf("%s: no rules", file)
			}
		})
	}
}

func TestParsesDeployedActorTemplates(t *testing.T) {
	for _, file := range []string{
		"../../deploy/substrate/runner-template.yaml",
		"../../deploy/substrate/runner-env-template.yaml",
		"../../deploy/substrate/bazel-driver-template.yaml",
	} {
		t.Run(file, func(t *testing.T) {
			raw, err := os.ReadFile(file)
			if err != nil {
				t.Fatal(err)
			}
			j, err := yaml.YAMLToJSON(raw)
			if err != nil {
				t.Fatalf("YAMLToJSON(%s): %v", file, err)
			}
			tmpl := &ateapi.ActorTemplate{}
			if err := protojson.Unmarshal(j, tmpl); err != nil {
				t.Fatalf("protojson.Unmarshal(%s): %v", file, err)
			}
			if len(tmpl.GetContainers()) == 0 {
				t.Fatalf("%s: no containers", file)
			}
			sc := tmpl.GetContainers()[0].GetSecurityContext()
			if sc == nil || sc.GetRunAsUser() == 0 || sc.GetRunAsGroup() == 0 {
				t.Errorf("%s: container[0] securityContext = %v, want non-root runAsUser and runAsGroup", file, sc)
			}
		})
	}
}
