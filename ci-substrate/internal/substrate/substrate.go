// Package substrate adapts Agent Substrate's control API to the actor pool.
// It owns the actors of one atespace that come from one ActorTemplate, and
// gives each new actor the tenant's egress policy before it first resumes, so
// the runner inside can reach only the cas Service and the gateway injects
// the tenant token on the way.
package substrate

import (
	"context"
	"crypto/tls"
	"crypto/x509"
	"errors"
	"fmt"
	"os"
	"strings"
	"sync"

	ateapi "go.ate.dev/substrate/api/ateapi/v1"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials"
	"google.golang.org/grpc/metadata"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/encoding/protojson"
	"sigs.k8s.io/yaml"

	"github.com/imjasonh/playground/ci-substrate/internal/actorpool"
	"github.com/imjasonh/playground/ci-substrate/internal/telemetry"
)

// PreviewHeader is the gRPC metadata key with which a client tells ateapi it
// accepts preview features the server has enabled. The runner template's
// external volume is behind the ExternalVolumes gate, so an actor created
// from it needs this on the call.
const PreviewHeader = "Ate-Preview-Allowed"

// Dial connects to ateapi at addr, verifying its serving certificate against
// the PEM bundle in caFile with serverName, and sending the bearer token read
// from tokenFile on every call. In the cluster both files are projected
// volumes: the servicedns ClusterTrustBundle and a ServiceAccount token whose
// audience is the API's Service name. Every call opts in to preview
// features.
func Dial(addr, serverName, caFile, tokenFile string) (*grpc.ClientConn, error) {
	pem, err := os.ReadFile(caFile)
	if err != nil {
		return nil, err
	}
	pool := x509.NewCertPool()
	if !pool.AppendCertsFromPEM(pem) {
		return nil, fmt.Errorf("%s holds no certificates", caFile)
	}
	return grpc.NewClient(addr, append(telemetry.DialOptions(),
		grpc.WithDefaultServiceConfig(`{"loadBalancingConfig":[{"round_robin":{}}]}`),
		grpc.WithTransportCredentials(credentials.NewTLS(&tls.Config{MinVersion: tls.VersionTLS13, RootCAs: pool, ServerName: serverName})),
		grpc.WithPerRPCCredentials(bearerFile(tokenFile)),
		grpc.WithUnaryInterceptor(func(ctx context.Context, method string, req, reply any, cc *grpc.ClientConn, invoker grpc.UnaryInvoker, opts ...grpc.CallOption) error {
			return invoker(metadata.AppendToOutgoingContext(ctx, PreviewHeader, "true"), method, req, reply, cc, opts...)
		}),
	)...)
}

// bearerFile reads the bearer token on every call, so a rotated projected
// token takes effect without a restart.
type bearerFile string

func (f bearerFile) GetRequestMetadata(context.Context, ...string) (map[string]string, error) {
	b, err := os.ReadFile(string(f))
	if err != nil {
		return nil, err
	}
	token := strings.TrimSpace(string(b))
	if token == "" {
		return nil, fmt.Errorf("%s is empty", string(f))
	}
	return map[string]string{"authorization": "Bearer " + token}, nil
}

func (bearerFile) RequireTransportSecurity() bool { return true }

// Actors implements actorpool.Actors for one atespace and template.
type Actors struct {
	client      ateapi.ControlClient
	atespace    string
	template    string
	envTemplate string
	policy      *ateapi.EgressPolicy

	mu        sync.Mutex
	hasPolicy map[string]bool
}

// NewActors returns an adapter that creates actors in atespace from template
// and gives each the egress policy in policyManifest, a YAML or JSON
// protojson EgressPolicy without metadata (the files under
// deploy/substrate/). It checks that the template exists.
func NewActors(ctx context.Context, client ateapi.ControlClient, atespace, template string, policyManifest []byte) (*Actors, error) {
	policy, err := ParseEgressPolicy(policyManifest)
	if err != nil {
		return nil, err
	}
	if _, err := client.GetActorTemplate(ctx, &ateapi.GetActorTemplateRequest{ActorTemplate: &ateapi.ObjectRef{Atespace: atespace, Name: template}}); err != nil {
		return nil, fmt.Errorf("actor template %s/%s: %w", atespace, template, err)
	}
	return &Actors{
		client:    client,
		atespace:  atespace,
		template:  template,
		policy:    policy,
		hasPolicy: map[string]bool{},
	}, nil
}

// SetEnvTemplate configures the ActorTemplate used by CreateFromTag.
// Substrate's tag cloning requires an ActorTemplate without external volumes,
// so tenants whose default template mounts a casfs external volume can point
// tag-cloned environments at a companion volume-free template.
func (a *Actors) SetEnvTemplate(template string) {
	a.envTemplate = template
}

// Directory answers where actors are, for a caller that holds a viewer role
// on the atespaces it asks about.
type Directory struct {
	client ateapi.ControlClient
}

// NewDirectory returns a Directory that asks client.
func NewDirectory(client ateapi.ControlClient) *Directory {
	return &Directory{client: client}
}

// InAtespace reports whether an actor with uid is in atespace. It lists only
// that atespace, so the caller needs no role outside it, and a caller with
// none gets the API's PermissionDenied as an error rather than "no".
func (d *Directory) InAtespace(ctx context.Context, atespace, uid string) (bool, error) {
	var token string
	for {
		resp, err := d.client.ListActors(ctx, &ateapi.ListActorsRequest{Atespace: atespace, Options: &ateapi.ListOptions{PageToken: token}})
		if err != nil {
			return false, err
		}
		for _, actor := range resp.GetActors() {
			if actor.GetMetadata().GetUid() == uid {
				return true, nil
			}
		}
		token = resp.GetNextPageToken()
		if token == "" {
			return false, nil
		}
	}
}

// ParseEgressPolicy reads an EgressPolicy manifest. The metadata is set at
// create time, so a manifest with one is rejected.
func ParseEgressPolicy(manifest []byte) (*ateapi.EgressPolicy, error) {
	j, err := yaml.YAMLToJSON(manifest)
	if err != nil {
		return nil, fmt.Errorf("egress policy manifest: %w", err)
	}
	policy := &ateapi.EgressPolicy{}
	if err := protojson.Unmarshal(j, policy); err != nil {
		return nil, fmt.Errorf("egress policy manifest: %w", err)
	}
	if policy.GetMetadata() != nil {
		return nil, errors.New("egress policy manifest: metadata is set per actor; leave it out")
	}
	if len(policy.GetRules()) == 0 {
		return nil, errors.New("egress policy manifest: no rules")
	}
	return policy, nil
}

func (a *Actors) ref(name string) *ateapi.ObjectRef {
	return &ateapi.ObjectRef{Atespace: a.atespace, Name: name}
}

// List returns every actor in the atespace with the pool's view of its
// state and the WorkerPool hosting it. The pool filters by name.
func (a *Actors) List(ctx context.Context) ([]actorpool.Actor, error) {
	var out []actorpool.Actor
	var token string
	for {
		resp, err := a.client.ListActors(ctx, &ateapi.ListActorsRequest{Atespace: a.atespace, Options: &ateapi.ListOptions{PageToken: token}})
		if err != nil {
			return nil, err
		}
		for _, actor := range resp.GetActors() {
			a := actorpool.Actor{Name: actor.GetMetadata().GetName(), State: State(actor.GetStatus().GetState())}
			if w := actor.GetStatus().GetWorkerAssignment(); w != nil {
				a.WorkerPool = w.GetWorkerNamespace() + "/" + w.GetWorkerPool()
			}
			out = append(out, a)
		}
		token = resp.GetNextPageToken()
		if token == "" {
			return out, nil
		}
	}
}

// State maps Substrate's actor state to the pool's.
func State(s ateapi.ActorState) actorpool.State {
	switch s {
	case ateapi.ActorState_ACTOR_STATE_SUSPENDED:
		return actorpool.StateSuspended
	case ateapi.ActorState_ACTOR_STATE_RESUMING:
		return actorpool.StateResuming
	case ateapi.ActorState_ACTOR_STATE_RUNNING:
		return actorpool.StateRunning
	case ateapi.ActorState_ACTOR_STATE_SUSPENDING:
		return actorpool.StateSuspending
	case ateapi.ActorState_ACTOR_STATE_CRASHED:
		return actorpool.StateCrashed
	default:
		return actorpool.StateUnknown
	}
}

// Create makes a suspended actor from the template and sets its egress
// policy. An actor that already exists from an earlier, interrupted Create
// just gets the policy.
func (a *Actors) Create(ctx context.Context, name string) error {
	return a.create(ctx, name, "")
}

// CreateFromTag makes a suspended actor seeded from a published Substrate Tag
// in the same atespace (copy-on-write memory and rootfs fork) and sets its
// egress policy.
func (a *Actors) CreateFromTag(ctx context.Context, name, tag string) error {
	return a.create(ctx, name, tag)
}

func (a *Actors) create(ctx context.Context, name, sourceTag string) error {
	tmpl := a.template
	if sourceTag != "" && a.envTemplate != "" {
		tmpl = a.envTemplate
	}
	actor := &ateapi.Actor{
		Metadata:      &ateapi.ResourceMetadata{Atespace: a.atespace, Name: name},
		ActorTemplate: a.ref(tmpl),
	}
	if sourceTag != "" {
		actor.SourceTag = a.ref(sourceTag)
	}
	if _, err := a.client.CreateActor(ctx, &ateapi.CreateActorRequest{Actor: actor}); err != nil && status.Code(err) != codes.AlreadyExists {
		return err
	}
	if err := a.ensureEgressPolicy(ctx, name); err != nil {
		return err
	}
	a.mu.Lock()
	a.hasPolicy[name] = true
	a.mu.Unlock()
	return nil
}

func (a *Actors) ensureEgressPolicy(ctx context.Context, name string) error {
	policy := &ateapi.EgressPolicy{
		Metadata: &ateapi.ResourceMetadata{Atespace: a.atespace, Name: "default"},
		Rules:    a.policy.GetRules(),
	}
	if _, err := a.client.CreateActorEgressPolicy(ctx, &ateapi.CreateActorEgressPolicyRequest{Actor: a.ref(name), EgressPolicy: policy}); err != nil && status.Code(err) != codes.AlreadyExists {
		return fmt.Errorf("egress policy: %w", err)
	}
	return nil
}

// Resume starts the actor from its snapshot, or from the image the first
// time. If this process has not yet confirmed the actor's egress policy
// (either because an earlier Create failed after CreateActor or because the
// pool restarted), Resume ensures the policy exists first so the actor never
// runs without egress.
func (a *Actors) Resume(ctx context.Context, name string) error {
	a.mu.Lock()
	confirmed := a.hasPolicy[name]
	a.mu.Unlock()
	if !confirmed {
		if err := a.ensureEgressPolicy(ctx, name); err != nil {
			return err
		}
		a.mu.Lock()
		a.hasPolicy[name] = true
		a.mu.Unlock()
	}
	_, err := a.client.ResumeActor(ctx, &ateapi.ResumeActorRequest{Actor: a.ref(name)})
	return err
}

// Suspend checkpoints the actor and frees its worker.
func (a *Actors) Suspend(ctx context.Context, name string) error {
	_, err := a.client.SuspendActor(ctx, &ateapi.SuspendActorRequest{Actor: a.ref(name)})
	return err
}

// Revert rolls the actor back to SUSPENDED at its clean durable snapshot,
// discarding any filesystem or memory mutations from its last run.
func (a *Actors) Revert(ctx context.Context, name string) error {
	_, err := a.client.RevertActor(ctx, &ateapi.RevertActorRequest{Actor: a.ref(name)})
	return err
}

// Delete removes the actor. A missing actor is not an error.
func (a *Actors) Delete(ctx context.Context, name string) error {
	_, err := a.client.DeleteActor(ctx, &ateapi.DeleteActorRequest{Actor: a.ref(name)})
	if status.Code(err) == codes.NotFound {
		err = nil
	}
	if err == nil {
		a.mu.Lock()
		delete(a.hasPolicy, name)
		a.mu.Unlock()
	}
	return err
}
