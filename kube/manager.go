package kube

import (
	"cmp"
	"context"
	"errors"
	"flag"
	"fmt"
	"log"
	"log/slog"

	"github.com/chainguard-dev/clog"
	"github.com/chainguard-dev/clog/gcp"
	"github.com/chainguard-dev/clog/slag"
	"maps"
	"net"
	"net/http"
	"os"
	"os/signal"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"

	"github.com/imjasonh/playground/kube/internal/client"
	"github.com/imjasonh/playground/kube/internal/queue"
)

// Domain prefixes every label, annotation, and finalizer that the framework
// writes on objects. These keys don't change between versions of the
// framework, so admission policies and other programs can match on them.
const Domain = "kube.imjasonh.github.io"

// The framework writes these keys on each object that a controller declares
// with Own.
const (
	// ControllerLabel's value is the name of the controller that owns the
	// object.
	ControllerLabel = Domain + "/controller"
	// OwnerUIDLabel's value is the UID of the reconciled object that owns
	// the object.
	OwnerUIDLabel = Domain + "/owner-uid"
	// OwnerAnnotation's value is the reconciled object that owns the object,
	// as "namespace/name", or as its name if it's cluster-scoped.
	OwnerAnnotation = Domain + "/owner"
)

// FinalizerName returns the finalizer of the controller with the given name.
// The controller adds it to the objects it reconciles when it has a
// Finalize method or owns objects that can't carry an owner reference.
func FinalizerName(controller string) string { return Domain + "/" + controller }

// Manager runs controllers against one cluster. The zero value is ready to
// use; every field is optional.
type Manager struct {
	// Name identifies the program. It appears in the User-Agent and on
	// CustomResourceDefinitions the manager installs. Lowercased, with
	// characters other than letters and digits changed to '-', it names the
	// manager's Leases, webhook certificate Secret, and webhook
	// configurations. It defaults to the executable's name.
	Name string
	// Kubeconfig is the path of a kubeconfig file. When empty, the manager
	// uses $KUBECONFIG, then the pod's service account, then
	// $HOME/.kube/config.
	Kubeconfig string
	// Namespace limits every cache of a namespaced type to one namespace,
	// and admission webhooks for namespaced types to objects in it. Empty
	// means all namespaces.
	Namespace string
	// LeaderElection makes replicas take turns: only the replica that holds
	// a Lease reconciles. Caches start only after the replica first holds
	// it, so standby replicas use almost no memory. A replica that loses the
	// Lease stops reconciling and tries to take it back; it keeps serving
	// webhooks and the handler passed to Serve.
	LeaderElection bool
	// Shards splits the objects that controllers reconcile into this many
	// groups, each held by one replica at a time through its own Lease, so
	// replicas share the work and a failed replica's groups move to the
	// others. Each object is reconciled by one replica at a time. Setting it
	// above 1 turns on LeaderElection. Every replica caches every object, so
	// shards divide reconcile work, not memory.
	Shards int
	// LeaseNamespace is where the Leases live, and the webhook certificate
	// Secret. It defaults to the configuration's namespace, or "default".
	LeaseNamespace string
	// Addr, when set, serves /healthz, /readyz, and Prometheus /metrics at
	// this address, for example ":8080".
	Addr string
	// DisableStreamingLists makes caches use paginated lists instead of
	// trying streaming lists (watches with sendInitialEvents) first.
	DisableStreamingLists bool
	// DisableInterning stops caches from sharing one copy of strings that
	// repeat across objects, such as label keys and namespaces.
	DisableInterning bool
	// DisableProtobuf makes caches read built-in types as JSON. By default
	// they read protobuf, which the API server encodes faster, when every
	// field the Go type declares is in the framework's schema of built-in
	// types; other types, and every custom type, are read as JSON.
	DisableProtobuf bool
	// Compression asks the API server to gzip responses. It cuts the bytes
	// of a streaming list of Pods about tenfold, but the API server spends
	// CPU compressing every one. Leave it off for controllers that run in
	// the cluster; turn it on over slow links.
	Compression bool

	// WebhookAddr is where the manager serves admission and conversion
	// webhooks over HTTPS, when a controller has them. It defaults to
	// ":9443". Every replica serves webhooks, whether or not it holds a
	// lease.
	WebhookAddr string
	// WebhookService is the Service through which the API server reaches
	// the webhooks, as "name" in the manager's namespace or
	// "namespace/name". It must select the controller's pods and route port
	// 443 to WebhookAddr. The manager makes and renews the certificate,
	// keeps it in a Secret that replicas share, and registers the webhooks
	// with the API server.
	WebhookService string
	// WebhookURL is the base URL through which the API server reaches the
	// webhooks of a manager that runs outside the cluster, for example
	// "https://192.0.2.10:9443". It takes precedence over WebhookService.
	WebhookURL string
	// ServeAddr is where the manager serves the handler passed to Serve,
	// over plain HTTP. It defaults to ":8081".
	ServeAddr string
	// TokenDir is a directory of service account tokens for RequestToken,
	// each in a file named by the hex SHA-256 hash of its audience. The
	// generate command mounts the program's tokens there from a projected
	// volume, whose tokens the kubelet renews.
	TokenDir string

	// Setup, if set, runs when Run starts, before the manager
	// connects to the cluster, and Run returns its error. Main reads flags
	// before it calls Run, so Setup can check the program's flags and
	// prepare what its controllers need, and a mistake stops the program at
	// startup. The generate command doesn't run it. Run resolves the tags in
	// image flags before it calls Setup, so Setup sees their images by digest.
	Setup func(ctx context.Context) error
	// Transport, if set, replaces the default net/http transport used to talk
	// to the API server. When Kubeconfig is empty, setting Transport skips
	// loading cluster configuration from disk or the environment.
	Transport http.RoundTripper

	client   *client.Client
	logLevel slag.Level
	metrics  *metrics
	events   *eventWriter
	tracker  *tracker
	ids      atomic.Int64
	runCtx   context.Context // pasta:ignore go_context_field (the manager's run lifetime)
	started  atomic.Bool
	sharder  *sharder
	// self is the user that the program authenticates as, once known.
	self atomic.Pointer[UserInfo]

	mu          sync.Mutex
	caches      map[cacheKey]cache
	unshared    []cache // primary informers that aren't in caches
	cacheDone   []chan struct{}
	resolved    map[*typeInfo]resolved
	crdCalls    map[*typeInfo]*crdCall
	controllers []Controller
	hooks       *webhookServer
}

type cacheKey struct {
	ti        *typeInfo
	namespace string
	selector  string
}

// Run runs controllers with a zero Manager until ctx is done.
func Run(ctx context.Context, controllers ...Controller) error {
	return (&Manager{}).Run(ctx, controllers...)
}

// Main is the Main method of a zero Manager.
func Main(controllers ...Controller) {
	(&Manager{}).Main(controllers...)
}

// Main is a main function for a controller program. It reads flags into
// m's fields, stops on SIGINT or SIGTERM, runs controllers, and exits with
// status 1 if they fail. Flags: -kubeconfig, -watch-namespace,
// -leader-elect, -shards, -metrics-addr, -webhook-addr, -webhook-service,
// -webhook-url, -serve-addr, -token-dir, and -log-level. Each flag defaults
// to its field's value. Main leaves out a flag that the program defines
// itself on flag.CommandLine, and logs a warning. -log-level sets the
// text handler's level. A program that blank-imports clog/gcp/init keeps
// that Cloud Logging handler, and LOG_LEVEL sets its level.
//
// Run as "PROGRAM generate -registry=REGISTRY", from the program's module,
// Main instead builds the program into an image on Chainguard's static
// base image, pushes it to REGISTRY, and writes YAML for kubectl apply that
// installs it: a service account, RBAC rules for the types and APIs the
// program uses, a Deployment, a Service for its webhooks and its Serve
// handler, a PersistentVolumeClaim for its Volume, and its namespace,
// unless -namespace names another. The YAML follows m's Name, Namespace,
// LeaseNamespace, LeaderElection, and Shards.
func (m *Manager) Main(controllers ...Controller) {
	if len(os.Args) > 1 && os.Args[1] == "generate" {
		ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
		err := m.generate(ctx, os.Args[2:], controllers, os.Stdout, os.Stderr)
		stop()
		switch {
		case errors.Is(err, flag.ErrHelp):
		case err != nil:
			log.Fatal(err)
		}
		return
	}
	flag.Usage = func() {
		name := filepath.Base(os.Args[0])
		fmt.Fprintf(flag.CommandLine.Output(), "Usage: %s [flags]\n       %s generate -registry=REGISTRY [flags] | kubectl apply -f -\n\nFlags:\n", name, name)
		flag.PrintDefaults()
	}
	skipped := m.flags(flag.CommandLine)
	flag.Parse()
	setLogger(&m.logLevel)
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()
	ctx = clog.WithLogger(ctx, clog.NewLogger(slog.Default()))
	for _, name := range skipped {
		clog.FromContext(ctx).Warn("the program defines this flag, so kube doesn't read it", "flag", "-"+name)
	}
	if err := m.Run(ctx, controllers...); err != nil {
		clog.FromContext(ctx).Error("exiting", "err", err)
		stop()
		os.Exit(1)
	}
}

// setLogger leaves a Cloud Logging handler in place. clog/gcp/init
// installs that handler from LOG_LEVEL before main runs. A program
// without that import gets a text handler at level, which -log-level sets.
func setLogger(level slog.Leveler) {
	if _, ok := slog.Default().Handler().(*gcp.Handler); ok {
		return
	}
	slog.SetDefault(slog.New(slog.NewTextHandler(os.Stderr, &slog.HandlerOptions{Level: level})))
}

// flags defines Main's flags on fs, with m's fields as their defaults,
// except those that fs already has, such as flags that the program defines
// itself. It returns the names of the flags that it skipped. -log-level
// sets m.logLevel, which setLogger reads for the text handler.
func (m *Manager) flags(fs *flag.FlagSet) (skipped []string) {
	own := flag.NewFlagSet("", flag.ContinueOnError)
	own.StringVar(&m.Kubeconfig, "kubeconfig", m.Kubeconfig, "path to a kubeconfig file")
	own.StringVar(&m.Namespace, "watch-namespace", m.Namespace, "watch only this namespace")
	own.BoolVar(&m.LeaderElection, "leader-elect", m.LeaderElection, "reconcile only while holding a Lease")
	own.IntVar(&m.Shards, "shards", max(m.Shards, 1), "split reconciles across replicas in this many shards, each held through a Lease")
	own.StringVar(&m.Addr, "metrics-addr", m.Addr, "address for /healthz, /readyz, and /metrics, for example :8080")
	own.StringVar(&m.WebhookAddr, "webhook-addr", cmp.Or(m.WebhookAddr, ":9443"), "address for HTTPS webhooks")
	own.StringVar(&m.WebhookService, "webhook-service", m.WebhookService, "Service, as name or namespace/name, through which the API server reaches the webhooks")
	own.StringVar(&m.WebhookURL, "webhook-url", m.WebhookURL, "base https URL through which the API server reaches the webhooks, outside the cluster")
	own.StringVar(&m.ServeAddr, "serve-addr", cmp.Or(m.ServeAddr, ":8081"), "address for the HTTP handler passed to kube.Serve")
	own.StringVar(&m.TokenDir, "token-dir", m.TokenDir, "directory of service account tokens for kube.RequestToken, by audience")
	own.Var(&m.logLevel, "log-level", "log messages at this `level` and above: debug, info, warn, or error. A program that blank-imports clog/gcp/init takes the level from LOG_LEVEL")
	own.VisitAll(func(f *flag.Flag) {
		if fs.Lookup(f.Name) != nil {
			skipped = append(skipped, f.Name)
			return
		}
		fs.Var(f.Value, f.Name, f.Usage)
	})
	return skipped
}

func (m *Manager) init(ctx context.Context) error {
	if m.Name == "" {
		m.Name = filepath.Base(os.Args[0])
	}
	if m.client == nil {
		var cfg *client.Config
		var err error
		if m.Transport != nil && m.Kubeconfig == "" {
			cfg = &client.Config{
				Host:      "http://kube.local",
				Namespace: m.Namespace,
				Source:    "custom transport",
				Transport: m.Transport,
			}
		} else {
			cfg, err = client.Load(m.Kubeconfig)
			if err != nil {
				return err
			}
			cfg.Transport = m.Transport
		}
		cfg.Compression = m.Compression
		if m.client, err = client.New(cfg, m.Name+" (kube; github.com/imjasonh/playground/kube)"); err != nil {
			return err
		}
		clog.FromContext(ctx).Info("connecting", "host", cfg.Host, "config", cfg.Source)
	}
	m.metrics = newMetrics()
	m.events = newEventWriter(m.client, m.metrics)
	m.tracker = newTracker()
	m.caches = map[cacheKey]cache{}
	m.resolved = map[*typeInfo]resolved{}
	m.crdCalls = map[*typeInfo]*crdCall{}
	m.metrics.gauge("kube_cache_objects", "Objects held in each cache.", func() []sample {
		m.mu.Lock()
		defer m.mu.Unlock()
		var out []sample
		for k, c := range m.caches {
			out = append(out, sample{labels: []string{"type", k.ti.String(), "namespace", k.namespace, "selector", k.selector}, value: float64(c.size())})
		}
		return out
	})
	m.metrics.gauge("kube_cache_undecodable_objects", "Objects that each cache skips because they don't decode as its type.", func() []sample {
		m.mu.Lock()
		defer m.mu.Unlock()
		// Controllers with the same selector have separate caches of the
		// same objects.
		n := map[[3]string]int{}
		for _, c := range slices.AppendSeq(slices.Clone(m.unshared), maps.Values(m.caches)) {
			ns, sel := c.filter()
			k := [3]string{c.typeInfo().String(), ns, sel}
			n[k] = max(n[k], c.undecodable())
		}
		var out []sample
		for k, v := range n {
			out = append(out, sample{labels: []string{"type", k[0], "namespace", k[1], "selector", k[2]}, value: float64(v)})
		}
		return out
	})
	m.metrics.gauge("kube_tracked_dependencies", "Objects and queries that reconciles read.", func() []sample {
		return []sample{{value: float64(m.tracker.size())}}
	})
	return nil
}

// Run resolves the tags in the program's image flags, runs Setup, connects
// to the cluster, and runs controllers until ctx is done. It returns nil
// when ctx is canceled, or an error if a tag doesn't resolve, Setup fails,
// or the manager can't start.
func (m *Manager) Run(ctx context.Context, controllers ...Controller) error {
	if err := m.resolveImageFlags(ctx); err != nil {
		return err
	}
	if m.Setup != nil {
		if err := m.Setup(ctx); err != nil {
			return err
		}
	}
	if err := m.init(ctx); err != nil {
		return err
	}
	parent := ctx
	ctx, cancel := context.WithCancelCause(ctx)
	m.runCtx = ctx
	m.controllers = controllers
	// stops run in reverse order once ctx is canceled, so each part stops
	// after the parts that use it.
	var stops []func()
	defer func() {
		cancel(nil)
		for i := len(stops) - 1; i >= 0; i-- {
			stops[i]()
		}
	}()
	// startFailed reports a failure to start. If the caller stopped the
	// manager meanwhile, it stops cleanly. If a server failed, which
	// canceled ctx and so made this step fail, it reports the server's
	// error.
	startFailed := func(err error) error {
		switch {
		case parent.Err() != nil:
			return nil
		case ctx.Err() != nil:
			return context.Cause(ctx)
		}
		return err
	}
	if m.Addr != "" {
		srv, err := m.serve(ctx)
		if err != nil {
			return err
		}
		stops = append(stops, func() { srv.Close() })
	}
	stops = append(stops, m.waitForCaches, m.events.start(ctx))
	for _, c := range controllers {
		if err := c.prepare(ctx, m); err != nil {
			return startFailed(err)
		}
	}
	if m.needsWebhooks() {
		if err := m.hooks.start(ctx); err != nil {
			return startFailed(err)
		}
		stops = append(stops, m.hooks.stop)
	} else if err := (&webhookServer{m: m}).applyConfigurations(ctx); err != nil {
		// An earlier version of the program may have left webhook
		// configurations whose webhooks no longer answer.
		clog.FromContext(ctx).Warn("removing stale webhook configurations failed", "err", err)
	}
	var reconcilers, others []Controller
	for _, c := range controllers {
		if c.reconciles() {
			reconcilers = append(reconcilers, c)
		} else {
			others = append(others, c)
		}
	}
	var servers sync.WaitGroup
	stops = append(stops, servers.Wait)
	for _, c := range others {
		servers.Go(func() {
			if err := c.run(ctx); err != nil {
				cancel(fmt.Errorf("%s: %w", c.controllerName(), err))
			}
		})
	}
	if len(reconcilers) > 0 && (m.LeaderElection || m.Shards > 1) {
		m.sharder = newSharder(m)
		done := make(chan struct{})
		go func() {
			defer close(done)
			m.sharder.run(ctx)
		}()
		// Release the shards after reconciles stop, so the replica that
		// takes a shard over never overlaps a reconcile still running here.
		stops = append(stops, func() {
			<-done
			m.sharder.releaseAll()
		})
		select {
		case <-m.sharder.first:
		case <-ctx.Done():
		}
	}
	var wg sync.WaitGroup
	stops = append(stops, wg.Wait)
	if ctx.Err() == nil {
		// Reconcilers install their CustomResourceDefinitions in setup, and
		// the objects that Install applies may need them.
		for _, c := range slices.Concat(reconcilers, others) {
			if err := c.setup(ctx, m); err != nil {
				return startFailed(err)
			}
		}
		m.started.Store(true)
		for _, c := range reconcilers {
			wg.Go(func() {
				if err := c.run(ctx); err != nil {
					cancel(fmt.Errorf("controller %s: %w", c.controllerName(), err))
				}
			})
		}
	}
	<-ctx.Done()
	if parent.Err() != nil {
		// The caller stopped the manager, perhaps with a cause, such as the
		// signal that signal.NotifyContext received.
		return nil
	}
	return context.Cause(ctx)
}

// waitForCaches waits for every cache's goroutine to return.
func (m *Manager) waitForCaches() {
	m.mu.Lock()
	done := slices.Clone(m.cacheDone)
	m.mu.Unlock()
	for _, d := range done {
		<-d
	}
}

func (m *Manager) serve(ctx context.Context) (*http.Server, error) {
	mux := http.NewServeMux()
	mux.HandleFunc("/healthz", func(w http.ResponseWriter, r *http.Request) { fmt.Fprintln(w, "ok") })
	// A standby replica is ready once its webhooks and Serve handler serve:
	// the Service must send their requests to it, though it doesn't
	// reconcile.
	mux.HandleFunc("/readyz", func(w http.ResponseWriter, r *http.Request) {
		m.mu.Lock()
		hooks := m.hooks
		m.mu.Unlock()
		if !hooks.serving() {
			http.Error(w, "webhooks are not serving", http.StatusServiceUnavailable)
			return
		}
		for _, c := range m.controllers {
			if !c.reconciles() && !c.synced() {
				http.Error(w, c.controllerName()+" is not serving", http.StatusServiceUnavailable)
				return
			}
		}
		if m.started.Load() {
			for _, c := range m.controllers {
				if c.reconciles() && !c.synced() {
					http.Error(w, "controller "+c.controllerName()+" is not synced", http.StatusServiceUnavailable)
					return
				}
			}
		}
		fmt.Fprintln(w, "ok")
	})
	mux.HandleFunc("/metrics", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "text/plain; version=0.0.4")
		m.metrics.write(w)
	})
	ln, err := net.Listen("tcp", m.Addr)
	if err != nil {
		return nil, err
	}
	srv := &http.Server{Handler: mux, ReadHeaderTimeout: 10 * time.Second}
	go func() {
		if err := srv.Serve(ln); err != nil && !errors.Is(err, http.ErrServerClosed) {
			clog.FromContext(ctx).Error("health server failed", "err", err)
		}
	}()
	clog.FromContext(ctx).Info("serving health and metrics", "addr", ln.Addr().String())
	return srv, nil
}

func (m *Manager) newID() int { return int(m.ids.Add(1)) }

func (m *Manager) informerConfig(res resolved, namespace, selector, ownerKey string) informerConfig {
	if !res.namespaced {
		namespace = ""
	}
	return informerConfig{
		namespace: namespace,
		selector:  selector,
		ownerKey:  ownerKey,
		streaming: !m.DisableStreamingLists,
		intern:    !m.DisableInterning,
		protobuf:  !m.DisableProtobuf,
	}
}

// resolve finds how the server serves ti, using discovery unless the type's
// tag already says.
func (m *Manager) resolve(ctx context.Context, ti *typeInfo) (resolved, error) {
	m.mu.Lock()
	r, ok := m.resolved[ti]
	m.mu.Unlock()
	if ok {
		return r, nil
	}
	if ti.plural != "" && ti.scope != "" {
		r = resolved{apiVersion: ti.apiVersion, plural: ti.plural, namespaced: ti.scope == "Namespaced"}
	} else {
		ar, err := m.client.Resource(ctx, ti.apiVersion, ti.kind)
		if err != nil {
			return resolved{}, err
		}
		r = resolved{apiVersion: ti.apiVersion, plural: ar.Name, namespaced: ar.Namespaced}
	}
	m.mu.Lock()
	m.resolved[ti] = r
	m.mu.Unlock()
	return r, nil
}

// ensureType makes sure the cluster serves a controller's primary type,
// installing a CustomResourceDefinition for types the program defines.
func (m *Manager) ensureType(ctx context.Context, crd crdSpec) (resolved, error) {
	if crd.ti.custom {
		if err := m.installCRD(ctx, crd); err != nil {
			return resolved{}, err
		}
	}
	return m.resolve(ctx, crd.ti)
}

// crdCall is one run of ensureCRD for a type. The caller that runs it sets
// err and ctxErr, and then closes done.
type crdCall struct {
	done   chan struct{}
	err    error
	ctxErr error // the error of the caller's context, if the call failed
}

// ensureCRD creates the CustomResourceDefinition of a type that the program
// defines and owns but doesn't reconcile, if it's missing. Concurrent callers
// for a type wait for the first one and share its result. If the first one
// fails after its context ends, a waiter whose context is live takes its
// place. ensureCRD doesn't keep a failure, so the next caller tries again.
func (m *Manager) ensureCRD(ctx context.Context, ti *typeInfo) error {
	if !ti.custom {
		return nil
	}
	for {
		m.mu.Lock()
		call, ok := m.crdCalls[ti]
		if !ok {
			call = &crdCall{done: make(chan struct{})}
			m.crdCalls[ti] = call
		}
		m.mu.Unlock()
		if !ok {
			return m.runCRDCall(ctx, ti, call)
		}
		select {
		case <-call.done:
		case <-ctx.Done():
			return ctx.Err()
		}
		if call.ctxErr == nil || ctx.Err() != nil {
			return call.err
		}
	}
}

// runCRDCall runs call, the entry for ti in m.crdCalls. If the call fails or
// panics, runCRDCall removes the entry before it closes call.done, so that a
// waiter that tries again never finds the finished call.
func (m *Manager) runCRDCall(ctx context.Context, ti *typeInfo, call *crdCall) error {
	finished := false
	defer func() {
		if !finished {
			call.err = fmt.Errorf("creating CustomResourceDefinition %s panicked", crdSpec{ti: ti}.name())
		}
		if call.err != nil {
			call.ctxErr = ctx.Err()
			m.mu.Lock()
			delete(m.crdCalls, ti)
			m.mu.Unlock()
		}
		close(call.done)
	}()
	if !m.reconciled(ti) {
		call.err = m.createCRD(ctx, ti)
	}
	finished = true
	return call.err
}

// reconciled reports whether a controller in the program reconciles ti's
// type, and so installs the type's CustomResourceDefinition.
func (m *Manager) reconciled(ti *typeInfo) bool {
	return slices.ContainsFunc(m.controllers, func(c Controller) bool {
		d, err := c.describe()
		return err == nil && d.reconciles && d.ti.custom && d.ti.group == ti.group && d.ti.plural == ti.plural
	})
}

// labelValue makes s a valid label value.
func labelValue(s string) string {
	s = strings.Map(func(r rune) rune {
		if r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' || r >= '0' && r <= '9' || r == '-' || r == '_' || r == '.' {
			return r
		}
		return '-'
	}, s)
	if len(s) > 63 {
		s = s[:63]
	}
	return strings.Trim(s, "-_.")
}

// cache returns the cache for key, creating and starting it if needed.
func (m *Manager) cacheFor(key cacheKey, res resolved, ownerKey string, onCreate func(cache)) cache {
	m.mu.Lock()
	defer m.mu.Unlock()
	if c, ok := m.caches[key]; ok {
		return c
	}
	id := m.newID()
	c := key.ti.newCache(id, res, m.client, m.informerConfig(res, key.namespace, key.selector, ownerKey), m.metrics)
	c.onChange(func(old, new *ObjectMeta, initial bool) {
		if !initial {
			m.tracker.changed(id, old, new)
		}
	})
	if onCreate != nil {
		onCreate(c)
	}
	m.caches[key] = c
	done := make(chan struct{})
	m.cacheDone = append(m.cacheDone, done)
	go func() {
		defer close(done)
		c.run(m.runCtx)
	}()
	return c
}

// adopt returns the cache that a controller with the primary informer inf
// reads. If inf watches the same objects that Get and List would, that's the
// shared cache for its type: the one that already exists, or else inf, which
// adopt registers as that cache. Otherwise adopt registers inf as an unshared
// cache, so that the process's writes show in it.
func (m *Manager) adopt(ti *typeInfo, res resolved, cfg informerConfig, inf cache) cache {
	key := cacheKey{ti: ti, namespace: m.informerConfig(res, m.Namespace, "", "").namespace}
	m.mu.Lock()
	defer m.mu.Unlock()
	if cfg.namespace != key.namespace || cfg.selector != "" {
		m.unshared = append(m.unshared, inf)
		return inf
	}
	if c, ok := m.caches[key]; ok {
		return c
	}
	id := inf.id()
	inf.onChange(func(old, new *ObjectMeta, initial bool) {
		if !initial {
			m.tracker.changed(id, old, new)
		}
	})
	m.caches[key] = inf
	return inf
}

func (m *Manager) source(ctx context.Context, ti *typeInfo) (source, error) {
	res, err := m.resolve(ctx, ti)
	if err != nil {
		return nil, err
	}
	c := m.cacheFor(cacheKey{ti: ti, namespace: m.informerConfig(res, m.Namespace, "", "").namespace}, res, "", nil)
	return c, c.waitSynced(ctx)
}

func (m *Manager) existing(ti *typeInfo) source {
	m.mu.Lock()
	defer m.mu.Unlock()
	res, ok := m.resolved[ti]
	if !ok {
		return nil
	}
	if c, ok := m.caches[cacheKey{ti: ti, namespace: m.informerConfig(res, m.Namespace, "", "").namespace}]; ok {
		return c
	}
	return nil
}

func (m *Manager) children(ctx context.Context, c *core, ti *typeInfo) (source, error) {
	if err := m.ensureCRD(ctx, ti); err != nil {
		return nil, err
	}
	return m.childSource(ctx, c, ti, true)
}

// childSource returns the cache of ti objects that controller c owns. It
// selects them by the controller label, so it holds only those objects.
func (m *Manager) childSource(ctx context.Context, c *core, ti *typeInfo, wait bool) (source, error) {
	res, err := m.resolve(ctx, ti)
	if err != nil {
		return nil, err
	}
	key := cacheKey{ti: ti, namespace: m.informerConfig(res, m.Namespace, "", "").namespace, selector: c.labels.controller + "=" + c.name}
	src := m.cacheFor(key, res, c.labels.owner, func(cc cache) {
		cc.onChange(func(old, new *ObjectMeta, initial bool) {
			p := priorityFor(initial)
			for _, om := range []*ObjectMeta{old, new} {
				if om == nil {
					continue
				}
				if owner, ok := om.Annotations[c.labels.owner]; ok {
					c.enqueue(parseKey(owner), p)
				}
			}
		})
	})
	c.mu.Lock()
	if c.children == nil {
		c.children = map[*typeInfo]source{}
	}
	c.children[ti] = src
	c.mu.Unlock()
	if !wait {
		return src, nil
	}
	return src, src.waitSynced(ctx)
}

func (m *Manager) fetch(ctx context.Context, ti *typeInfo, k Key) (any, error) {
	res, err := m.resolve(ctx, ti)
	if err != nil {
		return nil, err
	}
	obj := reflect.New(ti.goType).Interface()
	if err := m.client.Get(ctx, res.path(k.Namespace, k.Name), obj); err != nil {
		if client.IsNotFound(err) {
			return nil, nil
		}
		return nil, err
	}
	o := obj.(interface{ object() *Object }).object()
	o.APIVersion, o.Kind = ti.apiVersion, ti.kind
	return obj, nil
}

func (m *Manager) deps() *tracker { return m.tracker }

func priorityFor(initial bool) queue.Priority {
	if initial {
		return queue.Low
	}
	return queue.High
}

func parseKey(s string) Key {
	if ns, name, ok := strings.Cut(s, "/"); ok {
		return Key{Namespace: ns, Name: name}
	}
	return Key{Name: s}
}
