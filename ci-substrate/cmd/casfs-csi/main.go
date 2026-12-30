// Command casfs-csi is the CSI driver that mounts casfs inputs volumes for
// Substrate actors on the node it runs on. It runs as a DaemonSet on the
// worker nodes beside cascache, serves the CSI Node service on a unix socket
// in the kubelet plugins directory for atelet, and the Controller and
// Identity services on TCP for ateapi. Each volume it publishes is a casfs
// inputs volume for one tenant's instance, fetched from the node-local
// cascache with that tenant's token. Only an actor in the atespace that the
// ExternalVolumeClass names can have one. An actor's inputs come from its own node,
// and the sandbox holds no credential.
package main

import (
	"context"
	"errors"
	"log/slog"
	"net"
	"os"
	"os/signal"
	"path/filepath"
	"syscall"
	"time"

	_ "github.com/chainguard-dev/clog/gcp/init"
	"github.com/sethvargo/go-envconfig"
	ateapi "go.ate.dev/substrate/api/ateapi/v1"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/health"
	healthpb "google.golang.org/grpc/health/grpc_health_v1"

	"github.com/imjasonh/playground/ci-substrate/internal/csidriver"
	"github.com/imjasonh/playground/ci-substrate/internal/remote"
	"github.com/imjasonh/playground/ci-substrate/internal/substrate"
	"github.com/imjasonh/playground/ci-substrate/internal/telemetry"
	"github.com/imjasonh/playground/ci-substrate/internal/tenant"
	"github.com/imjasonh/playground/ci-substrate/internal/tlscfg"
)

type config struct {
	// Socket is the unix socket atelet dials for the Node service:
	// /var/lib/kubelet/plugins/<driver>/csi.sock on the host, mounted into
	// the pod.
	Socket string `env:"CSI_SOCKET, default=/csi/csi.sock"`
	// ControllerAddr is the TCP address ateapi dials for the Controller
	// service, through the driver's Service.
	ControllerAddr string `env:"CONTROLLER_ADDR, default=:9095"`
	// HealthAddr is the plaintext TCP address for kubelet gRPC readiness
	// probes when ControllerAddr requires mTLS. Empty disables the separate
	// health listener.
	HealthAddr string `env:"HEALTH_ADDR, default=:9096"`
	// TargetBaseDir confines NodePublishVolume and NodeUnpublishVolume to
	// paths under this directory.
	TargetBaseDir string `env:"TARGET_BASE_DIR, default=/var/lib/ate"`
	// TLS server credentials for the TCP Controller service (CsiDriver.tls);
	// when unset, the Controller listener serves plaintext gRPC.
	TLSCertFile               string   `env:"TLS_CERT_FILE"`
	TLSKeyFile                string   `env:"TLS_KEY_FILE"`
	TLSClientCAFile           string   `env:"TLS_CLIENT_CA_FILE"`
	TLSAllowedClientSPIFFEIDs []string `env:"TLS_ALLOWED_CLIENT_SPIFFE_IDS"`
	// CacheAddr is the node-local cascache that volumes read from.
	CacheAddr string `env:"CACHE_ADDR, required"`
	// NodeID is the node's name, from the downward API.
	NodeID string `env:"NODE_ID, required"`
	// Tenants is the JSON tenant table that cas and cascache read: tokens to
	// instance names. The driver fetches as the tenant whose instance a
	// volume's ExternalVolumeClass names.
	Tenants string `env:"TENANTS, required"`
	// AteAddr is Substrate's control API, which the driver asks which
	// atespace an actor is in. AteServerName is the name on its serving
	// certificate and the audience of the token in AteTokenFile. The
	// driver's ServiceAccount needs the viewer role in each atespace whose
	// ExternalVolumeClass it serves.
	AteAddr       string `env:"ATE_ADDR, default=api.ate-system.svc:443"`
	AteServerName string `env:"ATE_SERVER_NAME, default=api.ate-system.svc"`
	AteCAFile     string `env:"ATE_CA_FILE, default=/run/ate/trust-bundle.pem"`
	AteTokenFile  string `env:"ATE_TOKEN_FILE, default=/run/ate/token"`
}

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM, os.Interrupt)
	defer stop()
	var c config
	envconfig.MustProcess(ctx, &c)
	shutdown, err := telemetry.Setup(ctx, "casfs-csi")
	if err != nil {
		slog.Error("setting up telemetry", "err", err)
		os.Exit(1)
	}
	defer func() {
		sctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
		defer cancel()
		if err := shutdown(sctx); err != nil {
			slog.Error("flushing telemetry", "err", err)
		}
	}()

	tenants, err := tenant.LoadJSON([]byte(c.Tenants))
	if err != nil {
		slog.Error("parsing tenants", "err", err)
		os.Exit(1)
	}
	conn, err := grpc.NewClient(c.CacheAddr, append(telemetry.DialOptions(), grpc.WithTransportCredentials(insecure.NewCredentials()))...)
	if err != nil {
		slog.Error("dialing cache", "addr", c.CacheAddr, "err", err)
		os.Exit(1)
	}
	defer conn.Close()

	ateConn, err := substrate.Dial(c.AteAddr, c.AteServerName, c.AteCAFile, c.AteTokenFile)
	if err != nil {
		slog.Error("dialing Substrate", "addr", c.AteAddr, "err", err)
		os.Exit(1)
	}
	defer ateConn.Close()

	driver, err := csidriver.New(csidriver.Config{
		NodeID:        c.NodeID,
		Fetcher:       remote.NewClient(conn),
		Tenants:       tenants,
		Actors:        substrate.NewDirectory(ateapi.NewControlClient(ateConn)),
		TargetBaseDir: c.TargetBaseDir,
	})
	if err != nil {
		slog.Error("configuring driver", "err", err)
		os.Exit(1)
	}

	// Serve the privileged Node service ONLY on the host-local Unix socket
	// that atelet dials, never on the cluster-reachable TCP Controller port.
	nodeSrv := grpc.NewServer(telemetry.ServerOptions()...)
	driver.RegisterNode(nodeSrv)

	ctrlOpts := telemetry.ServerOptions()
	tlsOpt, err := (tlscfg.ServerConfig{
		CertFile:               c.TLSCertFile,
		KeyFile:                c.TLSKeyFile,
		ClientCAFile:           c.TLSClientCAFile,
		AllowedClientSPIFFEIDs: c.TLSAllowedClientSPIFFEIDs,
	}).ServerOption()
	if err != nil {
		slog.Error("configuring controller TLS", "err", err)
		os.Exit(1)
	}
	if tlsOpt != nil {
		ctrlOpts = append(ctrlOpts, tlsOpt)
	}
	ctrlSrv := grpc.NewServer(ctrlOpts...)
	driver.RegisterController(ctrlSrv)
	hs := health.NewServer()
	hs.SetServingStatus("", healthpb.HealthCheckResponse_SERVING)
	healthpb.RegisterHealthServer(ctrlSrv, hs)

	var healthSrv *grpc.Server
	var healthLis net.Listener
	if c.HealthAddr != "" {
		healthSrv = grpc.NewServer()
		healthpb.RegisterHealthServer(healthSrv, hs)
		healthLis, err = net.Listen("tcp", c.HealthAddr)
		if err != nil {
			slog.Error("listen", "health", c.HealthAddr, "err", err)
			os.Exit(1)
		}
	}

	if err := os.MkdirAll(filepath.Dir(c.Socket), 0o755); err != nil {
		slog.Error("creating socket directory", "dir", filepath.Dir(c.Socket), "err", err)
		os.Exit(1)
	}
	// A socket left by an earlier process would refuse the listen.
	if err := os.Remove(c.Socket); err != nil && !errors.Is(err, os.ErrNotExist) {
		slog.Error("removing stale socket", "path", c.Socket, "err", err)
		os.Exit(1)
	}
	unixLis, err := net.Listen("unix", c.Socket)
	if err != nil {
		slog.Error("listen", "socket", c.Socket, "err", err)
		os.Exit(1)
	}
	tcpLis, err := net.Listen("tcp", c.ControllerAddr)
	if err != nil {
		slog.Error("listen", "addr", c.ControllerAddr, "err", err)
		os.Exit(1)
	}
	slog.Info("casfs-csi serving", "driver", csidriver.DriverName, "node", c.NodeID, "socket", c.Socket, "controller", c.ControllerAddr, "health", c.HealthAddr, "cache", c.CacheAddr, "tls", tlsOpt != nil)

	errc := make(chan error, 3)
	go func() { errc <- nodeSrv.Serve(unixLis) }()
	go func() { errc <- ctrlSrv.Serve(tcpLis) }()
	if healthSrv != nil {
		go func() { errc <- healthSrv.Serve(healthLis) }()
	}
	select {
	case <-ctx.Done():
		slog.Info("shutting down")
	case err := <-errc:
		slog.Error("serve", "err", err)
	}
	hs.Shutdown()
	if healthSrv != nil {
		healthSrv.GracefulStop()
	}
	ctrlSrv.GracefulStop()
	nodeSrv.GracefulStop()
	// A mount this process leaves behind would hang the sandbox that reads
	// it, so drop them all; atelet publishes again when the actor resumes.
	if err := driver.Close(); err != nil {
		slog.Error("unmounting volumes", "err", err)
		os.Exit(1)
	}
}
