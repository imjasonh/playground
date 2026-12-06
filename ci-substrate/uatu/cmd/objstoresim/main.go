// Command objstoresim runs a minimal in-memory objectstore.ControlProviderServer
// and grpc.health.v1.HealthServer over a Unix socket in uatu's VirtualNet so
// unmodified go.ate.dev/substrate/cmd/ateapi can boot and exercise snapshot
// cleanup/copy RPCs deterministically.
package main

import (
	"context"
	"fmt"
	"net"
	"os"

	objectstore "go.ate.dev/substrate/api/objectstore/v1"
	"google.golang.org/grpc"
	"google.golang.org/grpc/health"
	healthpb "google.golang.org/grpc/health/grpc_health_v1"
)

type simControlProvider struct {
	objectstore.UnimplementedControlProviderServer
}

func (s *simControlProvider) CleanupSnapshot(_ context.Context, req *objectstore.CleanupSnapshotRequest) (*objectstore.CleanupSnapshotResponse, error) {
	outf("OBJSTORE_RPC method=CleanupSnapshot req=%s\n", req.String())
	return &objectstore.CleanupSnapshotResponse{}, nil
}

func (s *simControlProvider) CopySnapshot(_ context.Context, req *objectstore.CopySnapshotRequest) (*objectstore.CopySnapshotResponse, error) {
	outf("OBJSTORE_RPC method=CopySnapshot req=%s\n", req.String())
	return &objectstore.CopySnapshotResponse{}, nil
}

func main() {
	sock := os.Getenv("OBJSTORESIM_SOCK")
	if sock == "" {
		sock = "/run/objectstore-plugin/control.sock"
	}
	ln, err := net.Listen("unix", sock)
	if err != nil {
		panic(err)
	}
	srv := grpc.NewServer()
	hs := health.NewServer()
	hs.SetServingStatus("", healthpb.HealthCheckResponse_SERVING)
	healthpb.RegisterHealthServer(srv, hs)
	objectstore.RegisterControlProviderServer(srv, &simControlProvider{})
	outf("OBJSTORESIM_READY sock=%s\n", sock)
	if err := srv.Serve(ln); err != nil {
		fmt.Fprintf(os.Stderr, "objstoresim serve: %v\n", err)
	}
}

func outf(format string, a ...any) { fmt.Printf(format, a...) } // pasta:ignore
