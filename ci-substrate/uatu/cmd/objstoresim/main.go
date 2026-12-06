// Command objstoresim runs a minimal in-memory objectstore.ControlProviderServer
// and grpc.health.v1.HealthServer over a Unix socket in uatu's VirtualNet so
// unmodified go.ate.dev/substrate/cmd/ateapi can boot and exercise snapshot
// cleanup/copy RPCs deterministically.
package main

import (
	"context"
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"time"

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
	if gcsAddr := os.Getenv("OBJSTORESIM_GCS_ADDR"); gcsAddr != "" {
		gcsLn, err := net.Listen("tcp", gcsAddr)
		if err != nil {
			panic(err)
		}
		mux := http.NewServeMux()
		mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
			_, _ = io.Copy(io.Discard, r.Body)
			_ = r.Body.Close()
			w.Header().Set("Content-Type", "application/json")
			w.WriteHeader(http.StatusOK)
			_, _ = w.Write([]byte(`{"bucket":"sim-bucket","name":"placeholder","size":"0"}`))
		})
		httpSrv := &http.Server{Handler: mux, ReadHeaderTimeout: 5 * time.Second}
		go func() {
			if err := httpSrv.Serve(gcsLn); err != nil && err != http.ErrServerClosed {
				fmt.Fprintf(os.Stderr, "objstoresim gcs serve: %v\n", err)
			}
		}()
		outf("OBJSTORESIM_GCS_READY addr=%s\n", gcsAddr)
	}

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
