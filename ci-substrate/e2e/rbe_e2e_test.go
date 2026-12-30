package e2e_test

import (
	"bytes"
	"context"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/sha256"
	"crypto/tls"
	"crypto/x509"
	"encoding/base64"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	longrunning "cloud.google.com/go/longrunning/autogen/longrunningpb"
	assetpb "github.com/bazelbuild/remote-apis/build/bazel/remote/asset/v1"
	repb "github.com/bazelbuild/remote-apis/build/bazel/remote/execution/v2"
	logstreampb "github.com/bazelbuild/remote-apis/build/bazel/remote/logstream/v1"
	"github.com/container-storage-interface/spec/lib/go/csi"
	"github.com/google/uuid"
	"github.com/klauspost/compress/zstd"
	"github.com/sethvargo/go-envconfig"
	"google.golang.org/genproto/googleapis/bytestream"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/known/durationpb"

	workerv1 "github.com/imjasonh/playground/ci-substrate/api/worker/v1"
	"github.com/imjasonh/playground/ci-substrate/internal/cache"
	"github.com/imjasonh/playground/ci-substrate/internal/digest"
	"github.com/imjasonh/playground/ci-substrate/internal/graph"
	"github.com/imjasonh/playground/ci-substrate/internal/platform"
	"github.com/imjasonh/playground/ci-substrate/internal/reconciler"
	"github.com/imjasonh/playground/ci-substrate/internal/remote"
	"github.com/imjasonh/playground/ci-substrate/internal/tenant"
	"github.com/imjasonh/playground/ci-substrate/internal/tree"
)

type e2eConfig struct {
	OriginAddr      string        `env:"CI_SUBSTRATE_E2E_ORIGIN_ADDR"`
	HTTPURL         string        `env:"CI_SUBSTRATE_E2E_HTTP_URL"`
	CacheAddr       string        `env:"CI_SUBSTRATE_E2E_CACHE_ADDR"`
	MetricsURL      string        `env:"CI_SUBSTRATE_E2E_CACHE_METRICS_URL"`
	InstanceA       string        `env:"CI_SUBSTRATE_E2E_INSTANCE_A, default=tenant-a"`
	Shared          string        `env:"CI_SUBSTRATE_E2E_SHARED, default=shared"`
	TokenA          string        `env:"CI_SUBSTRATE_E2E_TOKEN_A, default=tok-a"`
	TokenARO        string        `env:"CI_SUBSTRATE_E2E_TOKEN_A_RO, default=tok-a-ro"`
	TokenB          string        `env:"CI_SUBSTRATE_E2E_TOKEN_B, default=tok-b"`
	ActorJWT        bool          `env:"CI_SUBSTRATE_E2E_ACTOR_JWT"`
	EnvTag          string        `env:"CI_SUBSTRATE_E2E_ENV_TAG"`
	EnvMarker       string        `env:"CI_SUBSTRATE_E2E_ENV_MARKER"`
	CleanIsolation  bool          `env:"CI_SUBSTRATE_E2E_CLEAN_ISOLATION"`
	ExecTimeout     time.Duration `env:"CI_SUBSTRATE_E2E_EXEC_TIMEOUT, default=3m"`
	WorkerPrefix    string        `env:"CI_SUBSTRATE_E2E_WORKER_PREFIX"`
	ExpectInputMode string        `env:"CI_SUBSTRATE_E2E_EXPECT_INPUT_MODE"`
}

type e2eEnv struct {
	e2eConfig
	originConn  *grpc.ClientConn
	cacheConn   *grpc.ClientConn
	origin      *remote.Client
	cacheClient *remote.Client
}

func dialE2E(t *testing.T) *e2eEnv {
	t.Helper()
	var cfg e2eConfig
	if err := envconfig.Process(t.Context(), &cfg); err != nil {
		t.Fatalf("parsing E2E env config: %v", err)
	}
	if cfg.OriginAddr == "" {
		t.Skip("set CI_SUBSTRATE_E2E_ORIGIN_ADDR to run against a live cluster (e2e/run-kind.sh sets this)")
	}
	if cfg.CacheAddr == "" {
		cfg.CacheAddr = cfg.OriginAddr
	}
	originConn, err := grpc.NewClient(cfg.OriginAddr, grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatalf("dial origin %s: %v", cfg.OriginAddr, err)
	}
	t.Cleanup(func() { _ = originConn.Close() })

	cacheConn, err := grpc.NewClient(cfg.CacheAddr, grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatalf("dial cache %s: %v", cfg.CacheAddr, err)
	}
	t.Cleanup(func() { _ = cacheConn.Close() })

	return &e2eEnv{
		e2eConfig:   cfg,
		originConn:  originConn,
		cacheConn:   cacheConn,
		origin:      remote.NewClient(originConn),
		cacheClient: remote.NewClient(cacheConn),
	}
}

func (e *e2eEnv) ctxA(t *testing.T) context.Context {
	return tenant.Outgoing(t.Context(), e.TokenA)
}

func (e *e2eEnv) ctxARO(t *testing.T) context.Context {
	return tenant.Outgoing(t.Context(), e.TokenARO)
}

func (e *e2eEnv) ctxB(t *testing.T) context.Context {
	return tenant.Outgoing(t.Context(), e.TokenB)
}

// TestE2ECacheReuseAndIsolation verifies node-local cache reuse across tenants
// and isolation of private instances and action caches.
func TestE2ECacheReuseAndIsolation(t *testing.T) {
	e := dialE2E(t)
	ctxA, ctxB := e.ctxA(t), e.ctxB(t)

	content := []byte(fmt.Sprintf("shared build artifact %d", time.Now().UnixNano()))
	d, err := retryCall(func() (*repb.Digest, error) {
		return e.origin.Upload(ctxA, e.Shared, content)
	})
	if err != nil {
		t.Fatalf("tenant A upload: %v", err)
	}

	stats := func() cache.Stats {
		t.Helper()
		if e.MetricsURL == "" {
			return cache.Stats{}
		}
		s, err := fetchCacheStats(e.MetricsURL)
		if err != nil {
			t.Fatalf("fetch cache stats: %v", err)
		}
		return s
	}
	before := stats()

	// Cold read through node-local cascache (one origin fetch).
	if _, err := retryCall(func() ([]byte, error) {
		return e.cacheClient.Fetch(ctxA, e.Shared, d)
	}); err != nil {
		t.Fatalf("tenant A cold read: %v", err)
	}
	afterCold := stats()

	// Warm read as tenant B (node-local hit, zero origin fetches).
	got, err := retryCall(func() ([]byte, error) {
		return e.cacheClient.Fetch(ctxB, e.Shared, d)
	})
	if err != nil {
		t.Fatalf("tenant B warm read: %v", err)
	}
	if !bytes.Equal(got, content) {
		t.Fatalf("tenant B read wrong bytes from cache")
	}
	afterWarm := stats()
	if e.MetricsURL != "" {
		if n := afterCold.OriginFetches - before.OriginFetches; n != 1 {
			t.Errorf("cold read origin fetches = %d, want 1", n)
		}
		if n := afterWarm.OriginFetches - afterCold.OriginFetches; n != 0 {
			t.Errorf("warm read origin fetches = %d, want 0", n)
		}
		if n := afterWarm.Hits - afterCold.Hits; n != 1 {
			t.Errorf("warm read cache hits = %d, want 1", n)
		}
	}

	// Tenant B cannot read through tenant A's private instance or action cache.
	if _, err := e.cacheClient.Fetch(ctxB, e.InstanceA, d); status.Code(err) != codes.PermissionDenied {
		t.Errorf("tenant B reading tenant A's instance: got %v, want PermissionDenied", err)
	}
	action := digest.FromBytes([]byte(fmt.Sprintf("tenant A action %d", time.Now().UnixNano())))
	if err := e.origin.UpdateActionResult(ctxA, e.InstanceA, action, &repb.ActionResult{StdoutDigest: d}); err != nil {
		t.Fatalf("tenant A UpdateActionResult: %v", err)
	}
	if _, _, err := e.origin.GetActionResult(ctxB, e.InstanceA, action); status.Code(err) != codes.PermissionDenied {
		t.Errorf("tenant B GetActionResult in tenant A: got %v, want PermissionDenied", err)
	}
	if _, ok, err := e.origin.GetActionResult(ctxA, e.InstanceA, action); err != nil || !ok {
		t.Errorf("tenant A GetActionResult: ok=%v err=%v", ok, err)
	}
}

// TestE2EZstdCompression verifies Zstd-compressed ByteStream uploads to cas and
// Zstd-compressed BatchReadBlobs through node-local cascache.
func TestE2EZstdCompression(t *testing.T) {
	e := dialE2E(t)
	ctxA := e.ctxA(t)

	raw := bytes.Repeat([]byte("ci-substrate-zstd-e2e-payload-"), 256)
	rawDigest := digest.FromBytes(raw)
	enc, err := zstd.NewWriter(nil, zstd.WithEncoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	compressed := enc.EncodeAll(raw, nil)
	enc.Close()

	bs := bytestream.NewByteStreamClient(e.originConn)
	ws, err := bs.Write(ctxA)
	if err != nil {
		t.Fatalf("compressed Write: %v", err)
	}
	if err := ws.Send(&bytestream.WriteRequest{
		ResourceName: remote.CompressedWriteResourceName(e.InstanceA, uuid.NewString(), repb.Compressor_ZSTD, rawDigest),
		Data:         compressed,
		FinishWrite:  true,
	}); err != nil {
		t.Fatalf("sending compressed chunk: %v", err)
	}
	wresp, err := ws.CloseAndRecv()
	if err != nil {
		t.Fatalf("closing compressed write: %v", err)
	}
	if wresp.GetCommittedSize() != -1 {
		t.Errorf("compressed write committed_size = %d, want -1", wresp.GetCommittedSize())
	}

	cacheCAS := repb.NewContentAddressableStorageClient(e.cacheConn)
	bresp, err := cacheCAS.BatchReadBlobs(ctxA, &repb.BatchReadBlobsRequest{
		InstanceName:          e.InstanceA,
		Digests:               []*repb.Digest{rawDigest},
		AcceptableCompressors: []repb.Compressor_Value{repb.Compressor_ZSTD},
	})
	if err != nil || len(bresp.GetResponses()) != 1 || bresp.GetResponses()[0].GetStatus().GetCode() != 0 {
		t.Fatalf("compressed BatchReadBlobs via cascache: resp=%v err=%v", bresp, err)
	}
	if got := bresp.GetResponses()[0].GetCompressor(); got != repb.Compressor_ZSTD {
		t.Errorf("cascache BatchReadBlobs compressor = %v, want ZSTD", got)
	}
	dec, err := zstd.NewReader(nil, zstd.WithDecoderConcurrency(1))
	if err != nil {
		t.Fatal(err)
	}
	defer dec.Close()
	gotRaw, err := dec.DecodeAll(bresp.GetResponses()[0].GetData(), nil)
	if err != nil || !bytes.Equal(gotRaw, raw) {
		t.Fatalf("decompressed payload mismatch: err=%v len=%d", err, len(gotRaw))
	}
}

// TestE2EReadOnlyActionCacheAndInlining verifies that a read-only AC token sees
// update_enabled=false in GetCapabilities, is denied UpdateActionResult, and
// receives inlined outputs from GetActionResult.
func TestE2EReadOnlyActionCacheAndInlining(t *testing.T) {
	e := dialE2E(t)
	ctxA, ctxARO := e.ctxA(t), e.ctxARO(t)

	caps := repb.NewCapabilitiesClient(e.originConn)
	roCaps, err := caps.GetCapabilities(ctxARO, &repb.GetCapabilitiesRequest{InstanceName: e.InstanceA})
	if err != nil {
		t.Fatalf("read-only GetCapabilities: %v", err)
	}
	if roCaps.GetCacheCapabilities().GetActionCacheUpdateCapabilities().GetUpdateEnabled() {
		t.Error("read-only token saw update_enabled=true in GetCapabilities")
	}

	payload := []byte(fmt.Sprintf("inline-stdout-%d", time.Now().UnixNano()))
	stdoutD, err := e.origin.Upload(ctxA, e.InstanceA, payload)
	if err != nil {
		t.Fatalf("uploading stdout: %v", err)
	}
	actD := digest.FromBytes([]byte(fmt.Sprintf("ro-ac-action-%d", time.Now().UnixNano())))
	ac := repb.NewActionCacheClient(e.originConn)
	if _, err := ac.UpdateActionResult(ctxARO, &repb.UpdateActionResultRequest{
		InstanceName: e.InstanceA,
		ActionDigest: actD,
		ActionResult: &repb.ActionResult{StdoutDigest: stdoutD},
	}); status.Code(err) != codes.PermissionDenied {
		t.Errorf("read-only UpdateActionResult: got %v, want PermissionDenied", err)
	}
	if _, err := ac.UpdateActionResult(ctxA, &repb.UpdateActionResultRequest{
		InstanceName: e.InstanceA,
		ActionDigest: actD,
		ActionResult: &repb.ActionResult{StdoutDigest: stdoutD},
	}); err != nil {
		t.Fatalf("writable UpdateActionResult: %v", err)
	}
	gotAR, err := ac.GetActionResult(ctxARO, &repb.GetActionResultRequest{
		InstanceName: e.InstanceA,
		ActionDigest: actD,
		InlineStdout: true,
	})
	if err != nil {
		t.Fatalf("read-only GetActionResult: %v", err)
	}
	if !bytes.Equal(gotAR.GetStdoutRaw(), payload) {
		t.Errorf("inlined stdout = %q, want %q", gotAR.GetStdoutRaw(), payload)
	}
}

// TestE2ERemoteAsset verifies PushBlob, FetchBlob, tenant isolation, and
// read-only token denial on the Remote Asset API.
func TestE2ERemoteAsset(t *testing.T) {
	e := dialE2E(t)
	ctxA, ctxARO, ctxB := e.ctxA(t), e.ctxARO(t), e.ctxB(t)

	blobD, err := e.origin.Upload(ctxA, e.InstanceA, []byte("remote-asset-e2e"))
	if err != nil {
		t.Fatal(err)
	}
	pushClient := assetpb.NewPushClient(e.originConn)
	fetchClient := assetpb.NewFetchClient(e.originConn)
	uri := fmt.Sprintf("https://example.invalid/ci-substrate/%d.tar.zst", time.Now().UnixNano())

	if _, err := pushClient.PushBlob(ctxARO, &assetpb.PushBlobRequest{
		InstanceName: e.InstanceA,
		Uris:         []string{uri},
		BlobDigest:   blobD,
	}); status.Code(err) != codes.PermissionDenied {
		t.Errorf("read-only PushBlob: got %v, want PermissionDenied", err)
	}
	if _, err := pushClient.PushBlob(ctxA, &assetpb.PushBlobRequest{
		InstanceName: e.InstanceA,
		Uris:         []string{uri},
		Qualifiers:   []*assetpb.Qualifier{{Name: "checksum.sri", Value: "sha256-e2e"}},
		BlobDigest:   blobD,
	}); err != nil {
		t.Fatalf("PushBlob: %v", err)
	}
	fresp, err := fetchClient.FetchBlob(ctxA, &assetpb.FetchBlobRequest{
		InstanceName: e.InstanceA,
		Uris:         []string{uri},
		Qualifiers:   []*assetpb.Qualifier{{Name: "checksum.sri", Value: "sha256-e2e"}},
	})
	if err != nil || fresp.GetBlobDigest().GetHash() != blobD.GetHash() {
		t.Fatalf("FetchBlob: resp=%v err=%v", fresp, err)
	}
	if _, err := fetchClient.FetchBlob(ctxB, &assetpb.FetchBlobRequest{
		InstanceName: e.InstanceA,
		Uris:         []string{uri},
	}); status.Code(err) != codes.PermissionDenied {
		t.Errorf("tenant B FetchBlob in tenant A: got %v, want PermissionDenied", err)
	}
}

// TestE2ERemoteLogstream verifies CreateLogStream, live ByteStream write/read,
// and tenant isolation.
func TestE2ERemoteLogstream(t *testing.T) {
	e := dialE2E(t)
	ctxA, ctxB := e.ctxA(t), e.ctxB(t)

	lsClient := logstreampb.NewLogStreamServiceClient(e.originConn)
	bs := bytestream.NewByteStreamClient(e.originConn)
	ls, err := lsClient.CreateLogStream(ctxA, &logstreampb.CreateLogStreamRequest{Parent: e.InstanceA})
	if err != nil {
		t.Fatalf("CreateLogStream: %v", err)
	}
	readStream, err := bs.Read(ctxA, &bytestream.ReadRequest{ResourceName: ls.GetName()})
	if err != nil {
		t.Fatalf("logstream Read: %v", err)
	}
	writeStream, err := bs.Write(ctxA)
	if err != nil {
		t.Fatalf("logstream Write: %v", err)
	}
	const wantLog = "line-1\nline-2\n"
	if err := writeStream.Send(&bytestream.WriteRequest{
		ResourceName: ls.GetWriteResourceName(),
		Data:         []byte("line-1\n"),
	}); err != nil {
		t.Fatal(err)
	}
	if err := writeStream.Send(&bytestream.WriteRequest{
		ResourceName: ls.GetWriteResourceName(),
		WriteOffset:  int64(len("line-1\n")),
		Data:         []byte("line-2\n"),
		FinishWrite:  true,
	}); err != nil {
		t.Fatal(err)
	}
	if _, err := writeStream.CloseAndRecv(); err != nil {
		t.Fatalf("closing logstream write: %v", err)
	}
	var got bytes.Buffer
	for {
		msg, rerr := readStream.Recv()
		if rerr == io.EOF {
			break
		}
		if rerr != nil {
			t.Fatalf("reading logstream: %v", rerr)
		}
		got.Write(msg.GetData())
	}
	if got.String() != wantLog {
		t.Errorf("logstream = %q, want %q", got.String(), wantLog)
	}
	denied, err := bs.Read(ctxB, &bytestream.ReadRequest{ResourceName: ls.GetName()})
	if err == nil {
		_, err = denied.Recv()
	}
	if status.Code(err) != codes.PermissionDenied {
		t.Errorf("tenant B logstream Read: got %v, want PermissionDenied", err)
	}
}

// TestE2EExecuteGetTreeTimeoutAndCancel exercises remote execution on the live
// runner: output files/directories, CAS.GetTree, VirtualExecutionDuration,
// Operations.GetOperation, AC cache hit, Action.timeout with partial stdout,
// and Operations.CancelOperation.
func TestE2EExecuteGetTreeTimeoutAndCancel(t *testing.T) {
	e := dialE2E(t)
	ctxA, ctxB := e.ctxA(t), e.ctxB(t)
	execer := repb.NewExecutionClient(e.originConn)
	ops := longrunning.NewOperationsClient(e.originConn)
	casClient := repb.NewContentAddressableStorageClient(e.originConn)

	content := fmt.Sprintf("hello from tenant A at %d\n", time.Now().UnixNano())
	input, err := e.origin.Upload(ctxA, e.InstanceA, []byte(content))
	if err != nil {
		t.Fatalf("uploading input: %v", err)
	}
	root := mustUploadProto(ctxA, t, e.origin, e.InstanceA, &repb.Directory{
		Files: []*repb.FileNode{{Name: "input.txt", Digest: input}},
	})
	cmd := mustUploadProto(ctxA, t, e.origin, e.InstanceA, &repb.Command{
		Arguments:   []string{"sh", "-c", "tr a-z A-Z < input.txt > out/upper.txt && mkdir -p out/tree && cp input.txt out/tree/copy.txt && echo done"},
		OutputPaths: []string{"out/upper.txt", "out/tree"},
	})
	action := mustUploadProto(ctxA, t, e.origin, e.InstanceA, &repb.Action{
		CommandDigest:   cmd,
		InputRootDigest: root,
	})

	// Tenant B cannot execute in tenant A's instance.
	if _, _, err := runAction(ctxB, execer, e.InstanceA, action, e.ExecTimeout); status.Code(err) != codes.PermissionDenied {
		t.Errorf("tenant B Execute in tenant A: got %v, want PermissionDenied", err)
	}

	opName, resp, err := runAction(ctxA, execer, e.InstanceA, action, e.ExecTimeout)
	if err != nil {
		t.Fatalf("Execute: %v", err)
	}
	if resp.GetStatus().GetCode() != 0 {
		t.Fatalf("action status = %v", resp.GetStatus())
	}
	ar := resp.GetResult()
	if ar.GetExitCode() != 0 {
		t.Fatalf("action exit code = %d", ar.GetExitCode())
	}
	if ar.GetExecutionMetadata().GetVirtualExecutionDuration().AsDuration() <= 0 {
		t.Error("ExecutionMetadata.VirtualExecutionDuration was not populated")
	}
	if worker := ar.GetExecutionMetadata().GetWorker(); !strings.HasPrefix(worker, e.WorkerPrefix) {
		t.Errorf("worker = %q, want prefix %q", worker, e.WorkerPrefix)
	}
	if mode := runnerInputMode(ar); e.ExpectInputMode != "" && mode != e.ExpectInputMode {
		t.Errorf("runner input mode = %q, want %q", mode, e.ExpectInputMode)
	}
	if got := mustFetchString(ctxA, t, e.cacheClient, e.InstanceA, ar.GetStdoutDigest()); got != "done\n" {
		t.Errorf("stdout = %q, want %q", got, "done\n")
	}
	if len(ar.GetOutputFiles()) != 1 || ar.GetOutputFiles()[0].GetPath() != "out/upper.txt" {
		t.Fatalf("output files = %v, want out/upper.txt", ar.GetOutputFiles())
	}
	if got := mustFetchString(ctxA, t, e.cacheClient, e.InstanceA, ar.GetOutputFiles()[0].GetDigest()); got != strings.ToUpper(content) {
		t.Errorf("out/upper.txt = %q, want %q", got, strings.ToUpper(content))
	}
	if len(ar.GetOutputDirectories()) != 1 || ar.GetOutputDirectories()[0].GetPath() != "out/tree" {
		t.Fatalf("output directories = %v, want out/tree", ar.GetOutputDirectories())
	}
	outDir := ar.GetOutputDirectories()[0]
	if outDir.GetRootDirectoryDigest() == nil {
		t.Fatal("OutputDirectory.RootDirectoryDigest was not populated")
	}
	treeStream, err := casClient.GetTree(ctxA, &repb.GetTreeRequest{
		InstanceName: e.InstanceA,
		RootDigest:   outDir.GetRootDirectoryDigest(),
	})
	if err != nil {
		t.Fatalf("GetTree: %v", err)
	}
	treeResp, err := treeStream.Recv()
	if err != nil || len(treeResp.GetDirectories()) != 1 {
		t.Fatalf("GetTree recv: resp=%v err=%v", treeResp, err)
	}

	// Operations.GetOperation works for tenant A and is denied for tenant B.
	op, err := ops.GetOperation(ctxA, &longrunning.GetOperationRequest{Name: opName})
	if err != nil || !op.GetDone() {
		t.Fatalf("GetOperation(%s): op=%v err=%v", opName, op, err)
	}
	if _, err := ops.GetOperation(ctxB, &longrunning.GetOperationRequest{Name: opName}); status.Code(err) != codes.PermissionDenied {
		t.Errorf("tenant B GetOperation: got %v, want PermissionDenied", err)
	}

	// Second Execute hits the ActionCache.
	_, again, err := runAction(ctxA, execer, e.InstanceA, action, e.ExecTimeout)
	if err != nil {
		t.Fatalf("re-Execute: %v", err)
	}
	if !again.GetCachedResult() {
		t.Error("second Execute was not a cache hit")
	}

	// Action.timeout kills the process group, preserves partial stdout, and returns DeadlineExceeded.
	timeoutCmd := mustUploadProto(ctxA, t, e.origin, e.InstanceA, &repb.Command{
		Arguments: []string{"sh", "-c", "echo before-timeout; sleep 30"},
	})
	timeoutAction := mustUploadProto(ctxA, t, e.origin, e.InstanceA, &repb.Action{
		CommandDigest:   timeoutCmd,
		InputRootDigest: root,
		Timeout:         durationpb.New(time.Second),
		DoNotCache:      true,
	})
	_, toResp, err := runAction(ctxA, execer, e.InstanceA, timeoutAction, e.ExecTimeout)
	if err != nil {
		t.Fatalf("timeout Execute: %v", err)
	}
	if codes.Code(toResp.GetStatus().GetCode()) != codes.DeadlineExceeded {
		t.Errorf("timeout status = %v, want DeadlineExceeded", toResp.GetStatus())
	}
	if got := mustFetchString(ctxA, t, e.cacheClient, e.InstanceA, toResp.GetResult().GetStdoutDigest()); !strings.Contains(got, "before-timeout") {
		t.Errorf("timeout partial stdout = %q, want before-timeout", got)
	}

	// Operations.CancelOperation cancels an in-flight action.
	slowCmd := mustUploadProto(ctxA, t, e.origin, e.InstanceA, &repb.Command{
		Arguments: []string{"sh", "-c", "sleep 60"},
	})
	slowAction := mustUploadProto(ctxA, t, e.origin, e.InstanceA, &repb.Action{
		CommandDigest:   slowCmd,
		InputRootDigest: root,
		DoNotCache:      true,
	})
	cctx, ccancel := context.WithTimeout(ctxA, e.ExecTimeout)
	defer ccancel()
	cstream, err := execer.Execute(cctx, &repb.ExecuteRequest{InstanceName: e.InstanceA, ActionDigest: slowAction})
	if err != nil {
		t.Fatalf("starting cancellable Execute: %v", err)
	}
	firstOp, err := cstream.Recv()
	if err != nil {
		t.Fatalf("receiving initial operation: %v", err)
	}
	if _, err := ops.CancelOperation(ctxA, &longrunning.CancelOperationRequest{Name: firstOp.GetName()}); err != nil {
		t.Fatalf("CancelOperation: %v", err)
	}
	for {
		cur, rerr := cstream.Recv()
		if rerr != nil {
			t.Fatalf("waiting for cancelled operation: %v", rerr)
		}
		if !cur.GetDone() {
			continue
		}
		cr := &repb.ExecuteResponse{}
		if err := cur.GetResponse().UnmarshalTo(cr); err != nil {
			t.Fatal(err)
		}
		if codes.Code(cr.GetStatus().GetCode()) != codes.Canceled {
			t.Errorf("cancelled status = %v, want Canceled", cr.GetStatus())
		}
		break
	}
}

// TestE2EActorJWTSecurityRejection verifies that cas rejects forged and
// unsigned Actor JWTs on both WorkerService and CAS RPCs.
func TestE2EActorJWTSecurityRejection(t *testing.T) {
	env := dialE2E(t)
	if !env.ActorJWT {
		t.Skip("set CI_SUBSTRATE_E2E_ACTOR_JWT=1 to test Actor JWT rejection")
	}
	worker := workerv1.NewWorkerServiceClient(env.originConn)
	casClient := repb.NewContentAddressableStorageClient(env.originConn)

	// Generate a self-signed ES256 key not in ate-idp-server's JWKS.
	fakeKey, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	now := time.Now()
	claims, _ := json.Marshal(map[string]any{
		"iss": "https://idp.ate-system.svc",
		"sub": "actor/" + env.InstanceA + "/forged-bot",
		"aud": []string{"cas.ci-substrate.svc.cluster.local"},
		"iat": now.Unix(),
		"nbf": now.Add(-time.Minute).Unix(),
		"exp": now.Add(10 * time.Minute).Unix(),
		"actor.ate.dev": map[string]string{
			"atespace":  env.InstanceA,
			"actorName": "forged-bot",
			"actorUID":  uuid.NewString(),
		},
	})
	esHdr, _ := json.Marshal(map[string]string{"typ": "JWT", "alg": "ES256", "kid": "forged-kid"})
	input := base64.RawURLEncoding.EncodeToString(esHdr) + "." + base64.RawURLEncoding.EncodeToString(claims)
	sum := sha256.Sum256([]byte(input))
	r, s, err := ecdsa.Sign(rand.Reader, fakeKey, sum[:])
	if err != nil {
		t.Fatal(err)
	}
	sig := make([]byte, 64)
	r.FillBytes(sig[:32])
	s.FillBytes(sig[32:])
	forgedJWT := input + "." + base64.RawURLEncoding.EncodeToString(sig)

	noneHdr, _ := json.Marshal(map[string]string{"typ": "JWT", "alg": "none"})
	unsignedJWT := base64.RawURLEncoding.EncodeToString(noneHdr) + "." + base64.RawURLEncoding.EncodeToString(claims) + "."

	for name, tok := range map[string]string{
		"forged_es256": forgedJWT,
		"alg_none":     unsignedJWT,
	} {
		t.Run(name, func(t *testing.T) {
			ctx, cancel := context.WithTimeout(tenant.Outgoing(t.Context(), tok), 10*time.Second)
			defer cancel()
			if _, err := worker.Lease(ctx, &workerv1.LeaseRequest{BotId: "forged-bot", InstanceNames: []string{env.InstanceA}}); status.Code(err) != codes.Unauthenticated {
				t.Fatalf("Lease with %s = %v (%v), want Unauthenticated", name, status.Code(err), err)
			}
			if _, err := casClient.FindMissingBlobs(ctx, &repb.FindMissingBlobsRequest{InstanceName: env.InstanceA}); status.Code(err) != codes.Unauthenticated {
				t.Fatalf("FindMissingBlobs with %s = %v (%v), want Unauthenticated", name, status.Code(err), err)
			}
		})
	}
}

// TestE2ESourceTagForkedEnv verifies that an RBE Action carrying
// Platform.Properties{"ci-substrate/env": "<tag>"} is routed to an actor
// forked from that Substrate Tag (copy-on-write snapshot) and sees the
// pre-warmed filesystem state captured in the tag.
func TestE2ESourceTagForkedEnv(t *testing.T) {
	env := dialE2E(t)
	if env.EnvTag == "" {
		t.Skip("set CI_SUBSTRATE_E2E_ENV_TAG to test sourceTag forked environments")
	}
	ctx := env.ctxA(t)
	execer := repb.NewExecutionClient(env.originConn)
	cmdDigest := mustUploadProto(ctx, t, env.origin, env.InstanceA, &repb.Command{
		Arguments: []string{"cat", "/var/tmp/ci-substrate-warm-env"},
	})
	actDigest := mustUploadProto(ctx, t, env.origin, env.InstanceA, &repb.Action{
		CommandDigest: cmdDigest,
		DoNotCache:    true,
		Platform: &repb.Platform{
			Properties: []*repb.Platform_Property{
				{Name: platform.PropEnv, Value: env.EnvTag},
			},
		},
	})
	start := time.Now()
	_, resp, err := runAction(ctx, execer, env.InstanceA, actDigest, env.ExecTimeout)
	if err != nil {
		t.Fatalf("Execute on env=%s: %v", env.EnvTag, err)
	}
	took := time.Since(start)
	if resp.GetResult().GetExitCode() != 0 {
		t.Fatalf("exit code %d, stderr=%q", resp.GetResult().GetExitCode(), mustFetchString(ctx, t, env.origin, env.InstanceA, resp.GetResult().GetStderrDigest()))
	}
	got := strings.TrimSpace(mustFetchString(ctx, t, env.origin, env.InstanceA, resp.GetResult().GetStdoutDigest()))
	if env.EnvMarker != "" && got != env.EnvMarker {
		t.Fatalf("warm-env marker = %q, want %q", got, env.EnvMarker)
	}
	worker := resp.GetResult().GetExecutionMetadata().GetWorker()
	wantPrefix := "ci-runner-env-" + env.EnvTag + "--"
	if !strings.HasPrefix(worker, wantPrefix) {
		t.Fatalf("worker = %q, want prefix %q", worker, wantPrefix)
	}
	t.Logf("BENCH source_tag_fork_execute tag=%s worker=%s duration=%s", env.EnvTag, worker, took.Round(time.Millisecond))
}

// TestE2ECleanRoomIsolation verifies that actions carrying
// Platform.Properties{"ci-substrate/isolation": "clean"} cannot observe
// rootfs/tmp mutations left by earlier actions.
func TestE2ECleanRoomIsolation(t *testing.T) {
	env := dialE2E(t)
	if !env.CleanIsolation {
		t.Skip("set CI_SUBSTRATE_E2E_CLEAN_ISOLATION=1 to test clean-room isolation")
	}
	ctx := env.ctxA(t)
	execer := repb.NewExecutionClient(env.originConn)
	cleanPlat := &repb.Platform{
		Properties: []*repb.Platform_Property{
			{Name: platform.PropIsolation, Value: platform.IsolationClean},
		},
	}

	// Action 1: dirty /var/tmp on the sandbox rootfs.
	cmd1 := mustUploadProto(ctx, t, env.origin, env.InstanceA, &repb.Command{
		Arguments: []string{"sh", "-c", "echo secret-from-action-1 > /var/tmp/dirty-action-1 && echo WROTE"},
	})
	act1 := mustUploadProto(ctx, t, env.origin, env.InstanceA, &repb.Action{
		CommandDigest: cmd1,
		DoNotCache:    true,
		Platform:      cleanPlat,
	})
	t1 := time.Now()
	_, resp1, err := runAction(ctx, execer, env.InstanceA, act1, env.ExecTimeout)
	if err != nil {
		t.Fatalf("clean action 1: %v", err)
	}
	d1 := time.Since(t1)
	if resp1.GetResult().GetExitCode() != 0 {
		t.Fatalf("action 1 exit=%d stderr=%q", resp1.GetResult().GetExitCode(), mustFetchString(ctx, t, env.origin, env.InstanceA, resp1.GetResult().GetStderrDigest()))
	}
	w1 := resp1.GetResult().GetExecutionMetadata().GetWorker()
	if !strings.HasPrefix(w1, "ci-runner-clean--") {
		t.Fatalf("action 1 worker = %q, want prefix ci-runner-clean--", w1)
	}

	// Action 2: verify the dirty marker from Action 1 is completely gone.
	cmd2 := mustUploadProto(ctx, t, env.origin, env.InstanceA, &repb.Command{
		Arguments: []string{"sh", "-c", "if [ -e /var/tmp/dirty-action-1 ]; then echo LEAKED; exit 1; fi; echo CLEAN"},
	})
	act2 := mustUploadProto(ctx, t, env.origin, env.InstanceA, &repb.Action{
		CommandDigest: cmd2,
		DoNotCache:    true,
		Platform:      cleanPlat,
	})
	t2 := time.Now()
	_, resp2, err := runAction(ctx, execer, env.InstanceA, act2, env.ExecTimeout)
	if err != nil {
		t.Fatalf("clean action 2: %v", err)
	}
	d2 := time.Since(t2)
	if resp2.GetResult().GetExitCode() != 0 {
		t.Fatalf("action 2 failed (dirty state leaked!): exit=%d stdout=%q stderr=%q",
			resp2.GetResult().GetExitCode(),
			mustFetchString(ctx, t, env.origin, env.InstanceA, resp2.GetResult().GetStdoutDigest()),
			mustFetchString(ctx, t, env.origin, env.InstanceA, resp2.GetResult().GetStderrDigest()))
	}
	if got := strings.TrimSpace(mustFetchString(ctx, t, env.origin, env.InstanceA, resp2.GetResult().GetStdoutDigest())); got != "CLEAN" {
		t.Fatalf("action 2 stdout = %q, want CLEAN", got)
	}
	w2 := resp2.GetResult().GetExecutionMetadata().GetWorker()
	if !strings.HasPrefix(w2, "ci-runner-clean--") {
		t.Fatalf("action 2 worker = %q, want prefix ci-runner-clean--", w2)
	}
	t.Logf("BENCH clean_isolation action1_worker=%s action1_dur=%s action2_worker=%s action2_dur=%s reused_reverted=%v",
		w1, d1.Round(time.Millisecond), w2, d2.Round(time.Millisecond), w1 == w2)
}

func runAction(ctx context.Context, execer repb.ExecutionClient, instance string, action *repb.Digest, timeout time.Duration) (string, *repb.ExecuteResponse, error) {
	ctx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()
	stream, err := execer.Execute(ctx, &repb.ExecuteRequest{InstanceName: instance, ActionDigest: action})
	if err != nil {
		return "", nil, err
	}
	var opName string
	for {
		op, err := stream.Recv()
		if err != nil {
			return opName, nil, err
		}
		opName = op.GetName()
		if !op.GetDone() {
			continue
		}
		resp := &repb.ExecuteResponse{}
		if err := op.GetResponse().UnmarshalTo(resp); err != nil {
			return opName, nil, err
		}
		return opName, resp, nil
	}
}

func mustUploadProto(ctx context.Context, t *testing.T, c *remote.Client, instance string, m proto.Message) *repb.Digest {
	t.Helper()
	d, err := c.Upload(ctx, instance, tree.Marshal(m))
	if err != nil {
		t.Fatalf("uploading %T: %v", m, err)
	}
	return d
}

func mustFetchString(ctx context.Context, t *testing.T, c *remote.Client, instance string, d *repb.Digest) string {
	t.Helper()
	if d == nil {
		t.Fatal("nil digest")
	}
	b, err := c.Fetch(ctx, instance, d)
	if err != nil {
		t.Fatalf("fetching %s: %v", digest.Key(d), err)
	}
	if err := digest.Verify(d, b); err != nil {
		t.Fatalf("verifying %s: %v", digest.Key(d), err)
	}
	return string(b)
}

func retryCall[T any](fn func() (T, error)) (T, error) {
	var zero T
	var last error
	for range 10 {
		v, err := fn()
		if err == nil {
			return v, nil
		}
		last = err
		if c := status.Code(err); c != codes.Unavailable && c != codes.DeadlineExceeded {
			return zero, err
		}
		time.Sleep(time.Second)
	}
	return zero, last
}

func fetchCacheStats(metricsURL string) (cache.Stats, error) {
	var s cache.Stats
	resp, err := http.Get(metricsURL + "/stats")
	if err != nil {
		return s, err
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		return s, fmt.Errorf("GET %s/stats: %s", metricsURL, resp.Status)
	}
	err = json.NewDecoder(resp.Body).Decode(&s)
	return s, err
}

func runnerInputMode(ar *repb.ActionResult) string {
	for _, a := range ar.GetExecutionMetadata().GetAuxiliaryMetadata() {
		md := &workerv1.RunnerMetadata{}
		if a.MessageIs(md) && a.UnmarshalTo(md) == nil {
			return md.GetInputMode()
		}
	}
	return ""
}

// TestE2EGraphDAGAndFallback exercises cas's /graphs HTTP API against live
// runners in KinD: an Option 1 diamond DAG (FileWrite + Spawn -> Spawn) with
// Merkle output splicing, ActionCache reuse on re-submission, cross-tenant
// isolation, Option 2 FallbackSpec execution, and DELETE /graphs/{id} cancel.
func TestE2EGraphDAGAndFallback(t *testing.T) {
	e := dialE2E(t)
	if e.HTTPURL == "" {
		t.Skip("set CI_SUBSTRATE_E2E_HTTP_URL to test /graphs against a live cluster")
	}
	ctxA := tenant.Outgoing(t.Context(), e.TokenA)
	salt := uuid.NewString()

	// Upload source tree containing src/in.txt.
	srcBytes := []byte("hello-" + salt + "\n")
	srcFileDig, err := e.origin.Upload(ctxA, e.InstanceA, srcBytes)
	if err != nil {
		t.Fatalf("upload src/in.txt: %v", err)
	}
	srcSubDir := mustUploadProto(ctxA, t, e.origin, e.InstanceA, &repb.Directory{
		Files: []*repb.FileNode{{Name: "in.txt", Digest: srcFileDig}},
	})
	srcRoot := mustUploadProto(ctxA, t, e.origin, e.InstanceA, &repb.Directory{
		Directories: []*repb.DirectoryNode{{Name: "src", Digest: srcSubDir}},
	})

	graphID1 := "e2e-dag-" + salt[:8]
	spec := &graph.GraphSpec{
		GraphID:          graphID1,
		Instance:         e.InstanceA,
		SourceRootDigest: &graph.DigestRef{Hash: srcRoot.GetHash(), SizeBytes: srcRoot.GetSizeBytes()},
		BuildMetadata:    map[string]string{"WORKQUEUE_KEY": "e2e/graph/" + salt[:8]},
		Nodes: []graph.NodeSpec{
			{
				ID:          "write-prefix",
				Kind:        graph.NodeKindFileWrite,
				Mnemonic:    "FileWrite",
				OutputPaths: []string{"gen/prefix.txt"},
				FileContent: "PREFIX:",
			},
			{
				ID:          "upper",
				Kind:        graph.NodeKindSpawn,
				Mnemonic:    "Upper",
				Arguments:   []string{"sh", "-c", "mkdir -p out && tr a-z A-Z < src/in.txt > out/upper.txt"},
				Inputs:      []graph.InputRef{{Path: "src/in.txt", FromSource: true}},
				OutputPaths: []string{"out/upper.txt"},
			},
			{
				ID:        "combine",
				Kind:      graph.NodeKindSpawn,
				Mnemonic:  "Combine",
				Arguments: []string{"sh", "-c", "mkdir -p out && cat gen/prefix.txt out/upper.txt > out/final.txt"},
				Inputs: []graph.InputRef{
					{Path: "gen/prefix.txt", FromNode: "write-prefix"},
					{Path: "out/upper.txt", FromNode: "upper"},
				},
				OutputPaths: []string{"out/final.txt"},
			},
		},
	}

	httpClient := &http.Client{Timeout: 30 * time.Second}
	rec := submitGraphE2E(t.Context(), t, httpClient, e.HTTPURL, e.TokenA, spec)
	if rec.GraphID != graphID1 || rec.Mode != graph.ModeDAG {
		t.Fatalf("submit response = (%q, %s), want (%q, dag)", rec.GraphID, rec.Mode, graphID1)
	}
	finalRec := waitGraphE2E(t.Context(), t, httpClient, e.HTTPURL, e.TokenA, e.InstanceA, graphID1, e.ExecTimeout)
	if finalRec.Status != graph.StatusSucceeded || finalRec.Summary.Total != 3 || finalRec.Summary.Succeeded != 3 {
		t.Fatalf("DAG final = (status=%s, summary=%+v, err=%q)", finalRec.Status, finalRec.Summary, finalRec.Error)
	}
	outRef := finalRec.Nodes["combine"].Outputs["out/final.txt"].Digest
	if outRef == nil {
		t.Fatalf("combine missing out/final.txt output: %+v", finalRec.Nodes["combine"])
	}
	gotFinal := mustFetchString(ctxA, t, e.cacheClient, e.InstanceA, &repb.Digest{Hash: outRef.Hash, SizeBytes: outRef.SizeBytes})
	wantFinal := "PREFIX:" + strings.ToUpper("hello-"+salt+"\n")
	if gotFinal != wantFinal {
		t.Errorf("DAG out/final.txt = %q, want %q", gotFinal, wantFinal)
	}

	// Cross-tenant GET /graphs/{id} must return 404.
	reqB, _ := http.NewRequestWithContext(t.Context(), http.MethodGet, e.HTTPURL+"/graphs/"+graphID1, nil)
	reqB.Header.Set(tenant.MetadataKey, e.TokenB)
	respB, err := httpClient.Do(reqB)
	if err != nil {
		t.Fatalf("tenant B GET /graphs: %v", err)
	}
	_ = respB.Body.Close()
	if respB.StatusCode != http.StatusNotFound {
		t.Errorf("tenant B GET /graphs/%s = %d, want 404", graphID1, respB.StatusCode)
	}

	// Second identical DAG must hit ActionCache on both spawn nodes.
	graphID2 := "e2e-dag-cached-" + salt[:8]
	spec.GraphID = graphID2
	_ = submitGraphE2E(t.Context(), t, httpClient, e.HTTPURL, e.TokenA, spec)
	cachedRec := waitGraphE2E(t.Context(), t, httpClient, e.HTTPURL, e.TokenA, e.InstanceA, graphID2, e.ExecTimeout)
	if cachedRec.Status != graph.StatusSucceeded || cachedRec.Summary.Cached != 2 {
		t.Errorf("cached DAG = (status=%s, cached=%d), want (succeeded, 2)", cachedRec.Status, cachedRec.Summary.Cached)
	}

	// Option 2 FallbackSpec executes on a live runner and records mode=fallback.
	fbID := "e2e-fb-" + salt[:8]
	fbSpec := &graph.GraphSpec{
		GraphID:  fbID,
		Instance: e.InstanceA,
		Fallback: &graph.FallbackSpec{
			Reason:    "e2e fallback verification",
			Arguments: []string{"sh", "-c", "echo fallback-ok-" + salt[:8]},
		},
	}
	_ = submitGraphE2E(t.Context(), t, httpClient, e.HTTPURL, e.TokenA, fbSpec)
	fbRec := waitGraphE2E(t.Context(), t, httpClient, e.HTTPURL, e.TokenA, e.InstanceA, fbID, e.ExecTimeout)
	if fbRec.Status != graph.StatusSucceeded || fbRec.Mode != graph.ModeFallback || fbRec.FallbackOperation == "" {
		t.Fatalf("fallback graph = (status=%s, mode=%s, op=%q, err=%q)", fbRec.Status, fbRec.Mode, fbRec.FallbackOperation, fbRec.Error)
	}

	// DELETE /graphs/{id} cancels an in-flight graph.
	cancelID := "e2e-cancel-" + salt[:8]
	cancelSpec := &graph.GraphSpec{
		GraphID:  cancelID,
		Instance: e.InstanceA,
		Nodes: []graph.NodeSpec{{
			ID:          "slow",
			Kind:        graph.NodeKindSpawn,
			Arguments:   []string{"sh", "-c", "sleep 60"},
			DoNotCache:  true,
			OutputPaths: []string{"out.txt"},
		}},
	}
	_ = submitGraphE2E(t.Context(), t, httpClient, e.HTTPURL, e.TokenA, cancelSpec)
	delReq, _ := http.NewRequestWithContext(t.Context(), http.MethodDelete, e.HTTPURL+"/graphs/"+cancelID, nil)
	delReq.Header.Set(tenant.MetadataKey, e.TokenA)
	delResp, err := httpClient.Do(delReq)
	if err != nil {
		t.Fatalf("DELETE /graphs/%s: %v", cancelID, err)
	}
	defer delResp.Body.Close()
	if delResp.StatusCode != http.StatusOK {
		b, _ := io.ReadAll(delResp.Body)
		t.Fatalf("DELETE /graphs/%s = %d: %s", cancelID, delResp.StatusCode, string(b))
	}
	var cancelled graph.GraphRecord
	if err := json.NewDecoder(delResp.Body).Decode(&cancelled); err != nil {
		t.Fatalf("decode DELETE response: %v", err)
	}
	if cancelled.Status != graph.StatusCancelled {
		t.Errorf("cancelled graph status = %q, want cancelled", cancelled.Status)
	}
}

func submitGraphE2E(ctx context.Context, t *testing.T, client *http.Client, baseURL, tok string, spec *graph.GraphSpec) *graph.GraphRecord {
	t.Helper()
	b, err := json.Marshal(spec)
	if err != nil {
		t.Fatal(err)
	}
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, baseURL+"/graphs", bytes.NewReader(b))
	if err != nil {
		t.Fatal(err)
	}
	req.Header.Set("Content-Type", "application/json")
	req.Header.Set(tenant.MetadataKey, tok)
	resp, err := client.Do(req)
	if err != nil {
		t.Fatalf("POST /graphs: %v", err)
	}
	defer resp.Body.Close()
	body, _ := io.ReadAll(resp.Body)
	if resp.StatusCode != http.StatusAccepted {
		t.Fatalf("POST /graphs = %d: %s", resp.StatusCode, string(body))
	}
	var rec graph.GraphRecord
	if err := json.Unmarshal(body, &rec); err != nil {
		t.Fatalf("decode POST /graphs: %v", err)
	}
	return &rec
}

func waitGraphE2E(ctx context.Context, t *testing.T, client *http.Client, baseURL, tok, inst, graphID string, timeout time.Duration) *graph.GraphRecord {
	t.Helper()
	wctx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()
	tick := time.NewTicker(200 * time.Millisecond)
	defer tick.Stop()
	url := fmt.Sprintf("%s/graphs/%s?instance=%s", baseURL, graphID, inst)
	for {
		req, err := http.NewRequestWithContext(wctx, http.MethodGet, url, nil)
		if err != nil {
			t.Fatal(err)
		}
		req.Header.Set(tenant.MetadataKey, tok)
		resp, err := client.Do(req)
		if err != nil {
			t.Fatalf("GET %s: %v", url, err)
		}
		body, _ := io.ReadAll(resp.Body)
		_ = resp.Body.Close()
		if resp.StatusCode != http.StatusOK {
			t.Fatalf("GET %s = %d: %s", url, resp.StatusCode, string(body))
		}
		var rec graph.GraphRecord
		if err := json.Unmarshal(body, &rec); err != nil {
			t.Fatalf("decode GET %s: %v", url, err)
		}
		if rec.Status != graph.StatusRunning {
			return &rec
		}
		select {
		case <-wctx.Done():
			t.Fatalf("timed out waiting for graph %s", graphID)
		case <-tick.C:
		}
	}
}

type e2eFakeGitHub struct {
	mu     sync.Mutex
	trees  map[string][]graph.TreeEntry
	runs   map[string][]reconciler.CheckRun
	nextID int64
}

func (f *e2eFakeGitHub) GetTree(_ context.Context, owner, repo, sha string) ([]graph.TreeEntry, error) {
	f.mu.Lock()
	defer f.mu.Unlock()
	entries, ok := f.trees[owner+"/"+repo+"@"+sha]
	if !ok {
		return nil, fmt.Errorf("missing tree %s/%s@%s", owner, repo, sha)
	}
	return entries, nil
}

func (f *e2eFakeGitHub) ListCheckRuns(_ context.Context, owner, repo, sha, name string) ([]reconciler.CheckRun, error) {
	f.mu.Lock()
	defer f.mu.Unlock()
	var out []reconciler.CheckRun
	for _, cr := range f.runs[owner+"/"+repo+"@"+sha] {
		if name == "" || cr.Name == name {
			out = append(out, cr)
		}
	}
	return out, nil
}

func (f *e2eFakeGitHub) CreateCheckRun(_ context.Context, owner, repo string, cr reconciler.CheckRun) (reconciler.CheckRun, error) {
	f.mu.Lock()
	defer f.mu.Unlock()
	f.nextID++
	cr.ID = f.nextID
	key := owner + "/" + repo + "@" + cr.HeadSHA
	f.runs[key] = append(f.runs[key], cr)
	return cr, nil
}

func (f *e2eFakeGitHub) UpdateCheckRun(_ context.Context, owner, repo string, id int64, cr reconciler.CheckRun) (reconciler.CheckRun, error) {
	f.mu.Lock()
	defer f.mu.Unlock()
	key := owner + "/" + repo + "@" + cr.HeadSHA
	cr.ID = id
	list := f.runs[key]
	for i := range list {
		if list[i].ID == id {
			list[i] = cr
			break
		}
	}
	f.runs[key] = list
	return cr, nil
}

// TestE2EReconcilerCrossCommitAndForcePush runs reconciler.Reconciler against
// the live KinD cas HTTP API, verifying cross-commit structure_key analysis
// cache hits executing Option 1 DAGs on live runners and force-push
// cancellation via DELETE /graphs/{old}.
func TestE2EReconcilerCrossCommitAndForcePush(t *testing.T) {
	e := dialE2E(t)
	if e.HTTPURL == "" {
		t.Skip("set CI_SUBSTRATE_E2E_HTTP_URL to test reconciler against a live cluster")
	}
	salt := uuid.NewString()[:8]
	httpClient := &http.Client{Timeout: 30 * time.Second}
	casClient := &reconciler.CASClient{BaseURL: e.HTTPURL, Token: e.TokenA, HTTPClient: httpClient}

	gh := &e2eFakeGitHub{
		trees: map[string][]graph.TreeEntry{
			"octo/e2e@rev1-" + salt: {
				{Path: "MODULE.bazel", BlobOID: "mod-" + salt},
				{Path: "foo/BUILD.bazel", BlobOID: "bld-" + salt},
				{Path: "foo/app.js", BlobOID: "app-v1"},
			},
			"octo/e2e@rev2-" + salt: {
				{Path: "MODULE.bazel", BlobOID: "mod-" + salt},
				{Path: "foo/BUILD.bazel", BlobOID: "bld-" + salt},
				{Path: "foo/app.js", BlobOID: "app-v2-edited"},
			},
			"octo/e2e@revslow-" + salt: {
				{Path: "MODULE.bazel", BlobOID: "mod-" + salt},
				{Path: "foo/BUILD.bazel", BlobOID: "bld-slow-" + salt},
				{Path: "foo/app.js", BlobOID: "app-v2-edited"},
			},
		},
		runs: map[string][]reconciler.CheckRun{},
	}

	putCache := func(sha string, nodes []graph.NodeSpec) {
		t.Helper()
		sk, err := graph.StructureKeyFromTree(gh.trees["octo/e2e@"+sha], graph.StructureKeyOptions{})
		if err != nil {
			t.Fatal(err)
		}
		ck, err := graph.AnalysisCacheKey(graph.AnalysisKeyInput{
			SourceKey: sk,
			Targets:   []string{"//..."},
			Flags:     []string{"--config=e2e"},
		})
		if err != nil {
			t.Fatal(err)
		}
		b, _ := json.Marshal(&graph.CachedAnalysis{Supported: true, Nodes: nodes})
		req, _ := http.NewRequestWithContext(t.Context(), http.MethodPut, e.HTTPURL+"/graphs/cache/"+ck+"?instance="+e.InstanceA, bytes.NewReader(b))
		req.Header.Set("Content-Type", "application/json")
		req.Header.Set(tenant.MetadataKey, e.TokenA)
		resp, err := httpClient.Do(req)
		if err != nil {
			t.Fatalf("PUT /graphs/cache/%s: %v", ck, err)
		}
		body, _ := io.ReadAll(resp.Body)
		_ = resp.Body.Close()
		if resp.StatusCode != http.StatusOK {
			t.Fatalf("PUT /graphs/cache/%s = %d: %s", ck, resp.StatusCode, string(body))
		}
	}

	putCache("rev1-"+salt, []graph.NodeSpec{
		{ID: "write", Kind: graph.NodeKindFileWrite, OutputPaths: []string{"msg.txt"}, FileContent: "reconciler-" + salt},
		{
			ID:          "run",
			Kind:        graph.NodeKindSpawn,
			DependsOn:   []string{"write"},
			Arguments:   []string{"sh", "-c", "cat msg.txt > out.txt"},
			Inputs:      []graph.InputRef{{Path: "msg.txt", FromNode: "write"}},
			OutputPaths: []string{"out.txt"},
		},
	})
	putCache("revslow-"+salt, []graph.NodeSpec{
		{ID: "sleep", Kind: graph.NodeKindSpawn, Arguments: []string{"sh", "-c", "sleep 60"}, DoNotCache: true, OutputPaths: []string{"out.txt"}},
	})

	rec := reconciler.New(reconciler.Config{
		Instance:  e.InstanceA,
		CheckName: "ci-substrate-e2e",
		Targets:   []string{"//..."},
		Flags:     []string{"--config=e2e"},
	}, casClient, gh)

	reconcileUntilDone := func(item reconciler.WorkItem) reconciler.CheckRun {
		t.Helper()
		wctx, cancel := context.WithTimeout(t.Context(), e.ExecTimeout)
		defer cancel()
		tick := time.NewTicker(250 * time.Millisecond)
		defer tick.Stop()
		for {
			requeue, err := rec.Reconcile(wctx, item)
			if err != nil {
				t.Fatalf("Reconcile(%s): %v", item.SHA, err)
			}
			if requeue == 0 {
				runs, _ := gh.ListCheckRuns(wctx, item.Owner, item.Repo, item.SHA, "ci-substrate-e2e")
				if len(runs) == 0 {
					t.Fatalf("no check runs for %s", item.SHA)
				}
				return runs[len(runs)-1]
			}
			select {
			case <-wctx.Done():
				t.Fatalf("timed out reconciling %s", item.SHA)
			case <-tick.C:
			}
		}
	}

	// 1. Reconcile rev2 (source-only edit vs rev1) -> hits rev1's cross-commit cache & succeeds on live KinD runners!
	cr2 := reconcileUntilDone(reconciler.WorkItem{Owner: "octo", Repo: "e2e", PRNumber: 99, SHA: "rev2-" + salt})
	if cr2.Status != "completed" || cr2.Conclusion != "success" {
		t.Fatalf("rev2 check run = (%s, %s), want (completed, success); output=%+v", cr2.Status, cr2.Conclusion, cr2.Output)
	}
	if cr2.Output == nil || !strings.Contains(cr2.Output.Summary, "analysis cache hit: `true`") {
		t.Fatalf("expected rev2 analysis cache hit in CheckRun summary, got %+v", cr2.Output)
	}

	// 2. Start slow build on PR #99, then force-push rev1 -> must cancel revslow's graph on cas.
	if _, err := rec.Reconcile(t.Context(), reconciler.WorkItem{Owner: "octo", Repo: "e2e", PRNumber: 99, SHA: "revslow-" + salt}); err != nil {
		t.Fatalf("start revslow: %v", err)
	}
	cr1 := reconcileUntilDone(reconciler.WorkItem{Owner: "octo", Repo: "e2e", PRNumber: 99, SHA: "rev1-" + salt, PriorSHA: "revslow-" + salt})
	if cr1.Status != "completed" || cr1.Conclusion != "success" {
		t.Fatalf("rev1 after force-push = (%s, %s), want (completed, success)", cr1.Status, cr1.Conclusion)
	}
	crSlow := reconcileUntilDone(reconciler.WorkItem{Owner: "octo", Repo: "e2e", PRNumber: 99, SHA: "revslow-" + salt})
	if crSlow.Status != "completed" || crSlow.Conclusion != "cancelled" {
		t.Fatalf("revslow after force-push = (%s, %s), want (completed, cancelled)", crSlow.Status, crSlow.Conclusion)
	}
}

// TestE2ECasfsControllerEnforcesMTLS dials the live casfs-csi TCP Controller
// Service and verifies that:
//  1. Plaintext gRPC calls (GetPluginInfo and NodePublishVolume) are rejected.
//  2. The server presents a TLS 1.3 serving certificate with DNS SAN
//     casfs-csi.ci-substrate.svc (from servicedns.podcert.ate.dev/identity).
//  3. TLS clients without an authorized ate-api-server mTLS client certificate
//     are rejected.
func TestE2ECasfsControllerEnforcesMTLS(t *testing.T) {
	addr := os.Getenv("CI_SUBSTRATE_E2E_CASFS_CTRL_ADDR")
	if addr == "" {
		t.Skip("set CI_SUBSTRATE_E2E_CASFS_CTRL_ADDR to run against a live casfs-csi Service")
	}

	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()

	// 1. Plaintext gRPC must be rejected.
	plainConn, err := grpc.NewClient(addr, grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatalf("dial plaintext %s: %v", addr, err)
	}
	defer plainConn.Close()
	if _, err := csi.NewIdentityClient(plainConn).GetPluginInfo(ctx, &csi.GetPluginInfoRequest{}); err == nil {
		t.Fatalf("plaintext GetPluginInfo on %s succeeded, want mTLS rejection", addr)
	}
	if _, err := csi.NewNodeClient(plainConn).NodePublishVolume(ctx, &csi.NodePublishVolumeRequest{
		VolumeId:   "e2e-probe",
		TargetPath: "/var/lib/ate/e2e-probe",
	}); err == nil {
		t.Fatalf("plaintext NodePublishVolume on %s succeeded, want mTLS rejection", addr)
	}

	// 2. TLS without a client cert must present casfs-csi.ci-substrate.svc
	// and reject the unauthenticated client when it attempts an RPC/write.
	var sawSAN bool
	var gotSANs []string
	tlsConn, err := tls.Dial("tcp", addr, &tls.Config{
		MinVersion:         tls.VersionTLS13,
		NextProtos:         []string{"h2"},
		InsecureSkipVerify: true, //nolint:gosec // probing server cert SANs from outside cluster
		VerifyPeerCertificate: func(rawCerts [][]byte, _ [][]*x509.Certificate) error {
			if len(rawCerts) == 0 {
				return fmt.Errorf("no server certificate presented")
			}
			leaf, err := x509.ParseCertificate(rawCerts[0])
			if err != nil {
				return err
			}
			gotSANs = leaf.DNSNames
			for _, name := range leaf.DNSNames {
				if name == "casfs-csi.ci-substrate.svc" {
					sawSAN = true
				}
			}
			return nil
		},
	})
	if err == nil {
		// In TLS 1.3 the client's Dial can return before reading the server's
		// post-handshake certificate_required alert; reading must fail.
		_ = tlsConn.SetReadDeadline(time.Now().Add(5 * time.Second))
		buf := make([]byte, 1)
		_, rerr := tlsConn.Read(buf)
		_ = tlsConn.Close()
		if rerr == nil {
			t.Fatalf("unauthenticated TLS connection to %s was not rejected", addr)
		}
	}
	if !sawSAN {
		t.Fatalf("casfs-csi serving cert DNS SANs = %v, want casfs-csi.ci-substrate.svc (dial err=%v)", gotSANs, err)
	}
}

// TestE2EEgressTLSAndTokenExchange executes a tiny static Go HTTPS client
// inside a live Substrate actor and verifies end-to-end:
//  1. The actor's mounted egress-mitm.ate.dev trust bundle validates the
//     egress gateway's MITM certificate (strict TLS, no InsecureSkipVerify).
//  2. atenet-egress trusts the in-cluster servicedns CA for both the upstream
//     HTTPS origin and the RFC 8693 tokenExchange STS endpoint.
//  3. tokenExchange swaps the actor's JWT at /sts/exchange and injects the
//     exchanged Bearer token into the outbound Authorization header.
//  4. tlsEffects.clientCertificate.actorCertificate (EgressClientCertificates
//     preview gate) presents an ECDSA P-384 SPIFFE client certificate for the
//     actor to the upstream HTTPS server.
func TestE2EEgressTLSAndTokenExchange(t *testing.T) {
	probeURL := os.Getenv("CI_SUBSTRATE_E2E_EGRESS_PROBE_URL")
	if probeURL == "" {
		t.Skip("set CI_SUBSTRATE_E2E_EGRESS_PROBE_URL to run against a live egress-probe Service")
	}
	wantSPIFFE := os.Getenv("CI_SUBSTRATE_E2E_EGRESS_EXPECT_SPIFFE")
	if wantSPIFFE == "" {
		wantSPIFFE = "spiffe://substrate-actor.local/actor/tenant-a/bazel-driver-e2e"
	}

	e := dialE2E(t)
	ctxA := e.ctxA(t)

	// Compile a tiny static HTTPS client so the action needs no curl/openssl in
	// the minimal bash runner image.
	dir := t.TempDir()
	src := `package main

import (
	"crypto/tls"
	"crypto/x509"
	"fmt"
	"io"
	"net/http"
	"os"
	"time"
)

func main() {
	if len(os.Args) != 3 {
		fmt.Fprintln(os.Stderr, "usage: https-probe <url> <ca-file>")
		os.Exit(2)
	}
	pem, err := os.ReadFile(os.Args[2])
	if err != nil {
		fmt.Fprintf(os.Stderr, "read CA %s: %v\n", os.Args[2], err)
		os.Exit(1)
	}
	pool := x509.NewCertPool()
	if !pool.AppendCertsFromPEM(pem) {
		fmt.Fprintf(os.Stderr, "parse CA %s failed\n", os.Args[2])
		os.Exit(1)
	}
	cli := &http.Client{
		Timeout: 20 * time.Second,
		Transport: &http.Transport{
			TLSClientConfig: &tls.Config{
				MinVersion: tls.VersionTLS12,
				RootCAs:    pool,
			},
		},
	}
	req, err := http.NewRequest(http.MethodGet, os.Args[1], nil)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	req.Header.Set("Authorization", "Bearer placeholder")
	resp, err := cli.Do(req)
	if err != nil {
		fmt.Fprintf(os.Stderr, "GET %s: %v\n", os.Args[1], err)
		os.Exit(1)
	}
	defer resp.Body.Close()
	body, _ := io.ReadAll(resp.Body)
	if resp.StatusCode != http.StatusOK {
		fmt.Fprintf(os.Stderr, "status %d: %s\n", resp.StatusCode, body)
		os.Exit(1)
	}
	_, _ = os.Stdout.Write(body)
}
`
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module probe\n\ngo 1.24\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	binPath := filepath.Join(dir, "https-probe")
	build := exec.Command("go", "build", "-o", binPath, ".")
	build.Dir = dir
	build.Env = append(os.Environ(), "CGO_ENABLED=0", "GOOS=linux", "GOARCH="+runtime.GOARCH)
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("building https-probe: %v\n%s", err, out)
	}
	binBytes, err := os.ReadFile(binPath)
	if err != nil {
		t.Fatal(err)
	}
	binDigest, err := e.origin.Upload(ctxA, e.InstanceA, binBytes)
	if err != nil {
		t.Fatalf("uploading https-probe: %v", err)
	}
	root := mustUploadProto(ctxA, t, e.origin, e.InstanceA, &repb.Directory{
		Files: []*repb.FileNode{{Name: "https-probe", Digest: binDigest, IsExecutable: true}},
	})
	cmd := mustUploadProto(ctxA, t, e.origin, e.InstanceA, &repb.Command{
		Arguments: []string{"./https-probe", probeURL, "/system/trust-bundle.pem"},
	})
	action := mustUploadProto(ctxA, t, e.origin, e.InstanceA, &repb.Action{
		CommandDigest:   cmd,
		InputRootDigest: root,
		DoNotCache:      true,
	})

	execer := repb.NewExecutionClient(e.originConn)
	_, resp, err := runAction(ctxA, execer, e.InstanceA, action, e.ExecTimeout)
	if err != nil {
		t.Fatalf("Execute https-probe: %v", err)
	}
	ar := resp.GetResult()
	if ar.GetExitCode() != 0 {
		var stderr string
		if ar.GetStderrDigest() != nil {
			stderr = mustFetchString(ctxA, t, e.origin, e.InstanceA, ar.GetStderrDigest())
		}
		t.Fatalf("https-probe exited %d, stderr=%q", ar.GetExitCode(), stderr)
	}
	raw := mustFetchString(ctxA, t, e.origin, e.InstanceA, ar.GetStdoutDigest())
	var echo struct {
		Authorization string   `json:"authorization"`
		PeerURIs      []string `json:"peer_uris"`
		PeerCurve     string   `json:"peer_curve"`
	}
	if err := json.Unmarshal([]byte(raw), &echo); err != nil {
		t.Fatalf("unmarshaling echo %q: %v", raw, err)
	}
	if echo.Authorization != "Bearer e2e-exchanged-token" {
		t.Errorf("Authorization = %q, want %q", echo.Authorization, "Bearer e2e-exchanged-token")
	}
	if !slices.Contains(echo.PeerURIs, wantSPIFFE) {
		t.Errorf("PeerURIs = %v, want %q", echo.PeerURIs, wantSPIFFE)
	}
	if echo.PeerCurve != "P-384" {
		t.Errorf("PeerCurve = %q, want P-384", echo.PeerCurve)
	}
}
