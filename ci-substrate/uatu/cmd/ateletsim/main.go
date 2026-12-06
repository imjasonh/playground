// Command ateletsim is a lightweight, deterministic mTLS Atelet + WorkerService
// relay simulator for running unmodified go.ate.dev/substrate/cmd/ateapi inside
// uatu::cluster::Cluster without Linux-only sparse-file or cloud SDK dependencies.
package main

import (
	"context"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/asn1"
	"encoding/json"
	"encoding/pem"
	"flag"
	"fmt"
	"io"
	"math/big"
	mathrand "math/rand"
	"net"
	"net/http"
	"net/url"
	"os"
	"strings"
	"sync"
	"time"

	ateapi "go.ate.dev/substrate/api/ateapi/v1"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/encoding/protowire"
)

// rawBytes wraps raw protobuf wire bytes for UnknownServiceHandler.
type rawBytes struct {
	data []byte
}

type rawCodec struct{}

func (rawCodec) Marshal(v any) ([]byte, error) {
	if rb, ok := v.(*rawBytes); ok {
		return rb.data, nil
	}
	return nil, fmt.Errorf("rawCodec: unexpected marshal type %T", v)
}

func (rawCodec) Unmarshal(data []byte, v any) error {
	if rb, ok := v.(*rawBytes); ok {
		rb.data = append(rb.data[:0], data...)
		return nil
	}
	return fmt.Errorf("rawCodec: unexpected unmarshal type %T", v)
}

func (rawCodec) Name() string { return "proto" }

type epochStore struct {
	mu     sync.RWMutex
	epochs map[string]int64
}

func (e *epochStore) set(worker string, epoch int64) {
	e.mu.Lock()
	defer e.mu.Unlock()
	e.epochs[worker] = epoch
}

func (e *epochStore) get(worker string) int64 {
	e.mu.RLock()
	defer e.mu.RUnlock()
	return e.epochs[worker]
}

type workerRelay struct {
	ateapi.UnimplementedWorkerServiceServer
	client ateapi.WorkerServiceClient
	epochs *epochStore
}

func (r *workerRelay) AcquireWorkerEpoch(ctx context.Context, req *ateapi.AcquireWorkerEpochRequest) (*ateapi.AcquireWorkerEpochResponse, error) {
	return r.client.AcquireWorkerEpoch(ctx, req)
}

func (r *workerRelay) RegisterWorker(ctx context.Context, req *ateapi.RegisterWorkerRequest) (*ateapi.RegisterWorkerResponse, error) {
	resp, err := r.client.RegisterWorker(ctx, req)
	if err == nil {
		r.epochs.set(req.GetWorker().GetName(), req.GetEpoch())
	}
	return resp, err
}

func (r *workerRelay) SetWorkerSandboxRuntimes(ctx context.Context, req *ateapi.SetWorkerSandboxRuntimesRequest) (*ateapi.SetWorkerSandboxRuntimesResponse, error) {
	return r.client.SetWorkerSandboxRuntimes(ctx, req)
}

// extractField1String reads protobuf field 1 (wire type Bytes) as a string.
func extractField1String(b []byte) string {
	for len(b) > 0 {
		num, typ, n := protowire.ConsumeTag(b)
		if n < 0 {
			return ""
		}
		b = b[n:]
		if num == 1 && typ == protowire.BytesType {
			v, m := protowire.ConsumeString(b)
			if m < 0 {
				return ""
			}
			return v
		}
		m := protowire.ConsumeFieldValue(num, typ, b)
		if m < 0 {
			return ""
		}
		b = b[m:]
	}
	return ""
}

// encodeWorkerEpoch encodes `int64 worker_epoch = 1;` in protobuf wire format.
func encodeWorkerEpoch(epoch int64) []byte {
	if epoch == 0 {
		return nil
	}
	var out []byte
	out = protowire.AppendTag(out, 1, protowire.VarintType)
	out = protowire.AppendVarint(out, uint64(epoch))
	return out
}

// registerInK8s creates the simulated Node and atelet Pod in k8ssim and
// returns the k8ssim-assigned (nodeUID, podUID) so our leaf certificate's
// substratex509 PodIdentity extension matches what ateapi's AteletInformer sees.
func registerInK8s(k8sAddr, podIP string, caPool *x509.CertPool) (string, string) {
	httpCli := &http.Client{
		Transport: &http.Transport{
			TLSClientConfig: &tls.Config{
				MinVersion: tls.VersionTLS13,
				RootCAs:    caPool,
				ServerName: "api.ate-system.svc",
			},
		},
		Timeout: 5 * time.Second,
	}
	doJSON := func(method, path, body string) []byte {
		for attempt := 0; attempt < 30; attempt++ {
			req, err := http.NewRequest(method, "https://"+k8sAddr+path, strings.NewReader(body))
			if err != nil {
				fatalf("new k8s req %s: %v", path, err)
			}
			req.Header.Set("Content-Type", "application/json")
			resp, err := httpCli.Do(req)
			if err != nil {
				time.Sleep(50 * time.Millisecond)
				continue
			}
			data, _ := io.ReadAll(resp.Body)
			_ = resp.Body.Close()
			if resp.StatusCode < 300 || resp.StatusCode == 409 {
				return data
			}
			fatalf("k8s %s %s: status=%d body=%s", method, path, resp.StatusCode, string(data))
		}
		fatalf("k8s %s %s timed out", method, path)
		return nil
	}
	type metaResp struct {
		Metadata struct {
			UID string `json:"uid"`
		} `json:"metadata"`
	}
	nodeBody := doJSON(http.MethodPost, "/api/v1/nodes",
		`{"apiVersion":"v1","kind":"Node","metadata":{"name":"sim-node-1"}}`)
	var nm metaResp
	_ = json.Unmarshal(nodeBody, &nm)
	if nm.Metadata.UID == "" {
		nm.Metadata.UID = "00000000-0000-4000-8000-000000000001"
	}

	podBody := doJSON(http.MethodPost, "/api/v1/namespaces/ate-system/pods",
		`{"apiVersion":"v1","kind":"Pod","metadata":{"name":"atelet-1","namespace":"ate-system","labels":{"app":"atelet"}},"spec":{"nodeName":"sim-node-1","containers":[{"name":"atelet","image":"ateletsim"}]}}`)
	var pm metaResp
	_ = json.Unmarshal(podBody, &pm)
	if pm.Metadata.UID == "" {
		fatalf("k8ssim returned empty pod UID: %s", string(podBody))
	}
	doJSON(http.MethodPut, "/api/v1/namespaces/ate-system/pods/atelet-1/status",
		fmt.Sprintf(`{"apiVersion":"v1","kind":"Pod","metadata":{"name":"atelet-1","namespace":"ate-system","uid":%q,"labels":{"app":"atelet"}},"spec":{"nodeName":"sim-node-1","containers":[{"name":"atelet","image":"ateletsim"}]},"status":{"phase":"Running","podIP":%q,"podIPs":[{"ip":%q}]}}`,
			pm.Metadata.UID, podIP, podIP))
	return nm.Metadata.UID, pm.Metadata.UID
}

func mintAteletCert(caCertPEM, caKeyPEM []byte, podIP, nodeUID, podUID string) tls.Certificate {
	caBlock, _ := pem.Decode(caCertPEM)
	if caBlock == nil {
		fatalf("decode ca cert pem")
	}
	caCert, err := x509.ParseCertificate(caBlock.Bytes)
	if err != nil {
		fatalf("parse ca cert: %v", err)
	}
	keyBlock, _ := pem.Decode(caKeyPEM)
	if keyBlock == nil {
		fatalf("decode ca key pem")
	}
	var caKey any
	if k, err := x509.ParseECPrivateKey(keyBlock.Bytes); err == nil {
		caKey = k
	} else if k, err := x509.ParsePKCS8PrivateKey(keyBlock.Bytes); err == nil {
		caKey = k
	} else {
		fatalf("parse ca key: %v", err)
	}

	leafKey, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		fatalf("gen leaf key: %v", err)
	}
	spiffeURI, _ := url.Parse("spiffe://cluster.local/ns/ate-system/sa/atelet")
	podIDJSON, err := json.Marshal(struct {
		Namespace          string
		ServiceAccountName string
		ServiceAccountUID  string
		PodName            string
		PodUID             string
		NodeName           string
		NodeUID            string
	}{
		Namespace:          "ate-system",
		ServiceAccountName: "atelet",
		ServiceAccountUID:  "00000000-0000-4000-8000-000000005a01",
		PodName:            "atelet-1",
		PodUID:             podUID,
		NodeName:           "sim-node-1",
		NodeUID:            nodeUID,
	})
	if err != nil {
		fatalf("marshal pod identity: %v", err)
	}
	tmpl := &x509.Certificate{
		SerialNumber: big.NewInt(42),
		Subject:      pkix.Name{CommonName: "atelet-1"},
		NotBefore:    time.Now().Add(-time.Hour),
		NotAfter:     time.Now().Add(365 * 24 * time.Hour),
		KeyUsage:     x509.KeyUsageDigitalSignature | x509.KeyUsageKeyEncipherment,
		ExtKeyUsage:  []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth, x509.ExtKeyUsageClientAuth},
		URIs:         []*url.URL{spiffeURI},
		IPAddresses:  []net.IP{net.ParseIP(podIP)},
		ExtraExtensions: []pkix.Extension{{
			Id:    asn1.ObjectIdentifier{1, 3, 6, 1, 4, 1, 11129, 2, 12, 1},
			Value: podIDJSON,
		}},
	}
	der, err := x509.CreateCertificate(rand.Reader, tmpl, caCert, &leafKey.PublicKey, caKey)
	if err != nil {
		fatalf("create atelet cert: %v", err)
	}
	return tls.Certificate{
		Certificate: [][]byte{der},
		PrivateKey:  leafKey,
	}
}

func main() {
	port := flag.Int("port", 21998, "Atelet gRPC listen port")
	relayPort := flag.Int("relay-port", 8086, "WorkerService relay listen port")
	caPath := flag.String("ca", "/certs/ca.crt", "CA cert PEM")
	caKeyPath := flag.String("ca-key", "/certs/ca.key", "CA key PEM for minting pod-UID-matched cert")
	k8sAddr := flag.String("k8s-addr", "10.96.0.1:443", "k8ssim HTTPS address")
	podIP := flag.String("pod-ip", "10.96.0.5", "atelet pod IP advertised in k8ssim")
	ateapiAddr := flag.String("ateapi-addr", "10.96.0.2:443", "ateapi gRPC address")
	delay := flag.Duration("delay", 15*time.Millisecond, "simulated per-RPC latency")
	faultPct := flag.Int("fault-pct", 0, "percentage of Atelet RPCs returning Unavailable")
	slowPct := flag.Int("slow-pct", 0, "percentage of Atelet RPCs with extra 100..500ms delay")
	stallPct := flag.Int("stall-pct", 0, "percentage of Atelet RPCs stalling for 32s (past 30s lease TTL)")
	seed := flag.Int64("seed", 1, "PRNG seed for fault/delay injection")
	flag.Parse()

	var rngMu sync.Mutex
	rng := mathrand.New(mathrand.NewSource(*seed))

	caPEM, err := os.ReadFile(*caPath)
	if err != nil {
		fatalf("read ca: %v", err)
	}
	caKeyPEM, err := os.ReadFile(*caKeyPath)
	if err != nil {
		fatalf("read ca key: %v", err)
	}
	pool := x509.NewCertPool()
	if !pool.AppendCertsFromPEM(caPEM) {
		fatalf("invalid ca pem")
	}

	nodeUID, podUID := registerInK8s(*k8sAddr, *podIP, pool)
	cert := mintAteletCert(caPEM, caKeyPEM, *podIP, nodeUID, podUID)

	serverTLS := &tls.Config{
		MinVersion:   tls.VersionTLS13,
		Certificates: []tls.Certificate{cert},
		ClientCAs:    pool,
		ClientAuth:   tls.RequireAndVerifyClientCert,
	}
	clientTLS := &tls.Config{
		MinVersion:   tls.VersionTLS13,
		Certificates: []tls.Certificate{cert},
		RootCAs:      pool,
		ServerName:   "api.ate-system.svc",
	}

	ateapiConn, err := grpc.NewClient(*ateapiAddr, grpc.WithTransportCredentials(credentials.NewTLS(clientTLS)))
	if err != nil {
		fatalf("dial ateapi %s: %v", *ateapiAddr, err)
	}
	defer ateapiConn.Close()

	epochs := &epochStore{epochs: make(map[string]int64)}

	// 1. Atelet gRPC server (Run, Restore, Checkpoint, Terminate, PromoteSnapshot).
	ateletLis, err := net.Listen("tcp", fmt.Sprintf(":%d", *port))
	if err != nil {
		fatalf("listen atelet :%d: %v", *port, err)
	}
	ateletSrv := grpc.NewServer(
		grpc.Creds(credentials.NewTLS(serverTLS)),
		grpc.ForceServerCodec(rawCodec{}),
		grpc.UnknownServiceHandler(func(_ any, stream grpc.ServerStream) error {
			method, _ := grpc.MethodFromServerStream(stream)
			var req rawBytes
			if err := stream.RecvMsg(&req); err != nil {
				return err
			}
			rpcDelay := *delay
			var fail bool
			if *faultPct > 0 || *slowPct > 0 || *stallPct > 0 {
				rngMu.Lock()
				if *faultPct > 0 && rng.Intn(100) < *faultPct {
					fail = true
				}
				if *stallPct > 0 && rng.Intn(100) < *stallPct {
					rpcDelay = 32 * time.Second
				} else if *slowPct > 0 && rng.Intn(100) < *slowPct {
					rpcDelay += time.Duration(100+rng.Intn(400)) * time.Millisecond
				}
				rngMu.Unlock()
			}
			if rpcDelay > 0 {
				t := time.NewTimer(rpcDelay)
				select {
				case <-stream.Context().Done():
					t.Stop()
					return status.FromContextError(stream.Context().Err()).Err()
				case <-t.C:
				}
			}
			if fail {
				return status.Errorf(codes.Unavailable, "ateletsim injected transient error on %s", method)
			}
			var resp rawBytes
			switch {
			case strings.HasSuffix(method, "/Run"), strings.HasSuffix(method, "/Restore"):
				podUID := extractField1String(req.data)
				resp.data = encodeWorkerEpoch(epochs.get(podUID))
			case strings.HasSuffix(method, "/Checkpoint"),
				strings.HasSuffix(method, "/Terminate"),
				strings.HasSuffix(method, "/PromoteSnapshot"):
				// Empty response protobuf.
			default:
				return status.Errorf(codes.Unimplemented, "ateletsim: unknown method %s", method)
			}
			return stream.SendMsg(&resp)
		}),
	)

	// 2. WorkerService relay server for registering worker capacity/runtimes under atelet identity.
	relayLis, err := net.Listen("tcp", fmt.Sprintf(":%d", *relayPort))
	if err != nil {
		fatalf("listen relay :%d: %v", *relayPort, err)
	}
	relaySrv := grpc.NewServer(grpc.Creds(credentials.NewTLS(serverTLS)))
	ateapi.RegisterWorkerServiceServer(relaySrv, &workerRelay{
		client: ateapi.NewWorkerServiceClient(ateapiConn),
		epochs: epochs,
	})

	_, _ = fmt.Fprintf(os.Stdout, "ATELETSIM_READY port=%d relay_port=%d pod_uid=%s\n", *port, *relayPort, podUID)
	go func() {
		if err := relaySrv.Serve(relayLis); err != nil {
			fatalf("relay serve: %v", err)
		}
	}()
	if err := ateletSrv.Serve(ateletLis); err != nil {
		fatalf("atelet serve: %v", err)
	}
}

func fatalf(format string, args ...any) {
	_, _ = fmt.Fprintf(os.Stderr, "ATELETSIM_FATAL: "+format+"\n", args...)
	os.Exit(1)
}
