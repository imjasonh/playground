// Command egress-probe is a minimal HTTPS server used by e2e/run-substrate.sh
// to test Substrate v1.1 TLS/mTLS egress (EgressClientCertificates + custom
// upstream CA) and RFC 8693 token exchange (tokenExchange) end to end.
package main

import (
	"crypto/ecdsa"
	"crypto/tls"
	"encoding/json"
	"log/slog"
	"net/http"
	"os"
	"strings"
	"time"
)

type echoResponse struct {
	Authorization string   `json:"authorization"`
	PeerURIs      []string `json:"peer_uris,omitempty"`
	PeerCurve     string   `json:"peer_curve,omitempty"`
}

func main() {
	addr := os.Getenv("ADDR")
	if addr == "" {
		addr = ":8443"
	}
	certFile := os.Getenv("TLS_CERT_FILE")
	if certFile == "" {
		certFile = "/run/servicedns/credential-bundle.pem"
	}
	keyFile := os.Getenv("TLS_KEY_FILE")
	if keyFile == "" {
		keyFile = certFile
	}

	mux := http.NewServeMux()
	mux.HandleFunc("/sts/exchange", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if err := r.ParseForm(); err != nil {
			http.Error(w, "bad form", http.StatusBadRequest)
			return
		}
		if gt := r.Form.Get("grant_type"); gt != "urn:ietf:params:oauth:grant-type:token-exchange" {
			http.Error(w, "unexpected grant_type: "+gt, http.StatusBadRequest)
			return
		}
		subj := r.Form.Get("subject_token")
		if len(strings.Split(subj, ".")) != 3 {
			http.Error(w, "missing or malformed subject_token JWT", http.StatusUnauthorized)
			return
		}
		w.Header().Set("Content-Type", "application/json")
		_ = json.NewEncoder(w).Encode(map[string]any{
			"access_token":      "e2e-exchanged-token",
			"issued_token_type": "urn:ietf:params:oauth:token-type:access_token",
			"token_type":        "Bearer",
			"expires_in":        300,
		})
	})

	mux.HandleFunc("/echo", func(w http.ResponseWriter, r *http.Request) {
		resp := echoResponse{
			Authorization: r.Header.Get("Authorization"),
		}
		if r.TLS != nil && len(r.TLS.PeerCertificates) > 0 {
			leaf := r.TLS.PeerCertificates[0]
			for _, u := range leaf.URIs {
				resp.PeerURIs = append(resp.PeerURIs, u.String())
			}
			if pub, ok := leaf.PublicKey.(*ecdsa.PublicKey); ok && pub.Curve != nil {
				resp.PeerCurve = pub.Curve.Params().Name
			}
		}
		w.Header().Set("Content-Type", "application/json")
		_ = json.NewEncoder(w).Encode(resp)
	})

	srv := &http.Server{
		Addr:              addr,
		Handler:           mux,
		ReadHeaderTimeout: 10 * time.Second,
		TLSConfig: &tls.Config{
			MinVersion: tls.VersionTLS13,
			ClientAuth: tls.RequestClientCert,
			GetCertificate: func(*tls.ClientHelloInfo) (*tls.Certificate, error) {
				c, err := tls.LoadX509KeyPair(certFile, keyFile)
				if err != nil {
					return nil, err
				}
				return &c, nil
			},
		},
	}

	slog.Info("egress-probe listening", "addr", addr, "cert", certFile)
	if err := srv.ListenAndServeTLS("", ""); err != nil {
		slog.Error("egress-probe failed", "err", err)
		os.Exit(1)
	}
}
