package ltxsql

import (
	"context"
	"database/sql"
	"encoding/json"
	"errors"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"sync/atomic"
	"testing"
	"time"
)

func TestRetriesRetryableErrorsAndSendsMinTxID(t *testing.T) {
	var calls atomic.Int32
	var gotMin atomic.Value
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		var req queryRequest
		if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
			t.Error(err)
		}
		if req.Branch != "dev" || req.SQL != "SELECT 'x'" {
			t.Errorf("request = %+v", req)
		}
		gotMin.Store(r.Header.Get(minTxIDHeader))
		w.Header().Set("Content-Type", "application/json")
		w.Header().Set(txIDHeader, "7")
		if calls.Add(1) < 3 {
			w.WriteHeader(http.StatusServiceUnavailable)
			_, _ = w.Write([]byte(`{"code":"not_leader","message":"another node holds the lease"}`))
			return
		}
		_, _ = w.Write([]byte(`{"columns":["c"],"rows":[["x"]],"changes":0,"txid":7,"branch":"dev"}`))
	}))
	defer srv.Close()

	db, err := sql.Open("ltx", srv.URL+"?branch=dev&retries=4")
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()
	var got string
	if err := db.QueryRow("SELECT ?", "x").Scan(&got); err != nil {
		t.Fatal(err)
	}
	if got != "x" || calls.Load() != 3 {
		t.Errorf("got %q after %d calls, want x after 3", got, calls.Load())
	}
	if err := db.QueryRow("SELECT ?", "x").Scan(&got); err != nil {
		t.Fatal(err)
	}
	if gotMin.Load() != "7" {
		t.Errorf("x-ltx-min-txid = %v, want 7", gotMin.Load())
	}
}

func TestRetriesALostResponseWithTheSameIdempotencyKey(t *testing.T) {
	var keys []string
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		var req queryRequest
		if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
			t.Error(err)
		}
		keys = append(keys, req.IdempotencyKey)
		if len(keys) == 1 {
			// The write ran, but the response never arrives.
			conn, _, err := w.(http.Hijacker).Hijack()
			if err != nil {
				t.Error(err)
				return
			}
			_ = conn.Close()
			return
		}
		w.Header().Set(txIDHeader, "9")
		_, _ = w.Write([]byte(`{"columns":[],"rows":[],"changes":1,"txid":9,"branch":"main"}`))
	}))
	defer srv.Close()

	db, err := sql.Open("ltx", srv.URL)
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()
	for range 2 {
		if _, err := db.Exec("INSERT INTO t VALUES (1)"); err != nil {
			t.Fatal(err)
		}
	}
	if len(keys) != 3 || keys[0] == "" || keys[0] != keys[1] || keys[1] == keys[2] {
		t.Errorf("idempotency keys = %q, want one key for both attempts of the first statement and another for the second", keys)
	}
}

func TestDoesNotRetryOtherErrors(t *testing.T) {
	var calls atomic.Int32
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) {
		calls.Add(1)
		w.WriteHeader(http.StatusBadRequest)
		_, _ = w.Write([]byte(`{"code":"bad_request","message":"no such table: t"}`))
	}))
	defer srv.Close()

	db, err := sql.Open("ltx", srv.URL)
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()
	_, err = db.Exec("SELECT * FROM t")
	var qerr *Error
	if !errors.As(err, &qerr) || qerr.Code != "bad_request" || qerr.Retryable() {
		t.Fatalf("err = %v, want a bad_request *Error", err)
	}
	if calls.Load() != 1 {
		t.Errorf("calls = %d, want 1", calls.Load())
	}
}

func TestRefusesTransactionsAndBadDSNs(t *testing.T) {
	db, err := sql.Open("ltx", "http://127.0.0.1:1")
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()
	if _, err := db.Begin(); !errors.Is(err, ErrNoTransactions) {
		t.Errorf("Begin error = %v, want ErrNoTransactions", err)
	}
	for _, dsn := range []string{"127.0.0.1:8081", "file:app.db", "http://h?retries=0"} {
		if _, err := (Driver{}).OpenConnector(dsn); err == nil {
			t.Errorf("OpenConnector(%q) succeeded", dsn)
		}
	}
}

// serverBinary returns the ltx-vfs-server to test against. Without one, the
// tests that need it skip.
func serverBinary(t *testing.T) string {
	t.Helper()
	path := os.Getenv("LTX_VFS_SERVER")
	if path == "" {
		t.Skip("set LTX_VFS_SERVER to the path of ltx-vfs-server to run this test")
	}
	return path
}

func TestAgainstServer(t *testing.T) {
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()
	bucket := filepath.Join(t.TempDir(), "bucket")
	srv, err := StartServer(ctx, ServerConfig{Binary: serverBinary(t), Bucket: bucket, DB: "app"})
	if err != nil {
		t.Fatal(err)
	}
	defer srv.Close()
	db, err := sql.Open("ltx", srv.URL())
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()

	if _, err := db.ExecContext(ctx, "CREATE TABLE t (id INTEGER PRIMARY KEY, s TEXT, n INTEGER, f REAL, b BLOB)"); err != nil {
		t.Fatal(err)
	}
	hostile := "Robert'); DROP TABLE t;--"
	res, err := db.ExecContext(ctx, "INSERT INTO t (s, n, f, b) VALUES (?, ?, ?, ?)", hostile, int64(1)<<60, 2.5, []byte{1, 2, 3})
	if err != nil {
		t.Fatal(err)
	}
	if n, _ := res.RowsAffected(); n != 1 {
		t.Errorf("RowsAffected = %d, want 1", n)
	}
	var (
		s string
		n int64
		f float64
		b []byte
	)
	if err := db.QueryRowContext(ctx, "SELECT s, n, f, b FROM t").Scan(&s, &n, &f, &b); err != nil {
		t.Fatal(err)
	}
	if s != hostile || n != 1<<60 || f != 2.5 || string(b) != "\x01\x02\x03" {
		t.Errorf("round trip = %q, %d, %v, %v", s, n, f, b)
	}

	if _, err := db.ExecContext(ctx, "BEGIN; INSERT INTO t (s) VALUES (?); INSERT INTO t (s) VALUES (?); COMMIT", "a", "b"); err != nil {
		t.Fatal(err)
	}
	_, err = db.ExecContext(ctx, "BEGIN; INSERT INTO t (s) VALUES ('c')")
	var qerr *Error
	if !errors.As(err, &qerr) || qerr.Code != "bad_request" {
		t.Errorf("an unfinished transaction: err = %v, want bad_request", err)
	}
	var count int
	if err := db.QueryRowContext(ctx, "SELECT count(*) FROM t").Scan(&count); err != nil {
		t.Fatal(err)
	}
	if count != 3 {
		t.Errorf("count = %d, want 3", count)
	}
}

func TestStartServerReportsAnEarlyExit(t *testing.T) {
	if _, err := StartServer(t.Context(), ServerConfig{Binary: "/bin/false", Bucket: "unused", DB: "app"}); err == nil {
		t.Fatal("StartServer succeeded with a binary that exits")
	}
}
