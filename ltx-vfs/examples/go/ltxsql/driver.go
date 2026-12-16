// Package ltxsql is a pure Go database/sql driver for the ltx-vfs HTTP query
// protocol, and a launcher for the ltx-vfs-server process that answers it.
//
// A pure Go SQLite driver can't load the ltx VFS, because the VFS is C and Rust
// code inside ltx-vfs-server's own copy of SQLite. The program runs
// ltx-vfs-server as a child process (see [StartServer]) and queries it over
// HTTP on the loopback interface with this driver:
//
//	db, err := sql.Open("ltx", "http://127.0.0.1:8081?branch=main")
//
// Each statement is one request, and the protocol keeps no state between
// requests, so the driver has no transactions. To make writes atomic, send them
// in one Exec call between BEGIN and COMMIT:
//
//	db.ExecContext(ctx, "BEGIN; UPDATE a SET n = n - ?; UPDATE b SET n = n + ?; COMMIT", 1, 1)
//
// The protocol has no bound parameters either, so the driver writes each ?
// argument into the statement as a quoted literal.
//
// Each statement carries a random idempotency key, and every retry of it sends
// the same key. A write whose response was lost therefore applies once, and the
// retry returns the first response, as long as it comes within 24 hours.
package ltxsql

import (
	"bytes"
	"context"
	"crypto/rand"
	"database/sql"
	"database/sql/driver"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/http"
	"net/url"
	"strconv"
	"sync/atomic"
	"time"
)

const (
	queryPath       = "/v1/query"
	minTxIDHeader   = "x-ltx-min-txid"
	txIDHeader      = "x-ltx-txid"
	defaultRetries  = 6
	firstRetryDelay = 100 * time.Millisecond
	maxRetryDelay   = 2 * time.Second
)

func init() {
	sql.Register("ltx", Driver{})
}

// ErrNoTransactions is returned by Begin. Send BEGIN and COMMIT in one Exec
// instead.
var ErrNoTransactions = errors.New("ltxsql: each request is its own connection state; put BEGIN and COMMIT in one Exec call")

// Error is a failed query. Code is one of the protocol's error codes, such as
// "bad_request" or "not_leader".
type Error struct {
	Code    string
	Message string
	Status  int
}

func (e *Error) Error() string {
	return fmt.Sprintf("ltx %s (HTTP %d): %s", e.Code, e.Status, e.Message)
}

// Retryable reports whether sending the same request again can succeed, which
// is true for the codes that the protocol marks as retryable.
// A request that failed before a response arrived is retried too.
func (e *Error) Retryable() bool {
	switch e.Code {
	case "stale_read", "not_leader", "conflict", "unavailable":
		return true
	}
	return false
}

// Driver is the database/sql driver registered as "ltx". The data source name
// is the server's base URL. The query parameters are branch (default main) and
// retries (default 6), the number of attempts for a retryable error.
type Driver struct{}

// Open implements driver.Driver.
func (d Driver) Open(dsn string) (driver.Conn, error) {
	c, err := d.OpenConnector(dsn)
	if err != nil {
		return nil, err
	}
	return c.Connect(context.Background())
}

// OpenConnector implements driver.DriverContext.
func (Driver) OpenConnector(dsn string) (driver.Connector, error) {
	u, err := url.Parse(dsn)
	if err != nil {
		return nil, fmt.Errorf("ltxsql: parse data source name: %w", err)
	}
	if u.Scheme != "http" && u.Scheme != "https" || u.Host == "" {
		return nil, fmt.Errorf("ltxsql: data source name %q is not an http(s) URL", dsn)
	}
	q := u.Query()
	retries := defaultRetries
	if s := q.Get("retries"); s != "" {
		retries, err = strconv.Atoi(s)
		if err != nil || retries < 1 {
			return nil, fmt.Errorf("ltxsql: retries %q is not a positive number", s)
		}
	}
	branch := q.Get("branch")
	if branch == "" {
		branch = "main"
	}
	return &connector{
		endpoint: (&url.URL{Scheme: u.Scheme, Host: u.Host, Path: queryPath}).String(),
		branch:   branch,
		retries:  retries,
		client:   &http.Client{Timeout: 60 * time.Second},
	}, nil
}

type connector struct {
	endpoint string
	branch   string
	retries  int
	client   *http.Client
	// minTxID is the highest transaction ID any response has reported. Sent
	// back on each request, it makes a read see every earlier write.
	minTxID atomic.Uint64
}

func (c *connector) Connect(context.Context) (driver.Conn, error) { return &conn{c: c}, nil }
func (c *connector) Driver() driver.Driver                        { return Driver{} }

type conn struct{ c *connector }

func (*conn) Prepare(string) (driver.Stmt, error) {
	return nil, errors.New("ltxsql: prepared statements are not supported; use db.QueryContext or db.ExecContext")
}
func (*conn) Close() error              { return nil }
func (*conn) Begin() (driver.Tx, error) { return nil, ErrNoTransactions }
func (*conn) BeginTx(context.Context, driver.TxOptions) (driver.Tx, error) {
	return nil, ErrNoTransactions
}

func (cn *conn) ExecContext(ctx context.Context, query string, args []driver.NamedValue) (driver.Result, error) {
	resp, err := cn.c.query(ctx, query, args)
	if err != nil {
		return nil, err
	}
	return result{changes: resp.Changes}, nil
}

func (cn *conn) QueryContext(ctx context.Context, query string, args []driver.NamedValue) (driver.Rows, error) {
	resp, err := cn.c.query(ctx, query, args)
	if err != nil {
		return nil, err
	}
	return &rows{resp: resp}, nil
}

type result struct{ changes int64 }

func (result) LastInsertId() (int64, error) {
	return 0, errors.New("ltxsql: LastInsertId is not supported; select last_insert_rowid() in the same Exec or use RETURNING")
}
func (r result) RowsAffected() (int64, error) { return r.changes, nil }

type queryRequest struct {
	SQL            string `json:"sql"`
	Branch         string `json:"branch"`
	IdempotencyKey string `json:"idempotency_key"`
}

// transportError is a request that failed before a response arrived. The
// server may have run it, so only a request with an idempotency key retries.
type transportError struct{ err error }

func (e *transportError) Error() string { return "ltxsql: " + e.err.Error() }
func (e *transportError) Unwrap() error { return e.err }

type queryResponse struct {
	Columns []string            `json:"columns"`
	Rows    [][]json.RawMessage `json:"rows"`
	Changes int64               `json:"changes"`
}

type errorResponse struct {
	Code    string `json:"code"`
	Message string `json:"message"`
}

// query sends the statement and, for a retryable error or a lost response,
// sends it again with the same idempotency key and exponential backoff until
// the attempts run out or ctx ends.
func (c *connector) query(ctx context.Context, query string, args []driver.NamedValue) (*queryResponse, error) {
	statement, err := interpolate(query, args)
	if err != nil {
		return nil, err
	}
	body, err := json.Marshal(queryRequest{SQL: statement, Branch: c.branch, IdempotencyKey: rand.Text()})
	if err != nil {
		return nil, err
	}
	delay := firstRetryDelay
	for attempt := 1; ; attempt++ {
		resp, err := c.post(ctx, body)
		if err == nil || !retryable(ctx, err) || attempt >= c.retries {
			return resp, err
		}
		timer := time.NewTimer(delay)
		select {
		case <-ctx.Done():
			timer.Stop()
			return nil, ctx.Err()
		case <-timer.C:
		}
		delay = min(delay*2, maxRetryDelay)
	}
}

func retryable(ctx context.Context, err error) bool {
	var qerr *Error
	if errors.As(err, &qerr) {
		return qerr.Retryable()
	}
	var terr *transportError
	return errors.As(err, &terr) && ctx.Err() == nil
}

func (c *connector) post(ctx context.Context, body []byte) (*queryResponse, error) {
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, c.endpoint, bytes.NewReader(body))
	if err != nil {
		return nil, err
	}
	req.Header.Set("Content-Type", "application/json")
	if seen := c.minTxID.Load(); seen > 0 {
		req.Header.Set(minTxIDHeader, strconv.FormatUint(seen, 10))
	}
	res, err := c.client.Do(req)
	if err != nil {
		return nil, &transportError{err: err}
	}
	defer res.Body.Close()
	data, err := io.ReadAll(res.Body)
	if err != nil {
		return nil, &transportError{err: fmt.Errorf("read response: %w", err)}
	}
	if res.StatusCode != http.StatusOK {
		var e errorResponse
		if json.Unmarshal(data, &e) != nil || e.Code == "" {
			e = errorResponse{Code: "internal", Message: string(data)}
		}
		return nil, &Error{Code: e.Code, Message: e.Message, Status: res.StatusCode}
	}
	var out queryResponse
	dec := json.NewDecoder(bytes.NewReader(data))
	if err := dec.Decode(&out); err != nil {
		return nil, fmt.Errorf("ltxsql: decode response: %w", err)
	}
	if txid, err := strconv.ParseUint(res.Header.Get(txIDHeader), 10, 64); err == nil {
		for {
			cur := c.minTxID.Load()
			if txid <= cur || c.minTxID.CompareAndSwap(cur, txid) {
				break
			}
		}
	}
	return &out, nil
}

type rows struct {
	resp *queryResponse
	next int
}

func (r *rows) Columns() []string { return r.resp.Columns }
func (r *rows) Close() error      { return nil }

func (r *rows) Next(dest []driver.Value) error {
	if r.next >= len(r.resp.Rows) {
		return io.EOF
	}
	row := r.resp.Rows[r.next]
	r.next++
	for i := range dest {
		v, err := decodeValue(row[i])
		if err != nil {
			return fmt.Errorf("ltxsql: column %q: %w", r.resp.Columns[i], err)
		}
		dest[i] = v
	}
	return nil
}
