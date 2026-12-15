package todos

import (
	"context"
	"database/sql"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/imjasonh/playground/ltx-vfs/examples/go/ltxsql"
)

func TestHandler(t *testing.T) {
	path := os.Getenv("LTX_VFS_SERVER")
	if path == "" {
		t.Skip("set LTX_VFS_SERVER to the path of ltx-vfs-server to run this test")
	}
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()
	srv, err := ltxsql.StartServer(ctx, ltxsql.ServerConfig{
		Binary: path,
		Bucket: filepath.Join(t.TempDir(), "bucket"),
		DB:     "todos",
	})
	if err != nil {
		t.Fatal(err)
	}
	defer srv.Close()
	db, err := sql.Open("ltx", srv.URL())
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()
	if err := Migrate(ctx, db); err != nil {
		t.Fatal(err)
	}
	if err := Migrate(ctx, db); err != nil {
		t.Fatalf("a second Migrate: %v", err)
	}

	h := Handler(db)
	do := func(method, path, body string) *httptest.ResponseRecorder {
		rec := httptest.NewRecorder()
		h.ServeHTTP(rec, httptest.NewRequestWithContext(ctx, method, path, strings.NewReader(body)))
		return rec
	}
	if rec := do("POST", "/todos", `{"title":"it's a trap"}`); rec.Code != http.StatusCreated {
		t.Fatalf("create: %d %s", rec.Code, rec.Body)
	}
	if rec := do("POST", "/todos", `{"title":""}`); rec.Code != http.StatusBadRequest {
		t.Errorf("empty title: %d", rec.Code)
	}
	if rec := do("POST", "/todos/1/done", ""); rec.Code != http.StatusNoContent {
		t.Errorf("done: %d %s", rec.Code, rec.Body)
	}
	if rec := do("POST", "/todos/99/done", ""); rec.Code != http.StatusNotFound {
		t.Errorf("done on a missing id: %d", rec.Code)
	}
	rec := do("GET", "/todos", "")
	want := `[{"id":1,"title":"it's a trap","done":true}]` + "\n"
	if rec.Code != http.StatusOK || rec.Body.String() != want {
		t.Errorf("list: %d %q, want %q", rec.Code, rec.Body, want)
	}
}
