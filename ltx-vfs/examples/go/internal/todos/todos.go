// Package todos is the small application that the Cloud Run and Lambda
// examples serve: a to-do list in one SQLite table.
package todos

import (
	"context"
	"database/sql"
	"encoding/json"
	"errors"
	"net/http"
	"strings"

	"github.com/chainguard-dev/clog"
	"github.com/imjasonh/playground/ltx-vfs/examples/go/ltxsql"
)

// Todo is one row of the list.
type Todo struct {
	ID    int64  `json:"id"`
	Title string `json:"title"`
	Done  bool   `json:"done"`
}

// Migrate creates the table when it doesn't exist.
func Migrate(ctx context.Context, db *sql.DB) error {
	_, err := db.ExecContext(ctx, `CREATE TABLE IF NOT EXISTS todos (
		id INTEGER PRIMARY KEY,
		title TEXT NOT NULL,
		done INTEGER NOT NULL DEFAULT 0
	)`)
	return err
}

// Handler serves GET /todos, POST /todos with {"title": "..."}, and
// POST /todos/{id}/done.
func Handler(db *sql.DB) http.Handler {
	mux := http.NewServeMux()
	mux.HandleFunc("GET /todos", func(w http.ResponseWriter, r *http.Request) {
		rows, err := db.QueryContext(r.Context(), "SELECT id, title, done FROM todos ORDER BY id")
		if err != nil {
			fail(r.Context(), w, err)
			return
		}
		defer rows.Close()
		list := []Todo{}
		for rows.Next() {
			var t Todo
			if err := rows.Scan(&t.ID, &t.Title, &t.Done); err != nil {
				fail(r.Context(), w, err)
				return
			}
			list = append(list, t)
		}
		if err := rows.Err(); err != nil {
			fail(r.Context(), w, err)
			return
		}
		reply(w, http.StatusOK, list)
	})
	mux.HandleFunc("POST /todos", func(w http.ResponseWriter, r *http.Request) {
		var in struct {
			Title string `json:"title"`
		}
		if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 1<<16)).Decode(&in); err != nil || strings.TrimSpace(in.Title) == "" {
			http.Error(w, `body must be {"title": "..."}`, http.StatusBadRequest)
			return
		}
		var t Todo
		if err := db.QueryRowContext(r.Context(),
			"INSERT INTO todos (title) VALUES (?) RETURNING id, title, done", in.Title,
		).Scan(&t.ID, &t.Title, &t.Done); err != nil {
			fail(r.Context(), w, err)
			return
		}
		reply(w, http.StatusCreated, t)
	})
	mux.HandleFunc("POST /todos/{id}/done", func(w http.ResponseWriter, r *http.Request) {
		res, err := db.ExecContext(r.Context(), "UPDATE todos SET done = 1 WHERE id = ?", r.PathValue("id"))
		if err != nil {
			fail(r.Context(), w, err)
			return
		}
		if n, _ := res.RowsAffected(); n == 0 {
			http.NotFound(w, r)
			return
		}
		w.WriteHeader(http.StatusNoContent)
	})
	return mux
}

func reply(w http.ResponseWriter, status int, v any) {
	w.Header().Set("Content-Type", "application/json")
	w.WriteHeader(status)
	_ = json.NewEncoder(w).Encode(v)
}

// fail logs err and answers 503 for an error that the client may retry, and
// 500 for any other.
func fail(ctx context.Context, w http.ResponseWriter, err error) {
	clog.FromContext(ctx).ErrorContext(ctx, "request failed", "err", err)
	var qerr *ltxsql.Error
	if errors.As(err, &qerr) && qerr.Retryable() {
		http.Error(w, "database busy, try again", http.StatusServiceUnavailable)
		return
	}
	http.Error(w, "internal error", http.StatusInternalServerError)
}
