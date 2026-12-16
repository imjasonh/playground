package ltxsql

import (
	"database/sql/driver"
	"strings"
	"testing"
	"time"
)

func named(vals ...driver.Value) []driver.NamedValue {
	out := make([]driver.NamedValue, len(vals))
	for i, v := range vals {
		out[i] = driver.NamedValue{Ordinal: i + 1, Value: v}
	}
	return out
}

func TestInterpolate(t *testing.T) {
	when := time.Date(2026, 12, 15, 9, 30, 0, 0, time.FixedZone("EST", -5*3600))
	tests := []struct {
		name  string
		query string
		args  []driver.Value
		want  string
	}{
		{"integer", "SELECT ?", []driver.Value{int64(-7)}, "SELECT -7"},
		{"float", "SELECT ?, ?", []driver.Value{1.5, 2.0}, "SELECT 1.5, 2.0"},
		{"bool", "SELECT ?, ?", []driver.Value{true, false}, "SELECT 1, 0"},
		{"null", "SELECT ?", []driver.Value{nil}, "SELECT NULL"},
		{"blob", "SELECT ?", []driver.Value{[]byte{0, 0xff}}, "SELECT x'00ff'"},
		{"time", "SELECT ?", []driver.Value{when}, "SELECT '2026-12-15T14:30:00Z'"},
		{"quote doubled", "SELECT ?", []driver.Value{"it's"}, "SELECT 'it''s'"},
		{"injection stays text", "SELECT ?", []driver.Value{"'; DROP TABLE t; --"}, "SELECT '''; DROP TABLE t; --'"},
		{"backslash is plain", "SELECT ?", []driver.Value{`a\'b`}, `SELECT 'a\''b'`},
		{"placeholder in string", "SELECT '?', ?", []driver.Value{int64(1)}, "SELECT '?', 1"},
		{"escaped quote in string", "SELECT 'it''s ?', ?", []driver.Value{int64(1)}, "SELECT 'it''s ?', 1"},
		{"placeholder in quoted name", `SELECT "a?b", ?`, []driver.Value{int64(1)}, `SELECT "a?b", 1`},
		{"placeholder in line comment", "SELECT 1 -- ?\n, ?", []driver.Value{int64(2)}, "SELECT 1 -- ?\n, 2"},
		{"placeholder in block comment", "SELECT /* ? */ ?", []driver.Value{int64(3)}, "SELECT /* ? */ 3"},
		{"placeholder in bracket name", "SELECT [a?b], ?", []driver.Value{int64(4)}, "SELECT [a?b], 4"},
		{"minus and slash are operators", "SELECT 4 - ? / 2", []driver.Value{int64(2)}, "SELECT 4 - 2 / 2"},
		{"no arguments", "SELECT 1", nil, "SELECT 1"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			got, err := interpolate(tt.query, named(tt.args...))
			if err != nil {
				t.Fatal(err)
			}
			if got != tt.want {
				t.Errorf("got %q, want %q", got, tt.want)
			}
		})
	}
}

func TestInterpolateErrors(t *testing.T) {
	tests := []struct {
		name  string
		query string
		args  []driver.NamedValue
		want  string
	}{
		{"too few arguments", "SELECT ?, ?", named(int64(1)), "more ? placeholders"},
		{"too many arguments", "SELECT ?", named(int64(1), int64(2)), "1 ? placeholders and 2 arguments"},
		{"numbered", "SELECT ?1", named(int64(1)), "numbered parameters"},
		{"named colon", "SELECT :id", named(), "named parameter"},
		{"named at", "SELECT @id", named(), "named parameter"},
		{"named dollar", "SELECT $id", named(), "named parameter"},
		{"named argument", "SELECT ?", []driver.NamedValue{{Name: "id", Value: int64(1)}}, "named argument"},
		{"NUL in text", "SELECT ?", named("a\x00b"), "NUL"},
		{"NaN", "SELECT ?", named(nanValue()), "no SQLite literal"},
		{"unsupported type", "SELECT ?", named(struct{}{}), "unsupported argument type"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			_, err := interpolate(tt.query, tt.args)
			if err == nil || !strings.Contains(err.Error(), tt.want) {
				t.Fatalf("got %v, want an error containing %q", err, tt.want)
			}
		})
	}
}
