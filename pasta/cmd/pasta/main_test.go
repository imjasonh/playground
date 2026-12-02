package main

import (
	"errors"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
	"time"

	"github.com/imjasonh/playground/pasta/internal/dsl"
	"github.com/imjasonh/playground/pasta/internal/engine"
	"github.com/imjasonh/playground/pasta/internal/loader"
	"github.com/imjasonh/playground/pasta/internal/runner"
)

func TestWalkSources_skipsVendorTrees(t *testing.T) {
	dir := t.TempDir()
	write := func(rel, body string) {
		t.Helper()
		p := filepath.Join(dir, rel)
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	write("main.go", "package main\n")
	write("vendor/github.com/x/y/y.go", "package y\n")
	write("node_modules/leftpad/index.js", "module.exports = 1\n")
	write(".venv/lib/site.py", "x = 1\n")

	got, _, err := walkSources(dir, parseSkipDirs("", nil), 0)
	if err != nil {
		t.Fatal(err)
	}
	if len(got) != 1 || filepath.Base(got[0]) != "main.go" {
		t.Fatalf("got %v, want only main.go (vendored trees skipped)", got)
	}
}

func TestWalkSources_skipsPackageLockJSON(t *testing.T) {
	dir := t.TempDir()
	for name, body := range map[string]string{
		"app.js":              "console.log(1)\n",
		"package-lock.json":   `{"lockfileVersion": 3}`,
		"npm-shrinkwrap.json": `{"name": "x"}`,
		"data.json":           `{"ok": true}`,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	got, _, err := walkSources(dir, map[string]bool{}, 0)
	if err != nil {
		t.Fatal(err)
	}
	bases := map[string]bool{}
	for _, p := range got {
		bases[filepath.Base(p)] = true
	}
	if !bases["app.js"] || !bases["data.json"] {
		t.Fatalf("expected app.js and data.json kept; got %v", got)
	}
	if bases["package-lock.json"] || bases["npm-shrinkwrap.json"] {
		t.Fatalf("generated lockfiles should be skipped; got %v", got)
	}
}

func TestWalkSources_skipsSymlink(t *testing.T) {
	dir := t.TempDir()
	real := filepath.Join(dir, "real.go")
	if err := os.WriteFile(real, []byte("package x\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	link := filepath.Join(dir, "link.go")
	if err := os.Symlink(real, link); err != nil {
		t.Skipf("symlink not supported: %v", err)
	}
	got, skipped, err := walkSources(dir, map[string]bool{}, 0)
	if err != nil {
		t.Fatal(err)
	}
	if len(skipped) != 0 {
		t.Fatalf("unexpected skipped: %v", skipped)
	}
	if len(got) != 1 || filepath.Base(got[0]) != "real.go" {
		t.Fatalf("got %v, want only real.go", got)
	}
}

func TestExpandSources_explicitPathMustExist(t *testing.T) {
	dir := t.TempDir()
	present := filepath.Join(dir, "present.go")
	if err := os.WriteFile(present, []byte("package p\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	got, _, err := expandSources([]string{present}, parseSkipDirs("", nil), 0)
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(got, []string{present}) {
		t.Fatalf("got %v, want [%s]", got, present)
	}
	_, _, err = expandSources([]string{filepath.Join(dir, "typo.go")}, parseSkipDirs("", nil), 0)
	if !errors.Is(err, fs.ErrNotExist) {
		t.Fatalf("mistyped explicit path: err=%v, want fs.ErrNotExist", err)
	}
}

// TestWalkThenRemove_skipsFile covers a file that another process deletes
// after the ./... walk lists it, such as the package.json that the Worker
// build check writes and removes while other CI steps run.
func TestWalkThenRemove_skipsFile(t *testing.T) {
	dir := t.TempDir()
	for _, name := range []string{"kept.json", "scratch.json"} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte("{}\n"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	paths, _, err := expandSources([]string{dir + "/..."}, parseSkipDirs("", nil), 0)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.Remove(filepath.Join(dir, "scratch.json")); err != nil {
		t.Fatal(err)
	}
	specs := make([]runner.FileSpec, 0, len(paths))
	for _, p := range paths {
		specs = append(specs, runner.FileSpec{Path: p})
	}
	results, err := runner.RunGroup(t.Context(), specs, nil, false)
	if err != nil {
		t.Fatalf("RunGroup: %v", err)
	}
	skips := map[string]string{}
	for _, r := range results {
		skips[filepath.Base(r.Path)] = r.SkipReason
	}
	want := map[string]string{"kept.json": "", "scratch.json": "file not found"}
	if !reflect.DeepEqual(skips, want) {
		t.Fatalf("skip reasons %v, want %v", skips, want)
	}
}

func TestFormatDiagnostic(t *testing.T) {
	got := formatDiagnostic("git/src/app.js", 12, dsl.SeverityHint, "ternary expression", "js_no_ternary")
	want := "git/src/app.js:12: hint: ternary expression [js_no_ternary]"
	if got != want {
		t.Errorf("got %q, want %q", got, want)
	}
	got = formatDiagnostic("main.go", 3, "", "unused ignore", "unused_ignore")
	want = "main.go:3: warning: unused ignore [unused_ignore]"
	if got != want {
		t.Errorf("empty severity: got %q, want %q", got, want)
	}
}

func TestParseFailOn(t *testing.T) {
	cases := []struct {
		in      string
		want    failOnLevel
		wantErr bool
	}{
		{in: "none", want: failOnNone},
		{in: "warning", want: failOnWarning},
		{in: "error", want: failOnError},
		{in: "bogus", wantErr: true},
	}
	for _, tc := range cases {
		got, err := parseFailOn(tc.in)
		if tc.wantErr {
			if err == nil {
				t.Errorf("%q: expected error", tc.in)
			}
			continue
		}
		if err != nil || got != tc.want {
			t.Errorf("%q: got (%v, %v), want (%v, nil)", tc.in, got, err, tc.want)
		}
	}
	if !severityAtLeast("error", failOnWarning) {
		t.Error("error should fail on warning threshold")
	}
	if severityAtLeast("hint", failOnWarning) {
		t.Error("hint should not fail on warning threshold")
	}
}

// analyzerRules copies the named shipped analyzers into a new rule
// directory and returns its path. It reads them relative to the package
// directory, so call it before a test changes directories.
func analyzerRules(t *testing.T, names ...string) string {
	t.Helper()
	rules := t.TempDir()
	for _, name := range names {
		cue, err := os.ReadFile(filepath.Join("..", "..", "analyzers", name, name+".cue"))
		if err != nil {
			t.Fatal(err)
		}
		writeFile(t, filepath.Join(rules, name, name+".cue"), string(cue), 0o644)
	}
	return rules
}

func TestRunFix_quiet(t *testing.T) {
	rules := analyzerRules(t, "js_debugger")
	writeFile(t, filepath.Join(rules, "inline_hint", "inline_hint.cue"), `package inline_hint
import "github.com/imjasonh/pasta/schema"
inline_hint: schema.#Analyzer & {
	name: "inline_hint"
	version: "0.1.0"
	facts: {}
	rules: inline_hint: {
		name: "inline_hint"
		doc: "hint test rule"
		languages: ["javascript"]
		requires: []
		provides: []
		match: {node: "ternary_expression"}
		diagnose: {severity: "hint", message: "ternary expression"}
	}
}
`, 0o644)
	src := filepath.Join(t.TempDir(), "a.js")
	writeFile(t, src, "debugger;\nconst x = a ? b : c;\n", 0o644)
	run := func(flags ...string) (string, int) {
		t.Helper()
		var code int
		out := captureStderr(t, func() {
			code = runFix(append(append([]string{"-nocache", "-rules", rules}, flags...), src))
		})
		return out, code
	}

	out, code := run("-fail-on=warning")
	if code != 1 || !strings.Contains(out, "warning: debugger statement") || !strings.Contains(out, "hint: ternary expression") {
		t.Errorf("-fail-on=warning: exit %d, want 1 with the warning and the hint:\n%s", code, out)
	}
	out, code = run("-fail-on=warning", "-quiet")
	if code != 1 || !strings.Contains(out, "warning: debugger statement") || strings.Contains(out, "ternary") {
		t.Errorf("-fail-on=warning -quiet: exit %d, want 1 with only the warning:\n%s", code, out)
	}
	out, code = run("-quiet")
	if code != 0 || !strings.Contains(out, "hint: ternary expression") {
		t.Errorf("-quiet without -fail-on: exit %d, want 0 with every finding:\n%s", code, out)
	}
}

// captureStderr returns what f writes to os.Stderr.
func captureStderr(t *testing.T, f func()) string {
	t.Helper()
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	out := make(chan string)
	go func() {
		b, _ := io.ReadAll(r)
		out <- string(b)
	}()
	orig := os.Stderr
	os.Stderr = w
	func() {
		defer func() { os.Stderr = orig }()
		f()
	}()
	w.Close()
	return <-out
}

func TestWriteFixedFile_refusesSymlink(t *testing.T) {
	dir := t.TempDir()
	real := filepath.Join(dir, "real.go")
	if err := os.WriteFile(real, []byte("package x\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	link := filepath.Join(dir, "link.go")
	if err := os.Symlink(real, link); err != nil {
		t.Skipf("symlink not supported: %v", err)
	}
	if err := writeFixedFile(link, []byte("package y\n")); err == nil {
		t.Fatal("expected refusal to write through symlink")
	}
	got, err := os.ReadFile(real)
	if err != nil {
		t.Fatal(err)
	}
	if string(got) != "package x\n" {
		t.Fatalf("symlink target was modified: %q", got)
	}
}

func TestWalkSources_filtersByMaxFileSize(t *testing.T) {
	dir := t.TempDir()
	small := []byte("package x\n")
	big := make([]byte, 5_000_000) // 5 MB
	for i := range big {
		big[i] = ' '
	}
	for name, data := range map[string][]byte{
		"small.go": small,
		"big.go":   big,
		"tiny.go":  small,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), data, 0o644); err != nil {
			t.Fatal(err)
		}
	}

	got, skipped, err := walkSources(dir, map[string]bool{}, 1<<20)
	if err != nil {
		t.Fatal(err)
	}
	// Strip the temp-dir prefix so the assertion is portable.
	rel := func(paths []string) []string {
		out := make([]string, len(paths))
		for i, p := range paths {
			out[i] = filepath.Base(p)
		}
		return out
	}
	wantKept := []string{"small.go", "tiny.go"}
	wantSkipped := []string{"big.go"}
	if got := rel(got); !sortedEqual(got, wantKept) {
		t.Errorf("kept: got %v, want %v", got, wantKept)
	}
	if got := rel(skipped); !sortedEqual(got, wantSkipped) {
		t.Errorf("skipped: got %v, want %v", got, wantSkipped)
	}
}

func TestWalkSources_zeroMaxDisablesCap(t *testing.T) {
	dir := t.TempDir()
	big := make([]byte, 5_000_000)
	if err := os.WriteFile(filepath.Join(dir, "huge.go"), big, 0o644); err != nil {
		t.Fatal(err)
	}
	got, skipped, err := walkSources(dir, map[string]bool{}, 0)
	if err != nil {
		t.Fatal(err)
	}
	if len(got) != 1 || filepath.Base(got[0]) != "huge.go" {
		t.Errorf("expected huge.go to be kept with maxFileSize=0; got %v", got)
	}
	if len(skipped) != 0 {
		t.Errorf("expected no skipped files; got %v", skipped)
	}
}

func TestResolveMaxFileSize(t *testing.T) {
	cases := []struct {
		name string
		cfg  *loader.Config
		want int64
	}{
		{name: "nil config", cfg: nil, want: defaultMaxFileSize},
		{name: "unset field", cfg: &loader.Config{}, want: defaultMaxFileSize},
		{name: "explicit zero", cfg: &loader.Config{MaxFileSize: int64Ptr(0)}, want: 0},
		{name: "explicit value", cfg: &loader.Config{MaxFileSize: int64Ptr(42)}, want: 42},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := resolveMaxFileSize(tc.cfg); got != tc.want {
				t.Errorf("got %d, want %d", got, tc.want)
			}
		})
	}
}

func TestResolveParseTimeout(t *testing.T) {
	cases := []struct {
		name string
		flag time.Duration
		cfg  *loader.Config
		want time.Duration
	}{
		{name: "default", flag: -1, cfg: nil, want: engine.DefaultParseTimeout},
		{name: "flag wins", flag: 500 * time.Millisecond, cfg: &loader.Config{ParseTimeout: int64Ptr(9999)}, want: 500 * time.Millisecond},
		{name: "flag zero disables", flag: 0, cfg: nil, want: 0},
		{name: "config ms", flag: -1, cfg: &loader.Config{ParseTimeout: int64Ptr(1500)}, want: 1500 * time.Millisecond},
		{name: "config zero disables", flag: -1, cfg: &loader.Config{ParseTimeout: int64Ptr(0)}, want: 0},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := resolveParseTimeout(tc.flag, tc.cfg); got != tc.want {
				t.Errorf("got %v, want %v", got, tc.want)
			}
		})
	}
}

func TestMemoryLimit(t *testing.T) {
	cases := []struct {
		name       string
		budget     int64
		gomemlimit string
		want       int64
	}{
		{name: "default budget", budget: -1, want: engine.DefaultTreeBudget + 2<<30},
		{name: "twice a large budget", budget: 6 << 30, want: 12 << 30},
		{name: "headroom for a small budget", budget: 256 << 20, want: 256<<20 + 2<<30},
		{name: "keep every tree", budget: 0, want: 0},
		{name: "GOMEMLIMIT wins", budget: -1, gomemlimit: "1GiB", want: 0},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := memoryLimit(tc.budget, tc.gomemlimit); got != tc.want {
				t.Errorf("got %d, want %d", got, tc.want)
			}
		})
	}
}

// Local helpers — defined here rather than in main.go because they're
// test-only.

func int64Ptr(n int64) *int64 { return &n }

func sortedEqual(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	ac := append([]string(nil), a...)
	bc := append([]string(nil), b...)
	sortStrings(ac)
	sortStrings(bc)
	return reflect.DeepEqual(ac, bc)
}

func sortStrings(s []string) {
	for i := 1; i < len(s); i++ {
		for j := i; j > 0 && s[j-1] > s[j]; j-- {
			s[j-1], s[j] = s[j], s[j-1]
		}
	}
}

func TestFormatCompletionReport(t *testing.T) {
	got := formatCompletionReport(100, 12, 5_000_000, time.Second)
	want := "scanned 100 files, 12 rules, 5.0 MB/s"
	if got != want {
		t.Fatalf("got %q, want %q", got, want)
	}
	// Zero duration must not Inf/NaN.
	got = formatCompletionReport(0, 0, 0, 0)
	want = "scanned 0 files, 0 rules, 0.0 MB/s"
	if got != want {
		t.Fatalf("zero: got %q, want %q", got, want)
	}
}

func TestCountRules(t *testing.T) {
	analyzers := []*dsl.Analyzer{
		{Name: "a", Rules: map[string]dsl.Rule{"r1": {}, "r2": {}}},
		{Name: "b", Rules: map[string]dsl.Rule{"r3": {}}},
		{Name: "c", Rules: nil},
	}
	if n := countRules(analyzers); n != 3 {
		t.Fatalf("countRules=%d, want 3", n)
	}
	if n := countRules(nil); n != 0 {
		t.Fatalf("nil=%d, want 0", n)
	}
}
