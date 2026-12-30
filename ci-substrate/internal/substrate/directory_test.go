package substrate_test

import (
	"context"
	"net"
	"testing"

	ateapi "go.ate.dev/substrate/api/ateapi/v1"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/status"
	"google.golang.org/grpc/test/bufconn"

	"github.com/imjasonh/playground/ci-substrate/internal/substrate"
)

// fakeControl serves ListActors in two pages per atespace, and denies an
// atespace the caller has no role in.
type fakeControl struct {
	ateapi.UnimplementedControlServer
	actors map[string][]string // atespace -> uids
	denied map[string]bool
	calls  int
}

func (f *fakeControl) ListActors(_ context.Context, req *ateapi.ListActorsRequest) (*ateapi.ListActorsResponse, error) {
	f.calls++
	if f.denied[req.GetAtespace()] {
		return nil, status.Error(codes.PermissionDenied, "no role")
	}
	uids := f.actors[req.GetAtespace()]
	page := &ateapi.ListActorsResponse{}
	from, to := 0, len(uids)/2
	if req.GetOptions().GetPageToken() == "second" {
		from, to = to, len(uids)
	} else if len(uids) > 1 {
		page.NextPageToken = "second"
	} else {
		to = len(uids)
	}
	for _, uid := range uids[from:to] {
		page.Actors = append(page.Actors, &ateapi.Actor{Metadata: &ateapi.ResourceMetadata{Atespace: req.GetAtespace(), Uid: uid}})
	}
	return page, nil
}

func serve(t *testing.T, control ateapi.ControlServer) ateapi.ControlClient {
	t.Helper()
	lis := bufconn.Listen(1 << 20)
	srv := grpc.NewServer()
	ateapi.RegisterControlServer(srv, control)
	go srv.Serve(lis)
	t.Cleanup(srv.Stop)
	conn, err := grpc.NewClient("passthrough:///bufconn",
		grpc.WithContextDialer(func(context.Context, string) (net.Conn, error) { return lis.Dial() }),
		grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { conn.Close() })
	return ateapi.NewControlClient(conn)
}

func TestDirectoryInAtespace(t *testing.T) {
	dir := substrate.NewDirectory(serve(t, &fakeControl{
		actors: map[string][]string{"tenant-a": {"a1", "a2", "a3", "a4"}, "tenant-b": {"b1"}},
		denied: map[string]bool{"tenant-c": true},
	}))

	for _, tc := range []struct {
		atespace, uid string
		want          bool
	}{
		{"tenant-a", "a1", true},
		{"tenant-a", "a4", true}, // on the second page
		{"tenant-a", "b1", false},
		{"tenant-b", "b1", true},
		{"tenant-b", "a1", false},
		{"tenant-z", "a1", false},
	} {
		got, err := dir.InAtespace(t.Context(), tc.atespace, tc.uid)
		if err != nil || got != tc.want {
			t.Errorf("InAtespace(%q, %q) = %v, %v; want %v", tc.atespace, tc.uid, got, err, tc.want)
		}
	}
	// No role in the atespace is an error, never "not there".
	if got, err := dir.InAtespace(t.Context(), "tenant-c", "a1"); err == nil || got {
		t.Errorf("InAtespace in a denied atespace = %v, %v; want an error", got, err)
	}
}

func TestDirectoryCachesPositiveLookup(t *testing.T) {
	ctrl := &fakeControl{
		actors: map[string][]string{"tenant-a": {"a1", "a2"}},
	}
	dir := substrate.NewDirectory(serve(t, ctrl))

	ok, err := dir.InAtespace(t.Context(), "tenant-a", "a1")
	if err != nil || !ok {
		t.Fatalf("first InAtespace(a1) = %v, %v", ok, err)
	}
	afterFirst := ctrl.calls
	if afterFirst == 0 {
		t.Fatal("expected at least one ListActors call")
	}
	// Second lookup of a1 hits the positive cache without calling ListActors.
	ok, err = dir.InAtespace(t.Context(), "tenant-a", "a1")
	if err != nil || !ok {
		t.Fatalf("cached InAtespace(a1) = %v, %v", ok, err)
	}
	if ctrl.calls != afterFirst {
		t.Fatalf("cached positive lookup made ListActors calls: %d -> %d", afterFirst, ctrl.calls)
	}
	// Negative lookups are never cached, so a missing UID still queries ListActors.
	ok, err = dir.InAtespace(t.Context(), "tenant-a", "missing")
	if err != nil || ok {
		t.Fatalf("InAtespace(missing) = %v, %v; want false, nil", ok, err)
	}
	if ctrl.calls <= afterFirst {
		t.Fatalf("negative lookup did not query ListActors: calls stayed at %d", ctrl.calls)
	}
}
