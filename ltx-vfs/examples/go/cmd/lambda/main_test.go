package main

import (
	"encoding/base64"
	"io"
	"net/http"
	"testing"

	"github.com/aws/aws-lambda-go/events"
)

func TestHandleRunsTheRequestThroughTheHandler(t *testing.T) {
	var gotBody, gotMethod, gotTarget, gotHeader string
	h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		b, _ := io.ReadAll(r.Body)
		gotBody, gotMethod, gotTarget, gotHeader = string(b), r.Method, r.URL.RequestURI(), r.Header.Get("X-Test")
		w.Header().Set("Content-Type", "application/json")
		w.WriteHeader(http.StatusCreated)
		_, _ = w.Write([]byte(`{"ok":true}`))
	})
	ev := events.LambdaFunctionURLRequest{
		RawPath:         "/todos",
		RawQueryString:  "a=b",
		Headers:         map[string]string{"x-test": "yes"},
		Body:            base64.StdEncoding.EncodeToString([]byte(`{"title":"t"}`)),
		IsBase64Encoded: true,
	}
	ev.RequestContext.HTTP.Method = "POST"
	resp, err := handle(h)(t.Context(), ev)
	if err != nil {
		t.Fatal(err)
	}
	if gotBody != `{"title":"t"}` || gotMethod != "POST" || gotTarget != "/todos?a=b" || gotHeader != "yes" {
		t.Errorf("handler saw %q %q %q %q", gotMethod, gotTarget, gotBody, gotHeader)
	}
	if resp.StatusCode != http.StatusCreated || resp.Body != `{"ok":true}` || resp.Headers["Content-Type"] != "application/json" {
		t.Errorf("response = %+v", resp)
	}
}
