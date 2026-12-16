// Command lambda serves the to-do list from a Lambda function URL, with the
// database in S3. It runs ltx-vfs-server as a child process during the init
// phase and queries it over loopback HTTP. See docs/lambda-go.md.
package main

import (
	"context"
	"database/sql"
	"encoding/base64"
	"net/http"
	"net/http/httptest"
	"strings"

	"github.com/aws/aws-lambda-go/events"
	"github.com/aws/aws-lambda-go/lambda"
	"github.com/chainguard-dev/clog"
	"github.com/imjasonh/playground/ltx-vfs/examples/go/internal/todos"
	"github.com/imjasonh/playground/ltx-vfs/examples/go/ltxsql"
	"github.com/sethvargo/go-envconfig"
)

type config struct {
	Bucket    string `env:"LTX_BUCKET, required"`
	DB        string `env:"LTX_DB, default=app"`
	ServerBin string `env:"LTX_SERVER_BIN, default=/usr/local/bin/ltx-vfs-server"`
}

func main() {
	ctx := context.Background()
	var env config
	if err := envconfig.Process(ctx, &env); err != nil {
		clog.Fatal("config", "err", err)
	}
	srv, err := ltxsql.StartServer(ctx, ltxsql.ServerConfig{
		Binary: env.ServerBin,
		Bucket: env.Bucket,
		DB:     env.DB,
	})
	if err != nil {
		clog.Fatal("start ltx-vfs-server", "err", err)
	}
	db, err := sql.Open("ltx", srv.URL())
	if err != nil {
		clog.Fatal("open database", "err", err)
	}
	if err := todos.Migrate(ctx, db); err != nil {
		clog.Fatal("migrate", "err", err)
	}
	lambda.Start(handle(todos.Handler(db)))
}

// handle runs a function URL request through an http.Handler.
func handle(h http.Handler) func(context.Context, events.LambdaFunctionURLRequest) (events.LambdaFunctionURLResponse, error) {
	return func(ctx context.Context, ev events.LambdaFunctionURLRequest) (events.LambdaFunctionURLResponse, error) {
		body := ev.Body
		if ev.IsBase64Encoded {
			decoded, err := base64.StdEncoding.DecodeString(body)
			if err != nil {
				return events.LambdaFunctionURLResponse{StatusCode: http.StatusBadRequest, Body: "bad base64 body"}, nil
			}
			body = string(decoded)
		}
		target := ev.RawPath
		if ev.RawQueryString != "" {
			target += "?" + ev.RawQueryString
		}
		req, err := http.NewRequestWithContext(ctx, ev.RequestContext.HTTP.Method, target, strings.NewReader(body))
		if err != nil {
			return events.LambdaFunctionURLResponse{StatusCode: http.StatusBadRequest, Body: "bad request"}, nil
		}
		for k, v := range ev.Headers {
			req.Header.Set(k, v)
		}
		rec := httptest.NewRecorder()
		h.ServeHTTP(rec, req)
		return events.LambdaFunctionURLResponse{
			StatusCode: rec.Code,
			Headers:    map[string]string{"Content-Type": rec.Header().Get("Content-Type")},
			Body:       rec.Body.String(),
		}, nil
	}
}
