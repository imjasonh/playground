# Use ltx-vfs from a Go function on AWS Lambda

This guide runs a Go function on Lambda with its database in S3, using a pure
Go `database/sql` driver and the execution role's credentials.

The architecture is the one in the [Cloud Run guide](cloud-run-go.md): the
container image holds `ltx-vfs-server`, which links SQLite and the VFS, and a
Go program that starts it as a child process and queries it over loopback HTTP
with the `ltxsql` driver. Read that guide for how the driver treats
placeholders, transactions, and retries. This guide covers what differs on
Lambda.

The example is [`examples/go/cmd/lambda`](../examples/go/cmd/lambda). It serves
the same to-do API behind a Lambda function URL.

## Authentication

Lambda puts the execution role's temporary credentials in
`AWS_ACCESS_KEY_ID`, `AWS_SECRET_ACCESS_KEY`, and `AWS_SESSION_TOKEN`, and the
region in `AWS_REGION`. The server reads them from the environment like any
AWS SDK, so the image and the function's configuration hold no keys. The
server's child process inherits the environment.

Give the role these permissions on the bucket and prefix:

```json
{
  "Version": "2012-10-17",
  "Statement": [
    {
      "Effect": "Allow",
      "Action": ["s3:GetObject", "s3:PutObject", "s3:DeleteObject"],
      "Resource": "arn:aws:s3:::my-bucket/prefix/*"
    },
    {
      "Effect": "Allow",
      "Action": "s3:ListBucket",
      "Resource": "arn:aws:s3:::my-bucket"
    }
  ]
}
```

## How the function starts

`main` starts the server and opens the database before it calls
`lambda.Start`, so the work runs in Lambda's init phase, which has a 10-second
limit. A request handler turns each function URL event into an `http.Request`
and runs it through the same `http.Handler` that Cloud Run uses.

When Lambda freezes the environment between invocations, the server freezes
with it. The writer lease lasts 3 seconds, so it has expired by the next
invocation, and the server takes it again on its next write. A write after an
idle period works against a server on a local directory. It hasn't run on Lambda.

## Build and deploy

1. Build the image from the repository root. Lambda runs images that speak
   its runtime API, and `aws-lambda-go` does. Build for the architecture you
   pick for the function:

    ```bash
    docker build -f ltx-vfs/examples/go/Containerfile --build-arg CMD=lambda \
      --platform linux/arm64 -t ACCOUNT.dkr.ecr.REGION.amazonaws.com/todos:latest .
    aws ecr get-login-password --region REGION | \
      docker login --username AWS --password-stdin ACCOUNT.dkr.ecr.REGION.amazonaws.com
    docker push ACCOUNT.dkr.ecr.REGION.amazonaws.com/todos:latest
    ```

1. Create the bucket and an execution role with the policy above, plus the
   `AWSLambdaBasicExecutionRole` managed policy for logs.

1. Create the function and a function URL:

    ```bash
    aws lambda create-function --function-name todos --package-type Image \
      --code ImageUri=ACCOUNT.dkr.ecr.REGION.amazonaws.com/todos:latest \
      --architectures arm64 --memory-size 1024 --timeout 30 \
      --role arn:aws:iam::ACCOUNT:role/todos \
      --environment 'Variables={LTX_BUCKET=s3://my-bucket/prefix,LTX_DB=app}'
    aws lambda create-function-url-config --function-name todos --auth-type AWS_IAM
    ```

    `AWS_IAM` makes callers sign their requests. The example API has no
    authentication of its own, so use `NONE` only for a public service.

1. Call it with a SigV4-signing client, such as `curl --aws-sigv4`:

    ```bash
    curl -s --aws-sigv4 "aws:amz:REGION:lambda" --user "$AWS_ACCESS_KEY_ID:$AWS_SECRET_ACCESS_KEY" \
      -H "x-amz-security-token: $AWS_SESSION_TOKEN" \
      -d '{"title": "write docs"}' https://FUNCTION_URL_ID.lambda-url.REGION.on.aws/todos
    ```

## Concurrency and writers

Each Lambda execution environment runs its own server, and a database has one
writer at a time, chosen by a lease in the bucket. Two environments that write
at once compete. The loser's write fails with `not_leader` or `conflict`, and
the driver retries for about 3 seconds, which is the lease's lifetime. Reads
never need the lease.

A write can also commit in one environment while its response is lost, for
example when the environment is frozen or its connection drops. The driver
sends an idempotency key with each call and the same key on each retry, and the
writer records the key in the write's commit, so the retry returns the first
result without running the write again. Keys last 24 hours; the
[protocol](../README.md#retries-and-idempotency-keys) section has the details.

For a database with steady writes, set reserved concurrency to 1 on the
function:

```bash
aws lambda put-function-concurrency --function-name todos --reserved-concurrent-executions 1
```

That serializes all requests, writes and reads. To scale reads, run a
single-writer service next to the function and point the Go code at its URL
with `sql.Open("ltx", url)`, or accept the retries if writes are rare.

## Metrics and traces

`ltx-vfs-server` exports a span for each query, with a child span for each S3
request, and the engine's metrics, over OTLP/HTTP. It exports nothing until
the `OTEL_*` variables ask it to; the
[server's README section](../README.md#export-metrics-and-traces) lists them.
The server inherits the function's environment.

On Lambda, run the
[AWS Distro for OpenTelemetry (ADOT) Collector](https://aws-otel.github.io/docs/getting-started/lambda)
as a Lambda extension. The server sends to it on `localhost:4318`, and it
writes traces to X-Ray and metrics to CloudWatch with the execution role's
credentials.

The server flushes before every reply. Lambda sets
`AWS_LAMBDA_FUNCTION_NAME`, and with it the server exports each query's span
and the current metrics before it answers your Go program, so nothing waits
in a buffer while Lambda freezes the environment. The cost is one loopback
request to the Collector per query.

1. Container images can't use Lambda layers, so put the Collector's layer in
   the image. Find the ADOT Collector layer ARN for your region and
   architecture in the ADOT documentation, and download its contents next to
   the `Containerfile`:

    ```bash
    curl -sSfL -o adot.zip "$(aws lambda get-layer-version-by-arn \
      --arn ADOT_COLLECTOR_LAYER_ARN --query Content.Location --output text)"
    unzip -d ltx-vfs/examples/go/adot adot.zip
    ```

1. Save the Collector's configuration as
   `ltx-vfs/examples/go/adot/collector-config/config.yaml`, replacing the
   layer's default:

    ```yaml
    receivers:
      otlp:
        protocols:
          http:
            endpoint: localhost:4318
    exporters:
      awsxray: {}
      awsemf:
        namespace: ltx-vfs
    service:
      pipelines:
        traces:
          receivers: [otlp]
          exporters: [awsxray]
        metrics:
          receivers: [otlp]
          exporters: [awsemf]
    ```

1. Add the layer to the runtime stage of
   [`examples/go/Containerfile`](../examples/go/Containerfile), before
   `USER`:

    ```dockerfile
    COPY ltx-vfs/examples/go/adot/ /opt/
    ```

1. Give the execution role the `AWSXRayDaemonWriteAccess` managed policy.
   `AWSLambdaBasicExecutionRole` already lets `awsemf` write the CloudWatch
   embedded metric format logs that become metrics.

1. Set the variables on the function, beside `LTX_BUCKET` and `LTX_DB`:

    ```bash
    aws lambda update-function-configuration --function-name todos --environment \
      'Variables={LTX_BUCKET=s3://my-bucket/prefix,LTX_DB=app,OTEL_EXPORTER_OTLP_ENDPOINT=http://localhost:4318,OTEL_SERVICE_NAME=todos}'
    ```

Traces appear in X-Ray under the service name, and metrics in CloudWatch under
the `ltx-vfs` namespace. The `ltxsql` driver sends no `traceparent`, and
Lambda's own trace header is `X-Amzn-Trace-Id`, so each query starts its own
trace.

## Limits

- The server reads each page it needs from S3 on a cold start, and the
  page cache starts empty in each new environment. The first queries of a new
  environment are the slowest. `LTX_TIER2_BYTES` sets the size of the
  server's second cache tier (64 MiB by default); memory counts against the
  function's limit.
- The example's `Containerfile` and the Lambda deployment haven't been run
  against a real account. The handler's translation of function URL events is
  unit tested, and the Go packages are tested against a real `ltx-vfs-server`
  and a directory bucket.
- The ADOT Collector hasn't run with this image on Lambda. The server's
  flush before each reply is tested against a local OTLP receiver and an
  `otelcol` binary.
