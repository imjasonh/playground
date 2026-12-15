# Use a database in GCS or S3 from your machine

This guide opens an `ltx-vfs` database in a Cloud Storage or S3 bucket from a
local shell, with the credentials you already have on the machine.

You can query the bucket in three ways: by loading `libltx_vfs` as an extension
into stock `sqlite3` (or Python, Ruby, and other SQLite drivers), with the
`ltx-vfs` CLI, or through `ltx-vfs-server`.

## Install

Build the loadable SQLite extension (`ltx-vfs/target/release/libltx_vfs.so` on
Linux, `.dylib` on macOS):

```bash
cargo build --manifest-path ltx-vfs/Cargo.toml --release --lib
```

Or install the standalone `ltx-vfs` CLI (default features include the Cloud
Storage and S3 clients):

```bash
cargo install --path ltx-vfs --locked
```

The server needs the `server` feature:

```bash
cargo install --path ltx-vfs --locked --no-default-features --features server --bin ltx-vfs-server
```

## Use with stock `sqlite3`

With your GCS or S3 credentials configured (see the following sections), load
`libltx_vfs` into stock `sqlite3` (3.31.0 or later) and open a URI with
`vfs=ltx`:

```bash
sqlite3 :memory: \
  -cmd ".load ltx-vfs/target/release/libltx_vfs" \
  -cmd ".open 'file:app.db?vfs=ltx&bucket=gs://my-bucket/prefix'" \
  "SELECT * FROM notes;"
```

Or set `LTX_BUCKET=gs://my-bucket/prefix` in the environment and open
`file:app.db?vfs=ltx`. The `ltx_*` branching and deploy SQL functions register
automatically on every `vfs=ltx` connection. When `sqlite3` closes the database,
it releases its writer lease so the next invocation can write immediately.

## Google Cloud Storage

1. Sign in once with Application Default Credentials:

    ```bash
    gcloud auth application-default login
    ```

    ltx-vfs reads the file this writes (`~/.config/gcloud/application_default_credentials.json`).
    It also accepts `GOOGLE_APPLICATION_CREDENTIALS` (a service account key or a
    Workload Identity Federation config) and `GOOGLE_OAUTH_ACCESS_TOKEN`.

1. Make sure your account has `roles/storage.objectUser` on the bucket. The
   database needs to read, create, overwrite, and delete objects.

1. Run SQL:

    ```bash
    ltx-vfs --bucket gs://my-bucket/prefix --db app sql \
      "CREATE TABLE notes (id INTEGER PRIMARY KEY, body TEXT)"
    ltx-vfs --bucket gs://my-bucket/prefix --db app sql \
      "INSERT INTO notes (body) VALUES ('hello'); SELECT * FROM notes"
    ```

## Amazon S3 and S3-compatible stores

ltx-vfs reads credentials the way the AWS SDKs do: the `AWS_ACCESS_KEY_ID`,
`AWS_SECRET_ACCESS_KEY`, and `AWS_SESSION_TOKEN` variables first, then the
`AWS_PROFILE` profile (or `default`) in `~/.aws/credentials` and
`~/.aws/config`, including roles that a profile assumes with `source_profile`.
It needs a region.

```bash
export AWS_PROFILE=my-profile
export AWS_REGION=us-east-1
ltx-vfs --bucket s3://my-bucket/prefix --db app sql "SELECT count(*) FROM notes"
```

SSO profiles and `credential_process` aren't supported. If you sign in with
`aws sso login`, export short-lived keys into the environment instead:

```bash
eval "$(aws configure export-credentials --profile my-profile --format env)"
```

For R2, MinIO, or Tigris, set `AWS_ENDPOINT_URL` to the store's S3 endpoint and
use that store's access keys.

The role or user needs `s3:GetObject`, `s3:PutObject`, `s3:DeleteObject`, and
`s3:ListBucket` on the bucket and prefix. ltx-vfs relies on conditional writes
(`If-Match` and `If-None-Match`), which S3 supports.

## One writer at a time

Each `ltx-vfs` invocation takes the branch's writer lease, runs its
statements, and exits. The lease lasts 3 seconds by default, so a second
writer that starts while another holds the lease fails with `not_leader` or
`conflict`. Run it again a few seconds later. Reads don't need the lease.

## Query from other tools

To keep one process open, or to query from a language that has an HTTP
client, run the server. It uses the same credentials:

```bash
ltx-vfs-server --bucket gs://my-bucket/prefix --db app --port 8080
curl -s localhost:8080/v1/query -d '{"sql": "SELECT * FROM notes"}'
```

The response is `{"columns", "rows", "changes", "txid", "branch"}`. The
[protocol](protocol.md) doc lists the errors and
headers. The server listens on every interface and has no authentication, so
bind it to a private network, or put it behind a proxy that checks callers.

## Troubleshoot

A `403` from the store means the account lacks one of the permissions above.
A `not_leader` error means another process holds the lease. To check that the
credentials and the bucket path work, run a query:

```bash
ltx-vfs --bucket gs://my-bucket/prefix --db app sql "SELECT 1"
```
