# ltx-vfs browser example

A page that opens an ltx-vfs database in an S3-compatible bucket and runs SQL
against it from the browser, with the `browser` feature's `Database` class.
It isn't deployed anywhere.

## Build

From `ltx-vfs/`, build the Wasm module and generate its JavaScript bindings
with the `wasm-bindgen-cli` version that matches `Cargo.lock`:

```bash
cargo build --release --target wasm32-unknown-unknown --no-default-features --features browser --lib
wasm-bindgen --target web --out-dir examples/browser/pkg \
  "${CARGO_TARGET_DIR:-target}/wasm32-unknown-unknown/release/ltx_vfs.wasm"
```

## Run against a local bucket

1.  Start an S3-compatible server that supports conditional writes, such as
    MinIO, and create a bucket named `ltx`:

    ```bash
    docker run --rm -p 9000:9000 -e MINIO_ROOT_USER=ltx -e MINIO_ROOT_PASSWORD=ltx-secret \
      quay.io/minio/minio server /data
    mc alias set local http://localhost:9000 ltx ltx-secret
    mc mb local/ltx
    ```

1.  The page sends requests unsigned, so let anonymous clients read and write
    the bucket. Do this only on a local server.

    ```bash
    mc anonymous set public local/ltx
    ```

1.  Serve this directory from `localhost`, which browsers treat as a secure
    context, as OPFS and Web Locks require:

    ```bash
    python3 -m http.server --directory examples/browser 8000
    ```

1.  Open `http://localhost:8000`, select **Open**, and then select **Run**.
    Open a second tab and run a write in each: the tabs take turns on the
    branch's Web Lock.

A bucket on another origin must allow the page's origin in its CORS rules,
allow the `Content-Type`, `Range`, `If-Match`, and `If-None-Match` request
headers and any header your `sign` function adds, and expose the `ETag`
response header. To sign requests, pass `Database.open` a `sign` function
that returns a presigned URL from a server you trust.
