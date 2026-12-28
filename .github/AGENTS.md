# Agent guide: GitHub Actions and CI

Read this guide when working on workflows, CI scripts, cache budgets, discovery helpers, GitHub Pages publishing, or automated dependency updates under `.github/`.

## Workflows

| Workflow | Trigger | Purpose |
|---|---|---|
| `deploy.yml` | push to `main` | Publishes all browser apps and `/posts/` to GitHub Pages, prunes orphaned apps and closed-PR previews, and regenerates the root index |
| `deploy-workers.yml` | push to `main`, manual | Deploys changed Cloudflare Workers (`wrangler.toml`) using the pinned Wrangler version in `.github/wrangler/package.json` and secrets `CLOUDFLARE_API_TOKEN` and `CLOUDFLARE_ACCOUNT_ID`. Manual runs redeploy all Workers. Self-provisions KV namespaces, R2 buckets, remote D1 migrations, `VAPID_PRIVATE_KEY` (`examples/genvapid.rs`), and `JWT_SECRET` (`examples/gensecret.rs`) |
| `deploy-gcp.yml` | push to `main`, PR touching deploy scripts or `gcp-deploy.json`, manual | Plans on PRs and applies on `main` for GCP stacks with `gcp-deploy.json` (`cloudrun-sqlite`, `stream-boids`, `wehadababyitsaboy`) using GitHub OIDC and Workload Identity Federation |
| `preview.yml` | PR opened or synced | Deploys changed browser apps, posts catalog, or home-page index under `/preview/pr-<N>/` and comments the preview URL; no-ops otherwise |
| `cleanup.yml` | PR closed, manual | Removes closed-PR preview directories from `gh-pages` (reconciles all open PRs) and refreshes the root index |
| `test.yml` | push to `main`, PR | Runs `discover`, checks for tracked binaries and `AGENTS.md` size, tests only changed ecosystems, and fans results into the required `test` job |
| `mcu-lab-publish.yml` | push to `main` touching `mcu-lab/**`, manual | Cross-builds `xiao-esp32c3` (RISC-V) and `epd-maze` (Xtensa ESP32) profiling firmware and pushes `.bin` and `.elf.gz` to GHCR tagged by 40-char commit SHA |
| `apko-frontend-publish.yml` | push to `main` touching `apko-frontend/**`, manual | Tests `apko-frontend`, builds multi-arch with `ko`, pushes to GHCR, and Cosign-signs the digest |
| `ios.yml` | push to `main` | Ships changed iOS apps to TestFlight when signing secrets are present |
| `macos.yml` | push to `main` | Ships notarized Sparkle updates for changed macOS apps when signing secrets are present |
| `ios-bootstrap-label.yml` | PR | Labels PRs that need signing re-bootstrap with `needs-ios-bootstrap` |
| `ios-bootstrap-on-merge.yml` | PR closed (merged) | Re-runs `signing_bootstrap` immediately when a merged PR carries `needs-ios-bootstrap` |
| `ios-signing-bootstrap.yml` | manual, reusable | Creates and stores iOS signing certs and profiles in the `match` repo |
| `deps.yaml` | daily 00:00 UTC, manual | Upgrades dependencies for browser, Go, Rust, Wrangler, and ESP32 host toolchains; auto-merges green updates or leaves a review PR on failure |
| `nypd-choppers-scrape.yml` | hourly, manual | App-specific: merges NYPD helicopter ADS-B traces into `gh-pages` under `nypd-choppers/data/` |
| `nyt-crossword-scrape.yml` | daily 01:17 UTC, manual | App-specific: writes NYT crossword stats into `gh-pages` under `nyt-crossword/data/stats.json` using `NYT_COOKIE` |
| `its-not-jaws.yml` | PR touching `its-not-jaws/**`, manual | App-specific: unit-tests harness and runs a live Cursor SDK game when `CURSOR_API_KEY` is set |
| `nethack-agent.yml` | PR touching `nethack-agent/**`, manual | App-specific: unit-tests harness, runs live NetHack play with `CURSOR_API_KEY`, and publishes `notebook/` to `automation/nethack-notes` |
| `update-litestream.yml` | daily 00:30 UTC, manual | Pulls upstream Litestream with `git subtree merge --squash` (`.github/scripts/update-litestream.sh`); runs `go mod tidy` on dependents and auto-merges clean runs |
| `chrome-extension.yml` | push to `main`, PR touching `chrome-extension/**`, manual | App-specific: tests extension, uploads `chrome-extension.zip`, and publishes to Chrome Web Store on `main` when secrets are set |
| `c3-boot.yml` | push to `main`, PR touching `c3-boot/**`, manual | App-specific: builds RISC-V crates, checks pinned bootloader digest, tests `fakestore`, runs QEMU scenarios, and fuzzes parsers |
| `c3-release.yml` | push to `main`, PR touching `c3-boot/**`, manual | App-specific: packages Sigstore TUF metadata, signs demo image in an isolated `id-token: write` job, and verifies in QEMU |
| `c3-trust-root.yml` | weekly Mondays 06:17 UTC, manual | App-specific: checks `sigstore/root-signing` and opens a non-auto-merged PR on changes |
| `c3-boot-proofs.yml` | push to `main`, PR touching `c3-boot-proofs/**` or `c3-boot/verify/**`, manual | App-specific: builds Lean proofs, runs `leanchecker`, audits axioms, diffs spec/decode/TUF vectors, runs RV32IMC and boot lockstep with QEMU, and checks generated proof files |

## GitHub Pages publishing and URLs

Deploy workflows copy browser app directories as-is without running `npm install` or a build step. Symlinks such as `whbiab.js` are dereferenced with `cp -rL`.

- `.github/scripts/render-index.py` generates the production home page from `.github/pages/index.html.tmpl`, listing deployed browser apps, Cloudflare Workers (discovered from `wrangler.toml`), and active PR previews (`preview/pr-<N>/preview.json`).
- `.github/scripts/build-blog.py` publishes `/posts/` and `/posts/feed.xml` from `posts/<stub>.md`.
- Because Pages publishes with `keep_files: true`, `deploy.yml` runs `.github/scripts/prune-orphaned-apps.sh` and `.github/scripts/prune-orphaned-previews.sh` before regenerating the root index. `cleanup.yml` also prunes closed previews.
- `preview.yml` skips deployment and PR comments when a PR changes no browser app, posts-catalog file, or home-page index file. It renders the production home page using the PR base branch's template so unmerged template edits do not go live.

### Production URLs

- Site root: `https://<owner>.github.io/<repo>/`
- Browser app: `https://<owner>.github.io/<repo>/<app-name>/`
- Posts and RSS: `https://<owner>.github.io/<repo>/posts/` and `/posts/feed.xml`
- Cloudflare Worker: `https://<wrangler-name>.imjasonh.workers.dev`

### PR preview URLs

- Preview root: `https://<owner>.github.io/<repo>/preview/pr-<N>/`
- App preview: `https://<owner>.github.io/<repo>/preview/pr-<N>/<app-name>/`
- Posts preview: `https://<owner>.github.io/<repo>/preview/pr-<N>/posts/`

## Testing (`test.yml`)

`discover` runs `.github/scripts/discover-changed-apps.sh`, `.github/scripts/check-no-binaries.sh`, and `.github/scripts/check-agent-docs.sh`. Each ecosystem runs on its own runner only when changed. The final `test` job depends on every job and is the single required branch-protection check. Add any new job in `test.yml` to `test.needs`.

| Ecosystem | Selected when | CI checks |
|---|---|---|
| Browser | `index.html` and `package.json` with a `test` script | `npm ci`, `npm test`, `npm run test:e2e` (if defined), plus `check-whbiab-web.sh` |
| Go | `go.mod` (or `wehadababyitsaboy/go/go.mod`, or a module replacing a changed local module) | `check-gofmt.sh`, `go build ./...`, `go test -race ./...` (`-tags=vfs` for `cloudrun-sqlite` and root `litestream`; `-timeout 30m` for `pasta` and `node-image`) |
| kind e2e | `git-k8s`, `kube`, `sshapp`, or `ci-substrate` (`test-kind-e2e.sh --list`) | Matrix job running each module's kind e2e suite |
| Rust | `Cargo.toml` (excluding ESP32 crates with `[target.xtensa-*-espidf]` in `.cargo/config.toml`) | `cargo fmt --check`, `cargo clippy --locked --all-targets -D warnings`, `cargo test --locked`; Workers also run wasm clippy, release wasm build, and `check-worker-deploy-build.sh`; MSRV check when `rust-version` is set without `rust-toolchain.toml`; `scripts/ci.sh` if present |
| uatu | `<app>/uatu/Cargo.toml`, `uatu/go` dep, `../uatu/rust` dep, or changes under `uatu/` or `uatu-cf/` | `test-uatu-app.sh` (uploads replay recipes on failure) |
| ESP32 | `[target.xtensa-*-espidf]` in `.cargo/config.toml` | `test-esp32-host.sh` and Xtensa firmware cross-build in parallel |
| nescript | Changes under `nescript/` | Benches, ROM reproducibility, `nescript verify`, jsnes frame and audio goldens, README GIF check, and Mesen2 `.dbg` probe |
| iOS | `project.yml` with `platform: iOS` | `ios-ci.sh test` on `xcode-27` runner |
| macOS | `project.yml` with `platform: macOS` | `macos-ci.sh test` on `macos-latest` runner |
| pasta | `pasta/`, `.pasta/`, or any lintable source extension (`discover-pasta.sh`) | `go build ./pasta/cmd/pasta`, `pasta test .pasta`, `pasta -fail-on=warning ./...` |
| posts / index / scripts / lean | Matching paths in `discover-changed-apps.sh` | Unit tests for blog, site index, `.github/scripts/*_test.sh`, and `mcu-lab/proofs` |

### Local discovery and script tests

Run discovery helpers locally to check what CI selects:

```bash
# List every app of one type
bash .github/scripts/discover-testable-apps.sh --all
bash .github/scripts/discover-go-modules.sh --all
bash .github/scripts/discover-rust-apps.sh --all
bash .github/scripts/discover-uatu-apps.sh --all
bash .github/scripts/discover-ios-apps.sh --all
bash .github/scripts/discover-macos-apps.sh --all
bash .github/scripts/discover-esp32-apps.sh --all
bash .github/scripts/discover-nescript.sh --all
bash .github/scripts/discover-pasta.sh --all
bash .github/scripts/discover-blog.sh --all
bash .github/scripts/discover-index.sh --all

# Check what a diff selects
git diff --name-only origin/main...HEAD | bash .github/scripts/discover-rust-apps.sh --from-changes
```

Run script tests when editing CI helpers:

```bash
bash .github/scripts/cache-scripts_test.sh
bash .github/scripts/check-no-binaries_test.sh
bash .github/scripts/check-agent-docs_test.sh
bash .github/scripts/check-whbiab-web_test.sh
python3 .github/scripts/render-index_test.py
python3 .github/scripts/build-blog_test.py
```

## Cache sizing rules

GitHub-hosted runners provide about 14 GB of free disk, and `actions/cache` holds both the compressed archive and extracted files during restore. Every saved cache in this repo must be bounded on disk:

1. **Key by commit SHA and restore by prefix.** Only pushes to `main` save caches, and two jobs never save the same cache family.
2. **Prune or trim before saving.** Remove stale lockfile entries (`prune-cargo-cache.sh`), LRU-trim by mtime (`trim-go-build-cache.sh`), or keep only touched entries (`trim-pasta-cache.sh`).
3. **Gate saves with `.github/actions/save-cache`.** It runs `check-cache-size.sh`, saves if under budget, and runs `delete-superseded-caches.sh` (requiring `actions: write`). Over-budget caches are deleted rather than saved so the next `main` run starts clean.
4. **Current budgets:** Go build cache 3 GiB (module cache is not cached), browser npm `_cacache` 1.5 GiB, Wrangler npm `_cacache` 512 MiB (`_npx` is not cached), `worker-build` tools 256 MiB, shared Rust deps 6 GiB, per-app uatu Cargo cache 2 GiB, ESP32 host 2 GiB / firmware 4 GiB (`.embuild/` is not cached), nescript Cargo 1 GiB, pasta cache 256 MiB (keyed by pasta source hash).

## Dependency updates (`deps.yaml`)

`deps.yaml` runs `update-go-dependencies.sh`, `update-js-dependencies.sh`, and `update-rust-dependencies.sh` in parallel:

- **Browser:** `npx npm-check-updates --upgrade`, `npm install`, `npm run vendor` (if defined), then tests.
- **Go:** updates `go` version line if older, then `go get -u ./...` (or `scripts/update-deps.sh` if present; skips `litestream`, which `update-litestream.yml` updates), then `gofmt`, build, and `go test -race ./...`.
- **Rust and Wrangler:** bumps `.github/wrangler/package.json` first, raises `rust-toolchain.toml` to newest stable, runs `cargo update` (skips `c3-boot`, which is pinned for proofs), then clippy, tests, and Worker dry-run checks.
- **ESP32:** raises host `rust-toolchain.toml` and runs `test-esp32-host.sh` (no `cargo update`).

Publishing is all-or-nothing through `manage-dependency-update.sh` on branch `automation/dependency-updates` using the `dependency-updates` Octo STS GitHub App token (`.github/chainguard/dependency-updates.sts.yaml`), because `GITHUB_TOKEN` PRs do not trigger Actions checks. Passing runs enable auto-merge; failing runs open or update the PR without auto-merge and fail the workflow.
