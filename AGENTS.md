# Agent guide: playground

This repository is a **multi-app playground**. Each top-level directory can be a
browser app on GitHub Pages, a Go CLI, a Rust app (for example a Cloudflare
Worker), an iOS app on TestFlight, or a macOS app signed with Developer ID and
shipped through Sparkle. There is no shared build step at the repo root.

## Repository layout

```
playground/
├── AGENTS.md              ← you are here
├── README.md
├── .github/
│   ├── pages/             # shared HTML template for app index pages
│   ├── scripts/           # CI helpers: app discovery + index-page rendering
│   └── workflows/         # deploy, preview, test, cleanup, dependency updates
├── artillery/             # touch-first turn-based artillery duel (JS + Node tests)
├── app-attest/            # Rust Cloudflare Worker: App Attest handshake + assertions (not a Pages app)
├── apko-frontend/         # Go: BuildKit frontend that builds apko YAML (ko image; not a Pages app)
├── bun-image/             # bun compile + crane image (shell; not a Pages app)
├── c3-boot/               # Rust: ESP32-C3 OTA verifier built for machine-code proofs (see docs/esp32c3-verified-ota-plan.md)
├── c3-boot-proofs/        # Lean: c3-boot's specification and boot-safety proofs (not an app)
├── cloudrun-sqlite/       # Go: SQLite on a Litestream replica for Cloud Run (VFS, Terraform, Cloud Run simulator)
├── gcp/                   # shared GitHub Workload Identity pool for Cloud Run deploys and Chrome Web Store publishing (not an app)
├── cold-climb/            # touch-first two-handle arcade game (JS + Node tests)
├── droneski/              # FPV drone filming a downhill skier (JS + three.js + Node tests)
├── chrome-ai/             # chat with Chrome's built-in on-device model (Prompt API; JS + Node tests)
├── chrome-extension/      # Chrome extension (not a Pages app)
├── ci-substrate/          # Go: multi-tenant Bazel RBE CAS + node-local verified cache on KinD (ko apply; kind e2e)
├── esp-flash/             # Web Serial / WebUSB ESP32 flasher (inkbot GHCR + local .bin)
├── kubescheduler-the-game/ # Kubernetes scheduler + cluster-operator game (JS + Node tests)
├── cors-proxy/            # Rust Cloudflare Worker: SSRF-hardened CORS proxy (not a Pages app)
├── cors-proxy-demo/       # static browser front-end for the cors-proxy Worker
├── git/                   # in-browser read-only git client (JS + Jest + Playwright)
├── git-fuse/              # Rust CLI: read-only FUSE adapter for git-server (not a Pages app)
├── git-server/            # Rust Cloudflare Worker: git smart-HTTP server on R2/DO (not a Pages app)
├── git-k8s/               # Go: kube controllers that mirror git repositories, run checks, and land branches
├── life-lab/              # browser front-end for life-stl (wasm + three.js + Node tests)
├── marptalk/              # present narrated Marp decks with browser TTS and subtitles (vendored Marp Core + Node tests)
├── math-cards/            # math flash cards for kids (+, −, × ÷): swipe or click the right answer (JS + Node tests)
├── its-not-jaws/          # Cursor SDK harness: knower/guesser secret-guessing game
├── nes-player/            # play NEScript example ROMs from main, or a local .nes, with jsnes
├── nethack-agent/         # Cursor SDK harness: learn a terminal game from the screen and its own notes
├── life-qr/               # OpenSCAD Life sculpture with a QR-code roof (parametric)
├── printcheck/            # Python: repair and printability checks for STL meshes, plus a random-draw sweep harness (not an app)
├── life-scad/             # OpenSCAD Life sculpture + reverse-history Python tool
├── life-stl/              # Rust CLI: Game of Life → printable STL (Z = time)
├── liquid/                # Go TUI: particle liquid you push and pull with the mouse
├── litestream/            # Go: fork of benbjohnson/litestream (git subtree + patches; see PATCHES.md)
├── ltx-vfs/               # Rust crate, CLI, and loadable SQLite extension: object-storage VFS with CoW branching and online schema promotion (not a Pages app)
├── mapvelopes/            # Rust Cloudflare Worker: envelope PDFs with a route map
├── tank-commander/        # Rust CLI: Tank Commander balance/fun simulator (skirmish/platoon/combined)
├── uatu/                  # Rust: deterministic Wasm hypervisor + explorer; harnesses in <app>/uatu/, Go SDK in uatu/go/, Rust SDK in uatu/rust/
├── uatu-cf/               # Rust library: simulated R2, KV, and Durable Object faults for uatu harnesses
├── uatu-s3/               # Rust library: simulated S3 bucket with faults, drawn from the uatu Rust SDK in the guest
├── uatu-pg/               # Rust library: deterministic SQLite-backed PostgreSQL v3 simulator for uatu clusters
├── uatu-k8s/              # Go library: deterministic in-memory Kubernetes API server (k8s.io/apiserver) for uatu clusters
├── testtrace/             # Go library: parent OpenTelemetry spans on the running test's span
├── gitdb/                 # Go CLI (Go module + Go tests)
├── gcping/                # browser HTTPS latency to GCS regional endpoints (JS + Node tests)
├── hello/                 # example static app (HTML only)
├── hex-sudoku/            # 16×16 sudoku generator in hex digits 0-9 and A-F (JS + Node tests)
├── image-diff/            # pixel-by-pixel image comparison (JS + Node tests)
├── hello-macos/           # example macOS SwiftUI app (XcodeGen + Sparkle CD)
├── onramp/             # offline Mac can’t-get-online triage (Sparkle CD)
├── roll/                  # menu bar app: click rolls, right-click countdowns and monitor photos (Sparkle CD)
├── esp32-ble/             # Rust/ESP-IDF firmware: BLE GATT LED control
├── mcu-lab/               # Rust/ESP-IDF multi-MCU firmware: shared BLE telemetry, BLE GATT OTA & profiling (xiao-esp32c3 + Waveshare 7.5″ epd-maze)
├── mcu-lab-backend/             # Go: Cloud Run App Attest OTLP collector + ELF/DWARF symbolizer for mcu-lab → Cloud Monitoring & Cloud Trace
├── ios/                   # the single "Playground" iOS app (SwiftUI; TestFlight CD)
├── kanoodle/              # example app with tests (JS + Jest + Playwright)
├── queens/                # generate and play Queens and Two Not Touch puzzles (JS + Node tests)
├── rails/                 # Empire Builder crayon rails web app (Canvas + vendored Wasm + Node tests)
├── rails-server/          # Rust Cloudflare Worker + Wasm engine + 1000-game AI simulator for rails (not a Pages app)
├── read-receipt/          # read pasted Markdown word by word, then share a receipt link (JS + Node tests)
├── kube/                  # Go library: Kubernetes controller runtime on the standard library alone
├── nypd-choppers/         # NYPD helicopter ADS-B tracker (JS + Node tests)
├── nyt-crossword/         # NYT crossword solve times (JS + Node tests + daily scrape)
├── ocidb/                 # Go CLI (Go module + Go tests)
├── laya-web/              # fetch Laya and compile the graph to WebGPU
├── packfile-explorer/     # fetch a git packfile via CORS proxy and explore it (JS + Node tests)
├── palette-swap/          # nearest-color palette swap in Wasm (Go simd experiment)
├── pasta/                 # CUE + tree-sitter multi-language linters/fixers (Go CLI)
├── patches/               # generate and play Patches rectangle-partition puzzles (JS + Node tests)
├── population-rays/       # directional 5° population-slice map (JS + Node tests)
├── posts/                 # human-authored blog posts (posts/<stub>.md; built to /posts/)
├── sshapp/                # GKE Autopilot Wish SSH apps (Go + Terraform + ko_build)
├── stream-boids/          # Go: boids streamed to YouTube Live from a Spot VM (apko + ko + Terraform)
├── sumbreak/              # generate and play Sumbreak number-merge puzzles (JS + Node tests)
├── sundial/               # sundial clock: long shadow follows the sun
├── web-push/              # Rust Cloudflare Worker (Cargo + tests; not a Pages app)
├── web-push-demo/         # static browser front-end for the web-push Worker
├── wehadababyitsaboy/     # Terraform: empty bucket whose usage logs count CLI and web page requests (not an app); go/ is the Go client
├── y/                     # Rust Cloudflare Worker: one-user microblog
└── zip/                   # generate and play Zip path puzzles (JS + Node tests)
```

### Browser apps

A top-level directory is a **browser app** when it contains **`index.html`** at
its root. This is the same rule used by deploy and preview workflows.

| Path | Browser app? | Notes |
|------|--------------|-------|
| `artillery/` | yes | Turn-based artillery duel; JS modules, npm scripts, tests |
| `cold-climb/` | yes | Touch-first arcade game; JS modules, npm scripts, tests |
| `chrome-ai/` | yes | Chat with Chrome's built-in model through the Prompt API; JS modules, vendored marked and DOMPurify, tests |
| `droneski/` | yes | FPV drone / downhill skier game; JS modules, vendored three.js, tests |
| `esp-flash/` | yes | Web Serial / WebUSB ESP32 flasher; JS modules, vendored esptool-js, tests |
| `kubescheduler-the-game/` | yes | Kubernetes scheduler game; JS modules, npm scripts, tests |
| `cors-proxy-demo/` | yes | Static front-end for `cors-proxy`; HTML/JS, no build or tests |
| `git/` | yes | In-browser read-only git client; JS modules, npm scripts, tests |
| `gcping/` | yes | GCS regional 404 latency to every Google Cloud region; JS modules, npm scripts, tests |
| `hello/` | yes | Static HTML; no build or tests |
| `hex-sudoku/` | yes | 16×16 sudoku generator in hex digits; JS modules, npm scripts, tests |
| `chrome-extension/` | no | Chrome extension; no `index.html` |
| `image-diff/` | yes | Pixel-by-pixel image comparison; JS modules, npm scripts, tests |
| `kanoodle/` | yes | Client-side JS modules, npm scripts, tests |
| `queens/` | yes | Queens and Two Not Touch puzzle generator and player; JS modules, npm scripts, tests |
| `rails/` | yes | Empire Builder crayon rails web app; Canvas + vendored Wasm built from `rails-server/`, Node tests |
| `read-receipt/` | yes | Read pasted Markdown word by word and share a receipt link; JS modules, vendored marked and DOMPurify, tests |
| `life-lab/` | yes | Game of Life sculpture lab; vendored wasm built from `life-stl/` |
| `marptalk/` | yes | Narrated Marp deck player; JS modules, vendored Marp Core, tests |
| `math-cards/` | yes | Addition, subtraction, and multiplication/division flash cards for kids; JS modules, npm scripts, tests |
| `nes-player/` | yes | Play NEScript ROMs from `main` or a local `.nes` with jsnes; JS modules, vendored jsnes, tests |
| `nypd-choppers/` | yes | NYPD helicopter tracker; JS modules, npm scripts, tests |
| `nyt-crossword/` | yes | NYT crossword solve times; JS modules, npm scripts, tests |
| `laya-web/` | yes | Fetch Laya and compile to WebGPU; JS modules, npm scripts, tests |
| `packfile-explorer/` | yes | Fetch a git packfile via the CORS proxy and explore objects/deltas; JS modules, npm scripts, tests |
| `palette-swap/` | yes | Nearest-color palette swap in Wasm (scalar, portable simd, archsimd). Vendored wasm from `build-wasm.sh`. Go tests and a Node smoke test |
| `patches/` | yes | Patches rectangle-partition puzzle generator and player; JS modules, npm scripts, tests |
| `population-rays/` | yes | Directional 5° population slices; JS modules, npm scripts, tests |
| `sumbreak/` | yes | Sumbreak number-merge puzzle generator and player; JS modules, npm scripts, tests |
| `sundial/` | yes | Sundial clock; JS modules, npm scripts, tests |
| `web-push-demo/` | yes | Static front-end for `web-push`; HTML/JS, no build or tests |
| `zip/` | yes | Zip path puzzle generator and player; JS modules, npm scripts, tests |
| `ci-substrate/` | no | Go: multi-tenant Bazel RBE CAS + node-local verified cache (ko apply; kind e2e); no `index.html` |
| `gitdb/` | no | Go CLI; no `index.html` |
| `cloudrun-sqlite/` | no | Go server for Cloud Run (Litestream VFS + Terraform); no `index.html` |
| `litestream/` | no | Fork of Litestream (`git subtree`) that `cloudrun-sqlite` builds against; no `index.html` |
| `git-k8s/` | no | Go Kubernetes controllers built on `kube`; no `index.html` |
| `kube/` | no | Go library (Kubernetes controller runtime) and example controllers; no `index.html` |
| `liquid/` | no | Go TUI (Bubble Tea, Lip Gloss, bubblezone); no `index.html` |
| `ocidb/` | no | Go CLI; no `index.html` |
| `pasta/` | no | Go CLI (CUE + tree-sitter linters); no `index.html` |
| `sshapp/` | no | GKE Autopilot Wish SSH apps (Go + Terraform); no `index.html` |
| `stream-boids/` | no | Go: boids streamed to YouTube Live from a Spot VM (Terraform); no `index.html` |
| `testtrace/` | no | Go library (OpenTelemetry test tracing); no `index.html` |
| `app-attest/` | no | Rust Cloudflare Worker; no `index.html` |
| `apko-frontend/` | no | Go BuildKit frontend, built with ko; no `index.html` |
| `web-push/` | no | Rust Cloudflare Worker; no `index.html` |
| `y/` | no | Rust Cloudflare Worker (one-user microblog); no `index.html` |
| `wehadababyitsaboy/` | no | Terraform stack (usage-tracking bucket) with a Go client in `go/`; no `index.html` |
| `cors-proxy/` | no | Rust Cloudflare Worker; no `index.html` |
| `esp32-ble/` | no | Rust/ESP-IDF ESP32 BLE GATT firmware (espup); no `index.html` |
| `mcu-lab/` | no | Rust/ESP-IDF multi-MCU firmware (`xiao-esp32c3` + Waveshare 7.5″ `epd-maze`) with BLE telemetry, BLE GATT OTA & profiling; no `index.html` |
| `mcu-lab-backend/` | no | Go server for Cloud Run (App Attest OTLP collector + ELF/DWARF symbolizer → Cloud Monitoring & Cloud Trace + Terraform); no `index.html` |
| `git-server/` | no | Rust Cloudflare Worker; no `index.html` |
| `git-fuse/` | no | Rust CLI (FUSE); no `index.html` |
| `life-stl/` | no | Rust CLI (STL generator); no `index.html` |
| `ltx-vfs/` | no | Rust crate, CLI, and loadable SQLite extension: object-storage VFS with CoW branching and online schema promotion; no `index.html` |
| `tank-commander/` | no | Rust CLI (Tank Commander balance/fun simulator); no `index.html` |
| `uatu/` | no | Rust CLI and library (deterministic Wasm hypervisor and explorer); no `index.html` |
| `uatu-cf/` | no | Rust library (Cloudflare models for uatu harnesses); no `index.html` |
| `uatu-s3/` | no | Rust library (S3 model for tests that use the uatu Rust SDK); no `index.html` |
| `uatu-pg/` | no | Rust library (PostgreSQL v3 simulator for uatu clusters); no `index.html` |
| `uatu-k8s/` | no | Go library (deterministic in-memory Kubernetes API server for uatu clusters); no `index.html` |
| `mapvelopes/` | no | Rust Cloudflare Worker; no `index.html` |
| `rails-server/` | no | Rust Cloudflare Worker (Durable Object) + Wasm engine + AI simulator for `rails/`; no `index.html` |
| `its-not-jaws/` | no | Cursor SDK knower/guesser guessing harness; no `index.html` |
| `nethack-agent/` | no | Cursor SDK terminal-game harness; no `index.html` |
| `bun-image/` | no | bun compile + crane image (shell); no `index.html` |
| `c3-boot/` | no | Rust workspace: ESP32-C3 OTA verifier; no `index.html` |
| `c3-boot-proofs/` | no | Lean project: c3-boot's specification and proofs; no `index.html` |
| `life-scad/` | no | OpenSCAD + Python reverse-history tool; no `index.html` |
| `life-qr/` | no | OpenSCAD Life+QR sculpture; no `index.html` |
| `printcheck/` | no | Python library and CLI for STL repair and FDM checks; no `index.html` |
| `ios/` | no | The single "Playground" iOS app (XcodeGen + SwiftUI); no `index.html` |
| `hello-macos/` | no | Example macOS app (XcodeGen + SwiftUI); no `index.html` |
| `onramp/` | no | Offline Mac network triage / can’t-get-online playbooks (XcodeGen + SwiftUI + Sparkle); no `index.html` |
| `roll/` | no | Menu bar app: click rolls, right-click countdowns and monitor photos (XcodeGen + Sparkle); no `index.html` |
| `posts/` | no | Human-authored blog posts (`posts/<stub>.md`); built to `/posts/` at deploy time; no `index.html` |
| `.github/` | no | Infrastructure only |
| `README.md` | no | Not a directory |

### Go apps

A top-level directory is a **Go app** when it contains **`go.mod`** at its root.
Go apps are command-line tools, not browser apps: do not add `index.html` to a
Go app. They are built and tested by CI but are not copied to GitHub Pages and
do not receive PR preview deployments.

Each Go app is an isolated module. Keep its Go sources, tests, `go.mod`, and
`go.sum` inside its own top-level directory; do not add a repo-root Go module or
`go.work` file. A Go app can import a library module from this repository, such
as `kube`, with a `replace` directive to the library's directory
(`replace github.com/imjasonh/playground/kube => ../kube` in `git-k8s/go.mod`),
so that it builds against the library at head.

A top-level directory that is not a Go app can hold a Go library module in its
`go/` subdirectory. `wehadababyitsaboy/go` is one. CI discovers it by that path
(`wehadababyitsaboy/go`), a change under `go/` selects it, and the Go apps that
replace it with `../wehadababyitsaboy/go` are tested too. Other nested modules,
such as `kube/bench`, stay out of CI.

`litestream/` is a fork of
[benbjohnson/litestream](https://github.com/benbjohnson/litestream), imported
with `git subtree`, plus the patches that `litestream/PATCHES.md` lists. It
keeps upstream's module path, and `cloudrun-sqlite` builds against it with
`replace github.com/benbjohnson/litestream => ../litestream`. Change it only
for patches meant for upstream: one commit per patch, with a `litestream:`
subject, and a row in `PATCHES.md` with that commit's hash. Don't restyle it. pasta skips it; the
`gofmt` check still covers it, which upstream's own `goimports` check already
satisfies. The Go dependency update leaves its `go.mod` at upstream's
versions, and `update-litestream.yml` pulls upstream every night.
`git subtree` finds the last import through merge commits, so pull requests
must keep landing as merge commits.

### Rust apps

A top-level directory is a **Rust app** when it contains **`Cargo.toml`** at its
root. Rust apps (e.g. `web-push`, a Cloudflare Worker) are built, linted, and
tested by CI but are not copied to GitHub Pages and do not receive PR preview
deployments. A Cloudflare Worker app (a Rust app with a `wrangler.toml`) is
instead deployed by `deploy-workers.yml` on pushes to `main` with `wrangler`,
using the repo secrets `CLOUDFLARE_API_TOKEN` and `CLOUDFLARE_ACCOUNT_ID`. A
Rust app may also have a companion browser app that *is* served from Pages —
`web-push` pairs with `web-push-demo`.

Each Rust app is an isolated crate. Keep its sources, tests, `Cargo.toml`, and
`Cargo.lock` inside its own top-level directory; do not add a repo-root crate or
Cargo workspace. Pin the toolchain with a `rust-toolchain.toml` (channel,
components, and any extra targets such as `wasm32-unknown-unknown`) so local
builds and CI agree. Library crates that other projects build, such as
`uatu`, `uatu/rust`, and `uatu-cf`, don't pin one. They declare the oldest
Rust they build with as `rust-version` in `Cargo.toml` instead, so a project
on an older toolchain can use them without an override, and CI checks that
they still build with it.

A top-level directory that is not a Rust app can hold a Rust library crate in
its `rust/` subdirectory. `wehadababyitsaboy/rust` is one. CI discovers it by
that path (`wehadababyitsaboy/rust`), a change under `rust/` selects it, and the
Rust apps that depend on it with a path dependency (`path =
"../wehadababyitsaboy/rust"`) are tested too.

Any top-level directory can also hold a [Uatu](uatu/README.md) harness crate
in its `uatu/` subdirectory. `git-server/uatu` and `rails-server/uatu` are
two. Rust discovery skips them. A Go app writes its uatu tests in Go instead,
with the SDK in `uatu/go` — either directly in the app's module (`liquid`
does) or in a nested `uatu/` Go module (`kube/uatu` does, so `kube/go.mod`
stays free of `k8s.io/*` test dependencies). A Rust app can write them as
`#[test]` functions with the SDK in `uatu/rust` (`life-stl` does). The
`uatu` job in `test.yml` tests each harness, runs each Go app whose `go.mod`
or `uatu/go.mod` requires the Go SDK with
`GOOS=wasip1 GOARCH=wasm go test -exec 'uatu exec'`,
and runs each Rust app with a path dependency on the Rust SDK with
`cargo test --target wasm32-wasip1` and `uatu exec` as the runner. A change
under the app, `uatu/`, or `uatu-cf/` selects it.

### iOS apps

Unlike browser/Go/Rust apps, there is exactly **one** iOS app: the **Playground**
app in **`ios/`** (marker: **`project.yml`**, an
[XcodeGen](https://github.com/yonaskolb/XcodeGen) spec that is the single source
of truth for the Xcode project). This mirrors the way the Pages site is one site
hosting many browser apps: the one TestFlight app hosts many **experiments**
internally. **Do not create additional top-level iOS app directories** — add an
experiment inside `ios/` instead (see "Adding an experiment to the iOS app").
The generated `*.xcodeproj` is git-ignored and regenerated in CI.

The iOS app is **not** a browser app: it has no `index.html`. It is built and
tested on a macOS runner and, on push to `main`, delivered to **TestFlight**; it
is not copied to GitHub Pages and (today) does not receive PR preview installs —
`test.yml` tests it on PRs and on `main`, and `ios.yml` ships it from `main`.

The app owns its `project.yml`, `fastlane/`, and single bundle identifier
(`io.github.imjasonh.playground`); do not add a repo-root Xcode workspace. Do not
commit build artifacts (`*.xcodeproj`, `DerivedData/`, `*.ipa`, `*.xcarchive`)
or any signing material (`*.p8`, `*.p12`, `*.mobileprovision`). TestFlight
delivery requires Apple credentials configured as repo secrets; without them CI
still runs the tests and skips the upload. See
[`docs/ios-testflight-design.md`](docs/ios-testflight-design.md) for the design
and [`docs/ios-testflight-setup.md`](docs/ios-testflight-setup.md) for a
click-by-click Apple-side setup guide. The iOS app is not yet covered by the
daily dependency workflow.

### macOS apps

A top-level directory is a **macOS app** when it contains **`project.yml`**
(XcodeGen) that declares at least one target with **`platform: macOS`**. iOS
apps also use `project.yml` but declare `platform: iOS` — discovery scripts
distinguish the two by that line. Unlike iOS (exactly one Playground host),
**many macOS apps are allowed**, each in its own top-level directory with its
own Bundle ID. Do **not** add macOS apps under `ios/`, and do **not** add
`index.html` (they are not Pages browser apps).

macOS apps are built and tested by `test.yml` on a macOS runner. On push to
`main` with Developer ID / Sparkle secrets present, `macos.yml` notarizes and publishes
a Sparkle appcast (see [`docs/macos-sparkle-design.md`](docs/macos-sparkle-design.md)
and [`docs/macos-sparkle-setup.md`](docs/macos-sparkle-setup.md)); without those
secrets, CI still runs tests and skips the release. Do not commit `*.xcodeproj`,
`DerivedData/`, `*.dmg`, `*.xcarchive`, or signing material.

Hidden top-level directories (names starting with `.`) are ignored by all app
discovery scripts.

## GitHub Actions

| Workflow | Trigger | Purpose |
|----------|---------|---------|
| `deploy.yml` | push to `main` | Publishes all browser apps to GitHub Pages production |
| `deploy-workers.yml` | push to `main`, manual | Deploys changed Cloudflare Worker apps (those with `wrangler.toml`) with the `wrangler` version pinned in `.github/wrangler/package.json`, using the `CLOUDFLARE_API_TOKEN` and `CLOUDFLARE_ACCOUNT_ID` repo secrets; a manual *Run workflow* (`workflow_dispatch`) redeploys all of them. Before deploy it create-or-gets each Worker's KV namespaces (substituting the placeholder ids in `wrangler.toml`), creates any declared R2 buckets that don't exist, and applies remote D1 migrations for declared `[[d1_databases]]`; after deploy it get-or-generates a `VAPID_PRIVATE_KEY` secret for any Worker shipping an `examples/genvapid.rs`, and a `JWT_SECRET` for any Worker shipping an `examples/gensecret.rs` |
| `deploy-gcp.yml` | push to `main`, pull requests that touch the deploy scripts or a `gcp-deploy.json`, manual | Applies GCP stacks that have a `gcp-deploy.json` (`cloudrun-sqlite`, `stream-boids`, and `wehadababyitsaboy`). GitHub OIDC and Workload Identity Federation authenticate `tofu apply`, so the workflow stores no long-lived GCP key. A pull request runs `tofu plan` as a separate plan service account and comments the plan. Apply runs only on `main`. |
| `preview.yml` | pull request opened/sync | When a browser app, the posts catalog, or the Pages home-page index changed: deploys under `/preview/pr-<N>/` and comments the URL; otherwise no-ops |
| `cleanup.yml` | pull request closed, manual | Removes closed-PR preview dirs from `gh-pages` (reconciles all open PRs) and refreshes the root index |
| `test.yml` | push to `main`, pull requests | Tests changed browser, Go, Rust, iOS, and macOS apps and ESP32 firmware, the kind end-to-end tests, nescript's example ROMs, the pasta style check, the posts catalog, and the site index, each in its own job. The `test` job fans in their results and is the required check |
| `mcu-lab-publish.yml` | push to `main` touching `mcu-lab/**` (or this workflow), manual | Cross-builds `xiao-esp32c3` (RISC-V) and `epd-maze` (Xtensa ESP32) profiling firmware and pushes `.bin` + `.elf.gz` to GHCR tagged by 40-char commit SHA |
| `apko-frontend-publish.yml` | push to `main` touching `apko-frontend/**` (or this workflow), manual | Tests `apko-frontend`, builds it with ko for `linux/amd64` and `linux/arm64`, pushes `ghcr.io/<owner>/playground/apko-frontend` tagged with the commit and `latest`, and Cosign-signs the digest. apko configurations name the image in `# syntax=` |
| `ios.yml` | push to `main` | Delivers changed iOS apps to TestFlight when the signing secrets are present. `test.yml` tests them |
| `macos.yml` | push to `main` | Ships notarized Sparkle updates of changed macOS apps when the secrets are present. `test.yml` tests them |
| `ios-bootstrap-label.yml` | pull request | Labels PRs that need signing re-bootstrap with `needs-ios-bootstrap` |
| `ios-bootstrap-on-merge.yml` | pull request closed (merged) | If the PR had `needs-ios-bootstrap`, immediately re-runs signing bootstrap (races `ios.yml`; usually finishes first) |
| `ios-signing-bootstrap.yml` | manual (`workflow_dispatch`) + reusable | Creates & stores signing cert/profile in the `match` repo; also called on labeled merges |
| `deps.yaml` | daily at 00:00 UTC, manual | Updates every testable browser app, Go app, and Rust app, the ESP32 firmware crates' host toolchain, and the Wrangler version that Worker apps deploy with; opens a PR and auto-merges passing updates to `main`, otherwise leaves a PR for review |
| `nypd-choppers-scrape.yml` | hourly, manual | **App-specific:** fetches NYPD helicopter full-day ADS-B traces and merges per-day JSON to `gh-pages` under `nypd-choppers/data/`. Not generalized; shares the `gh-pages-publish` concurrency group with deploy/preview/cleanup |
| `nyt-crossword-scrape.yml` | daily 01:17 UTC, manual | **App-specific:** fetches NYT crossword solve times with the `NYT_COOKIE` secret and writes `nyt-crossword/data/stats.json` on `gh-pages`. Not generalized; shares the `gh-pages-publish` concurrency group with deploy/preview/cleanup |
| `its-not-jaws.yml` | pull requests touching `its-not-jaws/**`, manual | **App-specific:** requires repo secret `CURSOR_API_KEY` (fails if missing), unit-tests the harness, plays one live Cursor Agent SDK game, uploads the result artifact |
| `nethack-agent.yml` | pull requests touching `nethack-agent/**` or the notes publish scripts, manual | **App-specific:** unit-tests the harness on a fake screen (no notebook writes). The play job installs `nethack-console` and runs the Cursor agent against `/usr/games/nethack` with `grok-4.6`. It writes the SDK token cost to the job summary, seeds `nethack-agent/notebook/` from `automation/nethack-notes`, then publishes that directory back to that branch and opens a pull request to `main` (no auto-merge). It does not commit notes onto the triggering pull request. Requires `CURSOR_API_KEY`. Skips play when the head is `automation/nethack-notes` |
| `update-litestream.yml` | daily at 00:30 UTC, manual | Pulls upstream Litestream into the `litestream/` subtree with `git subtree merge --squash` (`.github/scripts/update-litestream.sh`). A clean merge runs `go mod tidy` in each module that replaces Litestream with `../litestream`, then opens a pull request from `automation/litestream-update` with auto-merge, so it lands when CI passes. On conflicts, it commits the merge with the conflict markers, opens the pull request without auto-merge, and fails the run. It leaves the branch alone once someone else pushes to it. Uses the `litestream-update` Octo STS identity. Test the script with `bash .github/scripts/update-litestream_test.sh` |
| `chrome-extension.yml` | pull requests and pushes to `main` touching `chrome-extension/**` or the publish script, manual | **App-specific:** tests the Chrome extension, packs the store zip, and uploads `chrome-extension.zip` as a workflow artifact. The download is the store package. On `main`, uploads that zip to the existing Chrome Web Store item and publishes it when the Chrome Web Store secrets are set. Without those secrets, tests still run and publish is skipped |
| `c3-boot.yml` | push to `main`, pull requests touching `c3-boot/**`, manual | **App-specific:** builds and lints the c3-boot crates for `riscv32imc-unknown-none-elf`, checks the bootloader image's pinned digest (`c3-boot/bootloader/check-digest.sh`), tests `c3-boot/fakestore`, runs `c3-boot/qemu/scenarios.sh` in Espressif's QEMU (release tarball pinned by SHA-256), and fuzzes the parsers for 30 seconds each with cargo-fuzz on a pinned nightly (`c3-boot/fuzz/run.sh`) |
| `c3-release.yml` | push to `main`, pull requests touching `c3-boot/**`, manual | **App-specific:** builds the c3-boot demo image, packages Sigstore's TUF metadata from `c3-boot/testdata/tuf/` and checks it from the root pinned in `c3-boot/release/pinned-root.json` (`c3-boot/release/package-tuf.sh`), signs the image with production Sigstore (Fulcio, Rekor v2, timestamp authority) using the signing config and trusted root pinned in `c3-boot/release/`, and checks the signed slot with the device's code and in QEMU on a bootloader that pins Sigstore's root and the run's identity. Only the sign job has `id-token: write`, and it runs no repository code. Fork pull requests skip signing |
| `c3-trust-root.yml` | weekly Mondays 06:17 UTC, manual | **App-specific:** compares Sigstore's TUF metadata in `c3-boot/testdata/tuf/` and `c3-boot/release/trusted_root.json` and `signing_config.json` with `sigstore/root-signing` (`.github/scripts/update-c3-trust-root.sh`; test with `bash .github/scripts/update-c3-trust-root_test.sh`). On a change, it opens a pull request from `automation/c3-trust-root` that shows the next release's TUF part checked from `c3-boot/release/pinned-root.json` and the keys the device would read. It never merges itself. Uses the `c3-trust-root` Octo STS identity, and leaves the branch alone once someone else pushes to it |
| `c3-boot-proofs.yml` | push to `main`, pull requests touching `c3-boot-proofs/**` or `c3-boot/verify/**`, manual | **App-specific:** builds the Lean project in `c3-boot-proofs/` with `lean-action`, re-checks it with `leanchecker`, audits axioms (only `propext` and `Quot.sound` allowed), diffs `lake exe spec-vectors` against `c3-verify`'s `spec_vectors` example, diffs `lake exe decode-check` against `c3-verify`'s `decode_vectors` example, diffs `lake exe tuf-check` against `c3-ota`'s `tuf_vectors` example (Sigstore's TUF metadata, `trusted_root.json`, and the TUF slot check), and runs the Lean RV32IMC model in lockstep with Espressif's QEMU on 3,000 random instruction sequences (`c3-boot/qemu/rv-lockstep.sh`), compares its decoder with LLVM's on every 16-bit encoding and 200,000 32-bit ones (`c3-boot-proofs/scripts/decode-vs-llvm.py`), boots the bootloader image on the model in lockstep with QEMU, comparing ROM calls and the final flash (`c3-boot/qemu/boot-lockstep.sh`, after building the scenario slots), and checks that `C3BootProofs/Image/Bootloader.lean`, the function bytes the machine-code proofs (such as `crc32_correct`) are about, matches the pinned bootloader image, and that `c3-boot-proofs/scripts/image-facts.py` reproduces the proofs' decode lemmas, code chunks, and straight-line blocks from those bytes, and that `c3-boot-proofs/scripts/gen-loaded.py` reproduces `Loaded`, the statement that memory holds every extracted piece of the image |

Deploy workflows copy browser app directories as-is (they do **not** run
`npm install` or build). Go and Rust app directories are not deployed. Only
commit source files—never commit `node_modules/` or Go/Rust build artifacts.

The production home page (`index.html` at the Pages root) is generated at build
time by `.github/scripts/render-index.py` from the shared template. The header
links to the generated **Posts** catalog (`posts/`). The page lists a
**Browser apps** section (the deployed `index.html` directories) and a separate
**Cloudflare Workers apps** section (directories with `wrangler.toml`). Workers
are not served from Pages, so the renderer discovers them by scanning the repo
source tree (`--source-dir`, defaulting to the checkout it runs from) and links
each to its deployed Worker at
`https://<wrangler-name>.imjasonh.workers.dev` (the top-level `name` in that
app's `wrangler.toml`). Under the browser apps it lists **active PR
previews**: `preview.yml` discovers changed browser apps, posts-catalog
files, and the Pages home-page index first and **skips deploy + PR comment**
when none of those changed (so Go/Rust/iOS/CI-only PRs, whose preview would be
identical to production, stay quiet). If any of those changed, it writes
`preview/pr-<N>/preview.json` and comments the URL. The preview directory is
built from the PR. The production home page is regenerated with the PR base
branch's index template, so an unmerged template change does not go live.
`deploy.yml` also runs
`.github/scripts/build-blog.py` to publish `/posts/` from every `posts/<stub>.md`
file. `deploy.yml`, `preview.yml`, and `cleanup.yml` each
regenerate the root index from the published `gh-pages` tree so the list stays
current as previews come and go. Because the deploy publishes with
`keep_files: true` (to preserve `preview/`), a browser app that is renamed or
removed in the source tree would otherwise linger on `gh-pages` and keep showing
up on the home page. `deploy.yml` therefore runs
`.github/scripts/prune-orphaned-apps.sh` before regenerating the index to delete
published app directories (those with `index.html`, excluding `preview/` and
the generated `posts/` catalog) that
no longer exist as source browser apps. The same `keep_files: true` setting also
preserves `preview/pr-<N>/` directories; `cleanup.yml` removes one on close, but
bulk-closing PRs can drop some `pull_request` closed webhooks, leaving closed
previews listed on the home page. Both `cleanup.yml` and `deploy.yml` therefore
also run `.github/scripts/prune-orphaned-previews.sh`, which deletes every
`preview/pr-<N>/` whose PR is not currently open (and `cleanup.yml` supports
`workflow_dispatch` for a manual reconcile). `discover-browser-apps.sh` reports
which browser apps a change set touched; `render-index_test.py` covers the
renderer (run `python3 .github/scripts/render-index_test.py`),
`discover-index_test.sh` covers when the site-index preview/CI leg runs (run
`bash .github/scripts/discover-index_test.sh`),
`prune-orphaned-apps_test.sh` covers the app pruner (run
`bash .github/scripts/prune-orphaned-apps_test.sh`), and
`prune-orphaned-previews_test.sh` covers the preview pruner (run
`bash .github/scripts/prune-orphaned-previews_test.sh`). The posts catalog
builder is covered by `python3 .github/scripts/build-blog_test.py`.

### Production URLs

- Site root: `https://<owner>.github.io/<repo>/`
- App: `https://<owner>.github.io/<repo>/<app-name>/`
- Posts: `https://<owner>.github.io/<repo>/posts/`
- Posts RSS: `https://<owner>.github.io/<repo>/posts/feed.xml`
- Example: `https://imjasonh.github.io/playground/kanoodle/`
- Worker: `https://<wrangler-name>.imjasonh.workers.dev` (for example
  `https://y.imjasonh.workers.dev`)

### PR preview URLs

- Preview root: `https://<owner>.github.io/<repo>/preview/pr-<N>/`
- App: `https://<owner>.github.io/<repo>/preview/pr-<N>/<app-name>/`
- Posts: `https://<owner>.github.io/<repo>/preview/pr-<N>/posts/`
- Posts RSS: `https://<owner>.github.io/<repo>/preview/pr-<N>/posts/feed.xml`

The preview workflow posts the preview root URL on the PR when the PR
changes a browser app, the posts catalog, or the Pages home-page index (same
condition as writing `preview.json`); other Go/Rust/iOS/CI-only PRs get
neither a deploy nor a comment.

## Testing (`test.yml`)

Every push to `main` and every pull request runs a `discover` job that finds
which apps changed (`.github/scripts/discover-changed-apps.sh`). Then each
ecosystem runs as its own job on its own runner and tests **only the changed
apps of that type**: browser apps, Go, Rust, uatu harnesses and Go and Rust uatu tests, iOS, macOS, ESP32 firmware,
nescript's example ROMs, pasta, the posts catalog, the site index, and the cache and discovery
scripts. A job-level `if` skips an
ecosystem with no changes, so it never starts a runner. On the first push to
`main` (no prior commit), every app is tested. The **pasta** job builds the
`pasta/` CLI, runs `pasta test` over the enrolled `.pasta/` analyzers, and
lints the monorepo with `-fail-on=warning` (see `.github/scripts/test-pasta.sh`).

The last job, `test`, needs every other job and runs even when one fails or is
skipped. It passes when each job passed or was skipped, and fails otherwise.
It is the one check that branch protection requires, so a new job in
`test.yml` must be added to its `needs` list.

The kind end-to-end tests of `git-k8s`, `kube`, `sshapp`, and `ci-substrate`
run in a `kind` matrix job, one runner for each changed module, beside the Go
unit tests (`.github/scripts/test-kind-e2e.sh`; `--list` prints the modules
that have one). The uatu, iOS, macOS, and ESP32 jobs are matrix jobs too, one
runner for each changed app. The Go job runs every changed module's unit
tests, one module after another. The Rust apps share one target directory (`CARGO_TARGET_DIR`),
so apps that depend on the same crates compile them once and the job holds
one copy of the artifacts.

Each job restores the caches it uses from the newest entry that a push to
`main` saved, matching by prefix so that a new lockfile doesn't miss: the
browser job restores npm's package cache, the Go, kind, and pasta jobs
restore Go's build cache, the pasta job also restores pasta's cache, and the
Rust job restores the `worker-build` binary, the Rust dependency artifacts,
and npm's cache of Wrangler. The ESP32 host and firmware jobs and the nescript
job each keep their own Cargo cache for their crate, and the nescript job also
caches its Mesen2 download. Only pushes to `main` save, after the tests, and
two jobs never save the same cache. Only the Go job saves Go's build cache.
The setup that the Go-using jobs share is the `.github/actions/setup-go-cache`
action.

### Cache sizes

A GitHub-hosted runner guarantees about 14 GB of free disk, and
`actions/cache` holds the compressed archive on disk while it extracts.
The peak is the archive plus the extracted files, and Go's cache extracts
to about 2.6 times its archive. A 4.4 GB archive therefore needed about 16 GB
and failed the job that restored it before any step ran. GitHub evicts whole
caches when a repository passes its 10 GB quota, but nothing bounds a single
archive. The tools don't either: Go trims its build cache by age (entries
unused for five days) and never trims the module cache; Cargo trims its
registry by age and never trims `target/`; npm never evicts. A job that
restores the newest archive by prefix, adds to it, and saves the union grows
that archive by every dependency bump until it fills the disk.

A cache that a workflow saves is a function of the current commit and a
size budget, measured on disk:

- Key it with the commit SHA and restore it by prefix. Each save is a new
  entry, so nothing depends on an exact match.
- Bound it before the save. Either remove what the current lockfiles don't
  name (`prune-cargo-cache.sh` does) or trim
  to a budget, least recently used first
  (`trim-go-build-cache.sh` uses the mtime that the go command sets when it
  uses an entry).
- Gate the save on the budget, and delete the entries it replaces. The
  `.github/actions/save-cache` action runs `check-cache-size.sh`, saves,
  and runs `delete-superseded-caches.sh`, which leaves one entry for each
  cache family. A cache over budget isn't saved and its family is deleted,
  so the next run on `main` starts it again from empty. Each step continues
  on error, so a cache problem never fails the job.
- Cache what costs more to compute than to restore. `test.yml` caches
  Go's build cache (3 GiB budget; a cold compile of every module takes about
  3 minutes and a warm one 35 seconds), npm's `_cacache` (1.5 GiB for the
  browser apps, and 512 MiB for Wrangler in the Rust job), the
  `worker-build` binary (256 MiB; it takes 36 seconds to build), and the
  Rust dependency artifacts (6 GiB). Each uatu target keeps its own Cargo cache
  (2 GiB; the harness plus wasmtime/cranelift dependencies). Each ESP32 crate has a host cache
  (2 GiB; inkbot-esp32's crate and tools were 1.2 GB after a prune) and a
  firmware cache (4 GiB, most of it esp-idf-sys's ESP-IDF build tree), and
  nescript has one for its benches and release compiler (1 GiB). The
  firmware prune also keeps what the esp toolchain's standard library
  lockfile names, because `-Z build-std` compiles std into the target
  directory. ESP-IDF itself, which embuild installs in each crate's
  `.embuild/`, isn't cached. A cold compile of one Worker is about
  half a minute, and a warm one recompiles that app's own crate (about a
  second) and reuses the dependencies. The saved `target/` is the dependency
  artifacts only: `prune-cargo-cache.sh` removes the app crates, incremental
  files, and any dependency the current `Cargo.lock` files no longer name,
  and the registry sources go with the artifacts so build scripts stay
  fresh. pasta's cache (256 MiB) holds its per-file results, parse trees,
  and compiled grammars; a lint of this repository runs at 5.8 MB/s with
  an empty cache and 12.0 MB/s with a warm one on 8 cores.
  `trim-pasta-cache.sh` keeps only the entries the run read or wrote, and
  the key names a hash of pasta's sources, because pasta doesn't key its
  results by its own code. It doesn't cache Go's module cache (3 GB that
  `go build` downloads in seconds) or npm's `_npx` directory.

The workflow needs `actions: write` to delete entries. A new cache in
any workflow uses the same pieces. Run
`bash .github/scripts/cache-scripts_test.sh` to test them.

Cloud Agents also check each commit with pasta. When a Cloud Agent VM starts,
`.cursor/environment.json` runs `.cursor/install.sh`, which builds pasta and
installs its pre-commit hook (`pasta -fail-on=warning -quiet -staged`). If the
hook blocks a commit, fix the findings; the pasta leg would fail on them too.
After you change pasta's Go code, rerun `.cursor/install.sh` so the hook uses
your build.

Discovery is by **top-level directory**: a change under `kanoodle/` selects
`kanoodle`, a change under `web-push/` selects `web-push`, and so on. Hidden
directories (names starting with `.`) and changes outside any app directory
(e.g. a lone top-level file) select nothing — so a PR that only edits CI scripts
or the root `README.md` runs no app tests. A Go module whose `go.mod` replaces
another top-level module with a relative path is also selected when that
directory changes, so a change under `kube/` tests `git-k8s` too. A change under
`wehadababyitsaboy/go/` selects that module and every Go app that replaces it.
A change under `uatu/` selects `uatu`, `uatu-cf`, every `<app>/uatu/`
harness, every Go app that requires the SDK in `uatu/go`, and every Rust app
that depends on the SDK in `uatu/rust`, except that a change under `uatu/go/`
selects only those Go apps and a change under `uatu/rust/` only those Rust
apps (and `uatu/rust` itself in the Rust job). A change under `uatu-cf/`
selects `uatu-cf` and every harness, and no SDK app.
`inkbot-esp32/` and `esp32-ble/` have
a `Cargo.toml` but are excluded from Rust discovery because they need the espup
Xtensa toolchain. `discover-esp32-apps.sh` finds them by the
`[target.xtensa-*-espidf]` table in their `.cargo/config.toml`. The ESP32 jobs
run their host lib tests and firmware cross-builds instead. A change to
`test-esp32-host.sh` selects every ESP32 crate, and a change to
`.github/workflows/<crate>-publish.yml` selects that crate. A change under
`nescript/` also runs the nescript job. A change under `.github/wrangler/` (the
pinned Wrangler version) selects every Cloudflare Worker app, and a change to
`test-rust-apps.sh` or `check-worker-deploy-build.sh` selects every Rust app.

| App type | Selected when its dir has | CI runs, per changed app |
|----------|---------------------------|--------------------------|
| Browser | `index.html` **and** `package.json` with a `test` script | `npm ci` → `npm test` → `npm run test:e2e` (if defined; installs Playwright Chromium first) |
| Go | `go.mod` | `gofmt` (`.github/scripts/check-gofmt.sh` fails the Go job when `gofmt` would change a `.go` file outside `vendor` and `testdata`) → `go build ./...` → `go test -race ./...`. `cloudrun-sqlite` builds and tests with `GOFLAGS=-tags=vfs`, and `litestream` runs the packages that upstream's CI unit-tests, with `-tags vfs` for the root package |
| Rust | `Cargo.toml` | `cargo fmt --check` → `cargo clippy --locked --all-targets -D warnings` → `cargo test --locked`; Cloudflare Worker apps (with `wrangler.toml`) also run wasm clippy + a release `wasm32-unknown-unknown` build, then `wrangler deploy --dry-run` with the Wrangler version pinned in `.github/wrangler/package.json` (`.github/scripts/check-worker-deploy-build.sh`, with a decoy `package.json` like wrangler-action creates) so Test covers the deploy artifact path. It fails when that Wrangler doesn't recognize a `wrangler.toml` key. A crate with no `rust-toolchain.toml` that sets `rust-version` also gets `cargo +<rust-version> check --locked --all-targets`. An app with a `scripts/ci.sh` also runs it after the tests, for checks such as builds with other Cargo features or targets. Crates set `[lints.rust] unused = "deny"` so unused methods fail even without clippy. |
| uatu | `<app>/uatu/Cargo.toml`, a `go.mod` that requires `github.com/imjasonh/playground/uatu/go`, or a `Cargo.toml` path dependency on `../uatu/rust` (or any change under `uatu/`, `uatu-cf/`, or `.github/scripts/*uatu*`) via `discover-uatu-apps.sh` | `test-uatu-app.sh`. A harness: `cargo fmt --check` and `cargo clippy --locked` on `guest/` (wasm32) and the harness → `cargo test --locked --release` → `check-determinism` → `explore`. A Go app: build `uatu` → `UATU_SEED=1 GOOS=wasip1 GOARCH=wasm go test -exec 'uatu exec'` on the packages that import the SDK. A Rust SDK app: build `uatu` → `UATU_SEED=1 CARGO_TARGET_WASM32_WASIP1_RUNNER='uatu exec' cargo test --target wasm32-wasip1` on the integration tests that call the SDK. Uploads replay recipes as an artifact on failure |
| pasta | `pasta/` / `.pasta/` / lintable sources (`.go`, `.js`, `.ts`, `.tsx`, `.jsx`, `.rs`, `.swift`, `.sh`, `.yml`, `.yaml`, `.html`, `.css`, `.toml`, `.tf`, `.tfvars`, `.hcl`, …) via `discover-pasta.sh` | `go build ./pasta/cmd/pasta` → `pasta test .pasta` → `pasta -fail-on=warning ./...` |
| posts | any file under `posts/`, or `.github/scripts/build-blog*` / `test-blog.sh` / `discover-blog*` / the blog page templates, via `discover-blog.sh` | `python3 .github/scripts/build-blog_test.py` and `bash .github/scripts/discover-blog_test.sh` |
| site index | `.github/pages/index.html.tmpl`, `render-index.py`, `publish-site-index.sh`, or the index discovery/test scripts, via `discover-index.sh` | `python3 .github/scripts/render-index_test.py` and `bash .github/scripts/discover-index_test.sh` |

Go is the only ecosystem here with a stable, first-class data-race detector (`go test -race`). Rust ThreadSanitizer is still nightly-only and cannot instrument `wasm32-unknown-unknown` Worker tests; JavaScript/Node has no equivalent flag. Those legs stay as they are.

Browser apps without a `test` script (e.g. `hello/`) are never tested. Each Rust
app's toolchain comes from its `rust-toolchain.toml` (defaulting to stable),
which the daily dependency update raises to the newest stable release. A
crate without one that sets `rust-version` builds with stable, and the Rust
job also runs `cargo +<rust-version> check --locked --all-targets` on it. Worker
apps' `[build]` command installs the `worker-build` release that matches the
locked `worker` crate.

**ESP32 firmware has two jobs in `test.yml`.** Stable Linux Cargo cannot
build `xtensa-esp32-espidf`, so the Rust job leaves it out. When a firmware
directory changes, the `ESP32 host` job runs `test-esp32-host.sh`: `cargo fmt`
and Clippy on the library and each crate under `tools/`, then `make test`
(for inkbot-esp32, also a provision dry-run), on the host toolchain that the
crate's `rust-toolchain.toml` pins. In parallel, the `ESP32 firmware` job
installs the esp-rs Xtensa toolchain and runs `make build` (for inkbot-esp32,
both the inkbot and maze images). Signed inkbot OTA images are published by
`inkbot-esp32-publish.yml` on `main` (see [`inkbot-esp32/docs/ota.md`](inkbot-esp32/docs/ota.md)).
`esp32-ble` is USB-flash only.

**The nescript job checks the compiler's output.** The Rust job formats,
lints, and tests `nescript/` like any Rust app. When `nescript/` changes, the
`nescript ROMs` job also runs the compile benches, rebuilds every example and
compares it with the committed ROM, checks that each ROM is loadable iNES,
diffs every example against its jsnes frame and audio golden, rerecords the
README GIFs, and has Mesen2 load a `.dbg` file. It uploads the ROMs it built
as the `nescript-examples` artifact.

**The iOS job runs on a macOS runner** (the `xcode-27` image), and only when
discovery's `ios` list is not empty, so browser/Go/Rust-only PRs never pay for
macOS minutes. It runs `ios-ci.sh test`: XcodeGen → `bundle exec fastlane test`
(unit + UI tests on a Simulator; no signing needed). On push to `main` with
Apple signing secrets present, `ios.yml` runs `ios-ci.sh ship`, which runs
`fastlane beta` to upload to TestFlight, at the same time as `test.yml`. PRs that need refreshed signing assets get a `needs-ios-bootstrap`
label; on merge, a separate workflow re-runs `signing_bootstrap` in parallel
(usually finishing before the build). Run discovery locally with:

```bash
bash .github/scripts/discover-ios-apps.sh --all
git diff --name-only origin/main...HEAD | bash .github/scripts/discover-ios-apps.sh --from-changes
```

**macOS apps use the same pattern:** discovery emits a `macos` list (dirs whose
`project.yml` has `platform: macOS`), and the macOS job runs `macos-ci.sh test`
(XcodeGen → `fastlane test`) on `macos-latest`, one runner for each app. On
`main` with Developer ID / Sparkle secrets, `macos.yml` runs `macos-ci.sh ship`
(`fastlane beta`, then notarize + appcast); without secrets, it skips the
release. Discovery:

```bash
bash .github/scripts/discover-macos-apps.sh --all
git diff --name-only origin/main...HEAD | bash .github/scripts/discover-macos-apps.sh --from-changes
bash .github/scripts/discover-xcodegen-apps_test.sh   # ios vs macos marker tests
```

Run the per-type discovery helpers locally to see what CI would select:

```bash
# Every app of one type
bash .github/scripts/discover-testable-apps.sh --all   # browser
bash .github/scripts/discover-go-modules.sh --all      # Go
bash .github/scripts/discover-rust-apps.sh --all       # Rust
bash .github/scripts/discover-esp32-apps.sh --all      # ESP32 firmware
bash .github/scripts/discover-nescript.sh --all        # nescript ROMs
bash .github/scripts/discover-pasta.sh --all           # pasta style leg
bash .github/scripts/discover-blog.sh --all            # posts catalog
bash .github/scripts/discover-index.sh --all           # Pages home-page index

# Only what a diff touched (what CI uses on a PR)
git diff --name-only origin/main...HEAD | bash .github/scripts/discover-rust-apps.sh --from-changes
git diff --name-only origin/main...HEAD | bash .github/scripts/discover-esp32-apps.sh --from-changes
git diff --name-only origin/main...HEAD | bash .github/scripts/discover-nescript.sh --from-changes
git diff --name-only origin/main...HEAD | bash .github/scripts/discover-pasta.sh --from-changes
git diff --name-only origin/main...HEAD | bash .github/scripts/discover-blog.sh --from-changes
git diff --name-only origin/main...HEAD | bash .github/scripts/discover-index.sh --from-changes
```

## Dependency updates (`deps.yaml`)

A scheduled workflow (daily at 00:00 UTC, or on demand via *Run workflow*) keeps
every app's dependencies fresh. For each app it upgrades dependencies with that
ecosystem's idiomatic tool, then verifies the result with the same checks the
test workflow gates on:

| App type | Upgrade | Verify |
|----------|---------|--------|
| Browser | `npx npm-check-updates --upgrade` → `npm install` → `npm run vendor` (if defined) | `npm test` (+ `npm run test:e2e` if defined) |
| Go | `go mod edit -go=<installed minor>.0` when the `go` line is older, then `go get -u ./...`, except `litestream`, which `update-litestream.yml` updates | `gofmt` → `go build ./...` → `go test -race ./...` |
| Rust | raise `rust-toolchain.toml` to the newest stable release when it's older → `cargo update`, except `c3-boot`, whose build the `c3-boot-proofs` machine-code proofs pin | `cargo clippy -D warnings` → `cargo test`; Worker apps also wasm clippy + a release `wasm32-unknown-unknown` build + `wrangler deploy --dry-run` |
| Wrangler (Worker apps) | `npx npm-check-updates --upgrade` on `.github/wrangler/package.json` | `wrangler deploy --dry-run` for every Worker app, in the Rust leg |
| ESP32 firmware | raise `rust-toolchain.toml` (the host toolchain) to the newest stable release when it's older; no `cargo update`, because the firmware build needs the Xtensa toolchain | `test-esp32-host.sh`: `cargo fmt --check`, host clippy, and `make test`, in the Rust leg. The pull request's `test` check cross-builds the firmware |

Publishing is all-or-nothing, so a green run never lands a half-broken bump:

- **Everything upgraded, built, and tested** → it opens (or updates) a pull
  request on `automation/dependency-updates` with the changed lockfiles/manifests
  (`go.mod`/`go.sum`, `package.json`/`package-lock.json` plus vendored output,
  `Cargo.toml`/`Cargo.lock`, and `.github/wrangler/package.json`), enables
  auto-merge, and lets required status checks merge it into `main`. Direct
  pushes to `main` are blocked by branch protection, so the workflow
  federates an [Octo STS](https://github.com/octo-sts/app)
  GitHub App token (trust policy
  `.github/chainguard/dependency-updates.sts.yaml`) instead of using
  `GITHUB_TOKEN` — App-authored PRs trigger Actions checks; `GITHUB_TOKEN` ones
  do not. When there is nothing to bump, it closes any stale automation PR.
- **Any upgrade, build, or test fails** → it opens (or updates) the same pull
  request with whatever it could change — or an empty commit when nothing did —
  without auto-merge, so a human can finish the upgrade, and the run is marked
  failed.

Each ecosystem's work lives in its own script (`update-go-dependencies.sh`,
`update-js-dependencies.sh`, `update-rust-dependencies.sh`). The three scripts
run in parallel in one checkout and write temporary files into it, so each one
reports only pass or fail. `update-rust-dependencies.sh` bumps the Wrangler
pin before it verifies any app, so every Worker app's deploy check runs with
the new version; a separate leg could race those checks. A Go module with
`scripts/update-deps.sh` runs that script in place of `go get -u ./...`.
pasta's script runs `go get -u`, moves the vendored tree-sitter runtime and
the grammars without a Go module to their newest releases, and rebuilds
`ts-core.wasm.br` when any of them changed. After all three exit,
`manage-dependency-update.sh detect-changes` decides whether there is anything
to publish, from the same paths that the publish step commits.
`manage-dependency-update.sh` also handles the pull request, auto-merge, and
failure reporting. To test change detection, run
`bash .github/scripts/manage-dependency-update_test.sh`. New apps are
discovered automatically — no workflow edits are needed.

## Adding a new browser app

1. Create a **top-level directory** (e.g. `my-app/`).
2. Add **`my-app/index.html`** as the entry point.
3. Keep all assets inside that directory (CSS, JS, images).
4. Optional but recommended for non-trivial apps:
   - Add `my-app/package.json` with `"test"` script
   - Add `my-app/README.md` with run/test instructions
   - Add `my-app/.gitignore` (at minimum `node_modules/`)
5. Record visits: run `bash .github/scripts/check-whbiab-web.sh --fix`. It
   links `wehadababyitsaboy/web/whbiab.js` into the app as a symbolic link and adds
   `<script src="whbiab.js" data-app="my-app"></script>` before `</body>`. If
   the page sets a Content-Security-Policy, allow `https://storage.googleapis.com`
   in `img-src`.
6. Open a PR—preview deploy and CI run automatically.

No workflow edits are required when a new app follows these conventions. The
`test` check fails a browser app that doesn't record visits.

### Minimal static app

```
my-app/
└── index.html
```

Serve locally: `npx serve my-app` or open `index.html` in a browser.

### App with tests (recommended pattern)

Follow `kanoodle/` as a reference:

```
my-app/
├── index.html
├── package.json       # scripts: test, optionally test:e2e, start
├── package-lock.json  # commit lockfile for reproducible CI
├── .gitignore
├── src/               # ES modules or bundled source
├── tests/             # unit tests (e.g. Jest)
└── e2e/               # optional browser tests (e.g. Playwright)
```

Run locally:

```bash
cd my-app
npm install
npm test
npm run test:e2e   # if defined
npm start          # if defined (static server)
```

## Adding a post

A `posts/<stub>.md` file is published to `/posts/<stub>/`. Dates come from git
author history. Local images referenced from the file (relative to `posts/`) are
copied next to the generated HTML; a missing image fails the build. The catalog
also writes `/posts/feed.xml` (RSS 2.0, newest first, full post HTML). The
builder copies `whbiab.js` into `/posts/`, and the page templates load it as
`posts` on the index and `posts-<stub>` on each post, so a new post is tracked
without a tag in the Markdown.

**Agents must not create, edit, or rewrite `posts/<stub>.md` files.** Only a
human author writes those.

To preview the catalog locally:

```bash
python3 .github/scripts/build-blog.py --out /tmp/posts \
  --base-url https://example.github.io/playground/posts
python3 .github/scripts/build-blog_test.py
```

## Adding a new Go app

1. Create a **top-level directory** (for example, `my-tool/`).
2. Initialize an independent module at `my-tool/go.mod`.
3. Keep all Go sources and tests inside that directory.
4. Commit `go.sum` when the module has dependencies.
5. Add `my-tool/README.md` with build, run, and test instructions.
6. Add `my-tool/.gitignore` for local binaries and other generated output.
7. Do **not** add `index.html`; Go apps are not deployed or previewed on
   GitHub Pages.

No workflow edits are required. CI discovers a new Go app from its `go.mod`,
and the daily dependency workflow includes it automatically.

Run locally:

```bash
cd my-tool
bash ../.github/scripts/check-gofmt.sh .
go build ./...
go test ./...
# CI runs that gofmt check, then `go test -race ./...`
# (pasta / node-image also get -timeout 30m)
```

## Deploying to Cloud Run

`deploy-gcp.yml` applies an app's Terraform from `main`. The app opts
in with `gcp-deploy.json` at its root (see `cloudrun-sqlite/`). The module
in `<app>/terraform` needs a GCS backend, a `project_id` variable, and an
`https://` `url` output. The directory name and the Terraform `name` must
match. The workflow installs Go only for an app with a `go.mod`, so a
stack that is only Terraform, such as `wehadababyitsaboy/`, works too.

GitHub identity is one stack, `gcp/terraform`, for the whole project.
It creates the Workload Identity pool and one deploy account and one
plan account. Those accounts can plan and apply every app. An app does
not create a pool or a GitHub account. The pool trusts
`.github/workflows/deploy-gcp.yml` on `main` for apply, and the same
workflow on a pull request for plan, when the job selects the GitHub
environment `gcp`.

Apply `gcp/terraform` locally before the first app. Create a state
bucket in the project and use it for every stack, with prefix `github`
for this stack and the app's directory name for the app. Create the
GitHub environment `gcp` and set `GCP_PROJECT_ID`,
`GCP_WORKLOAD_IDENTITY_PROVIDER`, `GCP_DEPLOY_SERVICE_ACCOUNT`,
`GCP_PLAN_WORKLOAD_IDENTITY_PROVIDER`, `GCP_PLAN_SERVICE_ACCOUNT`, and
`GCP_TF_STATE_BUCKET` from that stack's outputs. A push to `main` that
changes a path in the manifest's `watch` list runs `tofu apply`. A pull
request that selects an app runs `tofu plan` as the plan account and
comments the plan. The plan account can push the image the plan builds.
It cannot apply, and it cannot read replica objects. The deploy account
can create budgets on the project's billing account, and the plan
account can read that account's costs, so the usage-log stack can keep
a $1 monthly budget. The deploy account can also manage Compute Engine
VMs and networks, and create Secret Manager secrets and set who reads
them, for `stream-boids`; neither account holds a role that reads a
secret's value. Re-apply this stack when those roles change.

An app does not create its runtime service account either. Add the
account to `app_service_accounts` in `gcp/terraform`, apply that stack,
and read the account in the app with a `google_service_account` data
source. The deploy account can act as only those accounts. It cannot
create a service account, set IAM on one, or change a custom role, and
it can grant and revoke only the project roles in `app_project_roles`.
If an app needs another project role for its account, add the role
there and re-apply.

The same stack also creates a third Workload Identity provider and
service account, bound to neither the deploy nor the plan account's
attribute, so `chrome-extension.yml` can publish the Chrome extension
over OIDC instead of a stored OAuth refresh token. That account holds
no GCP project roles; see
[`chrome-extension/README.md`](chrome-extension/README.md#authentication)
and [`gcp/README.md`](gcp/README.md).

## Adding a new Rust app

1. Create a **top-level directory** (for example, `my-worker/`).
2. Initialize an independent crate at `my-worker/Cargo.toml` (include
   `[lints.rust] unused = "deny"`) and commit `Cargo.lock`.
3. Keep all Rust sources and tests inside that directory.
4. Add `my-worker/rust-toolchain.toml` pinning the toolchain (and, for a
   Cloudflare Worker, the `wasm32-unknown-unknown` target).
5. Add `my-worker/README.md` and a `my-worker/.gitignore` (at least `target/`).
6. Do **not** add `index.html`; Rust apps are not served from Pages or
   previewed. If you want a UI, add a separate browser app (see `web-push-demo`).
7. For a Cloudflare Worker, add a `wrangler.toml`. `deploy-workers.yml` then
   deploys it on pushes to `main` automatically (no workflow edits needed); it
   relies on the `CLOUDFLARE_API_TOKEN` and `CLOUDFLARE_ACCOUNT_ID` repo secrets.
 The deploy self-provisions Cloudflare-side config: KV namespaces referenced
 with a placeholder id (e.g. `id = "REPLACE_WITH_..."`) are created-or-fetched
 and rewritten to real ids before deploy, R2 buckets named by `[[r2_buckets]]`
  entries are created if absent, D1 databases declared in `[[d1_databases]]`
  have remote migrations applied, and a Worker that ships
 `examples/genvapid.rs` gets a `VAPID_PRIVATE_KEY` secret generated once (only
 if absent, so the key is stable across deploys). A Worker that ships
 `examples/gensecret.rs` gets a `JWT_SECRET` the same way. Every Worker must enable
 Workers Logs (including invocation logs), Workers Traces, and Workers Issues
 in its `wrangler.toml`. The `wrangler_observability` pasta rule enforces this.
 Issues needs Wrangler 4.134.0 or later, so keep the version pinned in
 `.github/wrangler/package.json` at 4.134.0 or later.
 Head sampling is 100% at playground traffic; dial down before serious
 volume.

No workflow edits are required. CI discovers a new Rust app from its
`Cargo.toml`, the deploy workflow discovers a new Worker from its
`wrangler.toml`, and the daily dependency workflow includes it automatically.

Run locally:

```bash
cd my-worker
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
```

## Adding an experiment to the iOS app

There is only one iOS **host** app (`ios/`). Add functionality as an
**experiment** inside it — never as a new top-level iOS directory.

**Contract (host Bundle ID vs keyboard extension, when bootstrap is required):**
[`ios/AGENTS.md`](ios/AGENTS.md).

1. Create `ios/Sources/Experiments/<YourExperiment>/` — **one directory per
   experiment** — with a SwiftUI view. Keep the interesting logic in plain types
   so it can be unit-tested without a simulator; add accessibility identifiers
   to controls so UI tests can drive them.
2. In that folder, add a `*Experiment.swift` that exposes a static
   `experiment: Experiment` (stable unique `id`, title, summary, icon,
   destination). Ids double as UI-test accessibility identifiers.
3. Append that static to `ExperimentCatalog.all` in `ios/Sources/Experiment.swift`.
4. Add tests under `ios/Tests/PlaygroundTests/` (and a UI flow under
   `ios/Tests/PlaygroundUITests/` if useful).

In-app experiments need **no** new Bundle ID and **no** signing bootstrap. A
Custom Keyboard (or other app extension) is different — Apple requires a second
Bundle ID; see `ios/AGENTS.md`. TestFlight delivery needs Apple signing secrets
(`docs/ios-testflight-setup.md`); until then CI tests and skips upload.

Run locally (macOS + Xcode):

```bash
cd ios
brew install xcodegen && bundle install
xcodegen generate
bundle exec fastlane test
```

## Adding a new macOS app

1. Create a **top-level directory** (for example, `my-mac-app/`).
2. Add **`my-mac-app/project.yml`** (XcodeGen) with a target that declares
   **`platform: macOS`** — that line is what distinguishes it from the iOS app
   type (`platform: iOS`).
3. Keep sources, tests, `fastlane/`, and `Gemfile` inside that directory.
4. Add `my-mac-app/README.md` and a `.gitignore` (at least `*.xcodeproj`,
   `DerivedData/`, `*.dmg`).
5. Do **not** add `index.html`; macOS apps are not Pages browser apps.
6. Do **not** put the app under `ios/` — macOS apps are separate top-level apps.

No workflow edits are required for the test path. `test.yml` discovers the app
from `platform: macOS`. Sparkle release on `main` needs Developer ID / notarization
secrets (see [`docs/macos-sparkle-design.md`](docs/macos-sparkle-design.md)).

Run locally (macOS + Xcode):

```bash
cd my-mac-app
brew install xcodegen && bundle install
xcodegen generate
bundle exec fastlane test
```

## Implementation conventions

- **Browser apps are client-side**: they must be static sites suitable for GitHub Pages (no server-side runtime in production).
- **Web usage tracking**: every browser app records each page load with
  [`wehadababyitsaboy/web/whbiab.js`](wehadababyitsaboy/web/README.md), a
  tracking pixel that requests an object in the `wehadababyitsaboy` bucket.
  When you add a browser app, run `bash .github/scripts/check-whbiab-web.sh
  --fix`. Each app's `whbiab.js` is a symbolic link to
  that file, which the deploy and preview workflows copy with `cp -rL`; change
  the one file, never a link. The script sends the app name, the pointer, the color scheme,
  the screen class, and the language, and nothing from the page or the user.
  It sends nothing from localhost, a browser that sets Do Not Track, or a
  browser under automation. A PR preview on the production host is counted,
  with `preview=pr-<N>` on the query. The posts catalog loads it too (see
  "Adding a project post").
- **Prefer plain HTML + JS** for browser apps unless an app already uses a framework; match the style of neighboring code in that app directory.
- **Go apps are independent modules**: each app owns its `go.mod` and `go.sum`; avoid cross-app imports, except of library modules such as `kube`, which an app imports with a `replace` directive.
- **Go logging**: use `log/slog`. `slog.Info`, `slog.Warn`, `slog.Error`,
  and `slog.Debug`, and the `Context` variants, take attributes.
  [`github.com/chainguard-dev/clog`](https://github.com/chainguard-dev/clog)
  is for a logger stored on a `context.Context`: `clog.WithLogger` to
  store it, `clog.FromContext` or the `Context` methods to read it.
  At the start of a request, reconcile, or command, store the shared
  identity (repository, branch, caller) there so later logs in that
  call chain include it. Do not pass a `*slog.Logger` or `*clog.Logger`
  to a function, and do not keep one on a struct. Pass the context
  into the function that logs, and read the logger there with
  `clog.FromContext`. A library that requires `*slog.Logger`, such as
  Litestream's replica client and VFS, gets it at that call from
  `clog.FromContext(ctx).Handler()`. `kube` depends on `clog` and
  reads its logger from the context the same way.
  `clog.Info` and the other package-level calls only reach the default
  logger, so use `slog` there. `clog.Fatal` is the exception: `slog`
  has no equivalent, and `Fatal` logs then exits. Do not call clog's
  printf-style methods
  (`Infof`, `Warnf`, `Errorf`, `Debugf`, `Fatalf`, and the `Contextf`
  variants), and do not wrap `slog.Info(fmt.Sprintf(...))` to get
  one. Pass attributes. Parse a log-level flag with
  `github.com/chainguard-dev/clog/slag`.
  In `main` of a program that runs on GCP (Cloud Run, GKE, Cloud Functions,
  or App Engine), blank-import `github.com/chainguard-dev/clog/gcp/init`.
  That installs the Cloud Logging JSON handler from `LOG_LEVEL` in every
  environment. Do not call `gcp.NewHandler` yourself. `kube.Main` keeps
  that handler. It installs a text handler at `-log-level` only when
  the program did not import `gcp/init`.
  [`pasta/analyzers/go_clog`](pasta/analyzers/go_clog/go_clog.cue)
  flags printf-style calls, package-level clog calls other than
  `Fatal`, `gcp.NewHandler`,
  and a `flag.String` whose name contains `log-level`. Which programs
  run on GCP is not visible to that check.
  [`pasta/analyzers/go_logger_field`](pasta/analyzers/go_logger_field/go_logger_field.cue)
  flags a struct field or function parameter of type `slog.Logger` or
  `clog.Logger`. A function may still build a logger and return it.
  Do not restyle `litestream`. The check skips that module because
  its API takes `*slog.Logger`.
  Do not log with `fmt.Print`, `fmt.Println`, or `fmt.Printf`.
  [`pasta/analyzers/go_fmtprint`](pasta/analyzers/go_fmtprint/go_fmtprint.cue)
  rewrites a single string argument to `slog.Info` and flags every
  other call. Do not satisfy a pasta rule by rewriting a call into a
  form the rule does not match. `fmt.Fprintln(os.Stdout, ...)` is
  `fmt.Println`. Change the code so the rule's recommendation holds,
  or change the rule. A Go example that prints for an `// Output:`
  comment keeps `fmt.Println` and marks that line `pasta:ignore`. A
  function that writes a document takes an `io.Writer` and uses
  `fmt.Fprint` on that writer. The command passes `os.Stdout` once,
  at that call.
- **Go environment variables**: load them with
  [`github.com/sethvargo/go-envconfig`](https://github.com/sethvargo/go-envconfig).
  Put the default in the `env` struct tag, as in `env:"PORT, default=8080"`.
  `envconfig.MustProcess` loads the struct once, before `main`, and panics
  when the environment is invalid. Use `envconfig.Process` when the caller
  needs the error, including a test that sets variables and loads again.
  [`pasta/analyzers/go_envconfig`](pasta/analyzers/go_envconfig/go_envconfig.cue)
  flags `strconv` and `time.ParseDuration` applied to `os.Getenv` or
  `os.LookupEnv`.
- **Go usage tracking**: every Go command-line program that people run by hand
  records its use with
  [`wehadababyitsaboy/go`](wehadababyitsaboy/go/README.md) (package `whbiab`).
  Go CLIs in this repo use [cobra](https://github.com/spf13/cobra). When you
  add a Go CLI or a subcommand, add the module with `go mod edit -require=...
  -replace=...` as that README shows, build the program as a cobra command, and
  run it with `whbiab.Execute(ctx, root)`. `Execute` sends the root command's
  name, the subcommands under it, and the names of the flags the user set. It
  never sends a flag value, a positional argument, a path, or anything else
  from the user. Call `os.Exit` and `log.Fatal` only after `Execute` returns,
  because either one skips the wait. Skip servers, in-cluster controllers, and
  a CLI whose README tells people to run `go install ...@latest`, because `go
  install` rejects a module with a `replace` directive. A test binary sends
  nothing, so tests need no setup.
- **Rust apps are independent crates**: each app owns its `Cargo.toml`, `Cargo.lock`, and `rust-toolchain.toml` (or, for a library that other projects build, a `rust-version`); avoid cross-app imports. Each crate sets `[lints.rust] unused = "deny"` so unused methods, imports, and variables fail `cargo test` / `cargo build` (CI clippy also uses `-D warnings`, which includes rustc `dead_code` and clippy unused-* lints). Do not `#[allow(dead_code)]` to keep dead methods.
- **Rust usage tracking**: every Rust command-line program that people run by
  hand records its use with
  [`wehadababyitsaboy/rust`](wehadababyitsaboy/rust/README.md) (crate
  `whbiab`). Rust CLIs in this repo use clap's derive API. When you add a Rust
  CLI or a subcommand, add the path dependency
  `whbiab = { path = "../wehadababyitsaboy/rust" }` and parse with
  `let (cli, _ping) = whbiab::parse::<Cli>(env!("CARGO_PKG_VERSION"));` in
  place of `Cli::parse()`, as `tank-commander` does. It sends the clap command's
  name, the subcommands, and the names of the flags the user set, never a value
  or a positional argument. Call `ping.wait()` before `std::process::exit`,
  which skips the destructor that waits. Skip Cloudflare Workers, servers, firmware, and a crate
  that also builds for the browser unless the dependency is optional and only
  the CLI feature enables it (`life-stl`). A debug build sends nothing, so tests
  need no setup.
- **There is one iOS host app** (`ios/`, the "Playground" container): add
  features as **experiments** inside it (same Bundle ID, no re-bootstrap). A
  Custom Keyboard or other **app extension** needs a second Bundle ID (Apple
  rule) and a one-time match bootstrap — see [`ios/AGENTS.md`](ios/AGENTS.md).
  Never commit the generated `*.xcodeproj` or signing material.
- **macOS apps are independent top-level apps**: each owns its `project.yml`
  (`platform: macOS`), Bundle ID, and `fastlane/`. Do not nest them under `ios/`.
- **Keep all apps isolated**: do not add repo-root `package.json`, `go.mod`, `go.work`, or Cargo workspace files unless the maintainers explicitly request a monorepo toolchain.
- **Minimize scope**: when fixing or extending one app, avoid unrelated changes in other directories.
- **Comments and documentation**: follow the [Google developer documentation style guide](https://developers.google.com/style). Agents: read [`.cursor/skills/google-developer-style/SKILL.md`](.cursor/skills/google-developer-style/SKILL.md) before writing or editing comments, READMEs, or other docs.
- **Google style guides**: when you write or edit Go, Rust, JavaScript, TypeScript, or another language listed on the [Google style guide index](https://google.github.io/styleguide/), follow that language's guide. Agents: read [`.cursor/skills/google-style/SKILL.md`](.cursor/skills/google-style/SKILL.md) and the language skill it points to. Pasta rules under `pasta/analyzers/` flag the violations that syntax can decide. To keep a line the guide allows as an exception, mark it `pasta:ignore` with the rule name.
- **pstack**: skills from [pstack](https://github.com/cursor/plugins/tree/main/pstack) are vendored under [`.cursor/skills/`](.cursor/skills/) (see [`.cursor/pstack-SOURCE`](.cursor/pstack-SOURCE)) so Cloud Agents load them from the checkout. Use `/poteto-mode` to route work. Refresh from upstream rather than editing the copies.
- **Unslop**: when you write comments, docs, HTML copy, or PR prose, read [`.cursor/skills/unslop/SKILL.md`](.cursor/skills/unslop/SKILL.md) and strip AI tells. Google style still owns headings, code font, inclusive language, and procedures. First person is fine in README ledes and PR descriptions.
- **Taglines**: do not invent taglines or slogans. If existing tagline copy should go, delete it and wait for an explicit replacement.
- **No control helper text**: do not put small secondary / caption / footnote
  prose under a button, toggle, link, or section action that restates what the
  control already says (for example, a gray line under **Build starter list**
  reading "Fills a legal 1000-point list... You can edit after."). The control's
  label is the explanation. This ban covers every UI surface in the repo: iOS,
  macOS, firmware, browser apps, Worker demos, SSH apps, and anything else.
  Still fine: empty states (when there is nothing to show), validation and error
  messages, status lines that report current values, and text-field placeholders.
- **Visual design and typography**: when you design or restyle HTML, CSS, or Pages templates, read [`.cursor/skills/web-typography/SKILL.md`](.cursor/skills/web-typography/SKILL.md) (Wondel's [web-typography](https://skills.wondel.ai/skills/web-typography/) skill).
- **Modern Web Guidance**: when you write or edit HTML, CSS, or client-side JavaScript (browser apps, Worker demos, the Chrome extension's pages), read [`.cursor/skills/modern-web-guidance/SKILL.md`](.cursor/skills/modern-web-guidance/SKILL.md) and search its guides before you write the code. When you work in `chrome-extension/`, also read [`.cursor/skills/chrome-extensions/SKILL.md`](.cursor/skills/chrome-extensions/SKILL.md). Both come from [GoogleChrome/modern-web-guidance](https://github.com/GoogleChrome/modern-web-guidance) (see [`.cursor/modern-web-guidance-SOURCE`](.cursor/modern-web-guidance-SOURCE)); refresh from upstream rather than editing the copies. The CLI's telemetry stays off: the project hook in [`.cursor/hooks.json`](.cursor/hooks.json) exports `DISABLE_TELEMETRY=1` ahead of any Shell command that mentions `modern-web-guidance` (test it with `bash .cursor/hooks/disable-telemetry_test.sh`). Agents that don't run Cursor hooks must set `DISABLE_TELEMETRY=1` themselves. **Browser support:** follow each guide's fallbacks, except in `chrome-extension/` and `chrome-ai/`, which run only in Chrome and need no fallbacks for other browsers.
- **Apple HIG**: when you design, edit, or review iOS / macOS / watchOS UI (`ios/`, `hello-macos/`, `onramp/`, `roll/`), read [`.cursor/skills/apple-hig/SKILL.md`](.cursor/skills/apple-hig/SKILL.md) and consult the linked [Human Interface Guidelines](https://developer.apple.com/design/human-interface-guidelines/) topics.
- **Foundation Models context**: when you add or change on-device Foundation Models chat, tools, `@Generable` types, or compaction in `ios/` (Blather, Live Translate, or a new FM experiment), read [`.cursor/skills/foundation-models-context/SKILL.md`](.cursor/skills/foundation-models-context/SKILL.md) and follow [TN3193](https://developer.apple.com/documentation/technotes/tn3193-managing-the-on-device-foundation-model-s-context-window).
- **Do not commit**: `node_modules/`, secrets, env files, browser/Go/Rust build artifacts (`target/`), `*.xcodeproj`, `*.dmg`, or Playwright/Jest output (`test-results/`, `coverage/`).
- **Do not write `posts/<stub>.md` files.** Those are human-authored
  posts. Agents must not create, edit, or rewrite them. The published
  `/posts/` catalog is generated at deploy time from those files; do not
  commit generated HTML under `posts/`. The `posts/` directory is not a
  browser app.

## Pull requests

- Target branch: **`main`**
- **Always push your branch and open a PR unless the user says otherwise.** When
  a task makes changes to the repository, commit them on a branch off `main`,
  push the branch, and open a pull request directly instead of stopping to ask
  whether to open one.
- **No stacked PRs — branch every PR off `main`.** Each PR must be
  independently mergeable on its own, in any order. Do **not** base one PR's
  branch on another PR's branch (or on any non-`main` branch). Stacking has
  bitten this repo: when the base PR merges first and its branch lingers, a
  later merge of the "stacked" PR lands in that now-stale branch instead of
  `main`, so the work silently never reaches `main` and is easily lost. If two
  changes are related, either keep them in separate `main`-based PRs that don't
  touch the same lines, or combine them into a single PR — never stack.
- **Treat merged PRs as immutable.** Once a PR is merged, don't push more
  commits to its branch, reopen it, or amend it. Make any follow-up change
  (fix, revert, addition) in a **new** PR branched off `main`.
- **Before pushing more commits to an existing PR branch, check that the PR
  is still open.** Humans often merge while an agent is mid-follow-up; pushing
  onto a merged branch confuses agents and leaves commits orphaned off `main`.
  If the PR is already merged (or closed), stop — branch fresh from `main` and
  open a new PR for the remaining work. Check with
  `gh pr view <number> --json state` (or the GitHub UI / PR URL) before
  `git push`.
- **Run a dead-code pass before opening a PR, and on any large change.** Use
  pasta's agent-facing code facts over the directories you touched:
  `pasta facts dead_code --no-tests <dir>` (and `pasta facts unused_symbols
  --no-tests --min-confidence high <dir>` / `pasta facts unused_imports <dir>`),
  or the same tools over the `pasta mcp` stdio server if you're driving it as an
  MCP client. Delete the high-confidence, first-party findings your change left
  behind rather than `#[allow(dead_code)]`-ing or ignoring them. Findings are
  leads, not proofs (binding is by name and arity, not symbol resolution), so
  judge each one: leave loadable C/dlopen entrypoints, don't restyle
  `litestream/`, and skip anything the tool itself tags low-confidence. See
  [`pasta/README.md`](pasta/README.md#code-facts-and-the-mcp-server).
- CI must pass (changed browser apps are tested; changed Go and Rust apps are built and tested).
- Preview deploy provides a live URL when a browser app, the posts catalog, or
  the Pages home-page index changed. Use it to verify browser behavior, especially mobile.
- If the repo uses Linear integration, include `Resolves ABC-123` in the PR body when applicable.

## Current browser apps

| Directory | Type | Tests |
|-----------|------|-------|
| `artillery/` | Turn-based artillery duel with local and AI modes | Node test runner |
| `cold-climb/` | Two-handle ball-climbing arcade game | Node test runner |
| `chrome-ai/` | Chat with the language model built into Chrome (Gemini Nano) through the Prompt API. Streams replies, stops a reply, and shows context window use. Attaches images and audio when the device supports them, and reads text files into the prompt. Saves chats in versioned IndexedDB storage and replays a reopened chat as `initialPrompts`. Compacts a filling chat by having the model summarize older messages into a new session. Renders replies as Markdown with vendored marked and DOMPurify (`npm run vendor`). Needs desktop Chrome that exposes `LanguageModel` | Node test runner (fake `LanguageModel`) |
| `droneski/` | FPV drone filming a procedurally generated downhill skier | Node test runner |
| `esp-flash/` | Flash inkbot/maze (or a local `.bin`) to an ESP32 over Web Serial / WebUSB | Node test runner |
| `kubescheduler-the-game/` | Play the Kubernetes scheduler and cluster operator | Node test runner |
| `cors-proxy-demo/` | Browser playground for the `cors-proxy` Worker (send a request, inspect the CORS response) | none (static) |
| `git/` | In-browser read-only git client (clone, browse, branches, history) | Jest + Playwright |
| `gcping/` | Median HTTPS latency from the browser to Cloud Storage in each Google Cloud region. Spiritual successor to gcping.com | Node test runner |
| `hello/` | Static demo | none |
| `hex-sudoku/` | Generate 16×16 sudoku boards in the hex digits 0-9 and A-F. Easy, medium, and hard levels set the solving techniques a board needs; none needs guessing | Node test runner |
| `image-diff/` | Drop two images and compare them pixel by pixel; different pixels tint red | Node test runner |
| `kanoodle/` | Kanoodle puzzle game (5×11 board, 12 pieces) | Jest + Playwright |
| `queens/` | Generate and play Queens (one queen per row, column, and region) and Two Not Touch (two stars each) on phones. Four levels set the board size and the hardest solving rule a puzzle needs; every puzzle has one solution and needs no guessing. Hints point out wrong marks, then explain the next step. Workers build puzzles off the main thread, and the URL seed shares a puzzle | Node test runner |
| `read-receipt/` | Paste Markdown and read it one word at a time: click or tap anywhere, or press Right Arrow or Space, and held keys don't count. The page keeps the highlighted word near the middle of the screen. After a 5-word burst, steps faster than 400 words a minute are refused, and a doc whose link would pass 32,000 characters is turned away before reading. The last word gives a receipt link that holds the compressed doc, the reading time, and the finish time in its fragment, with a SHA-256 proof over a secret that is public in the source, so the receipt isn't secure. Opening the link checks the proof and the speed limit and shows the times and words a minute in a banner above the doc. Renders with vendored marked and sanitizes with the Sanitizer API, or vendored DOMPurify where `setHTML` is missing (`npm run vendor`) | Node test runner |
| `life-lab/` | Draw Life gen 0, preview the printable Z-stack in 3D, export STL / Bambu 3MF (wasm from `life-stl/`; rebuild via `life-lab/build-wasm.sh`) | Node test runner |
| `marptalk/` | Present a Marp deck with each slide's speaker notes read aloud by browser text-to-speech, one sentence at a time, with subtitles, speed control (0.5× to 2×), and voice choice. Plays three bundled decks or an uploaded `.md`. Renders with Marp Core bundled into `vendor/` without math (`npm run vendor`). `scripts/check.js` checks a deck, and the [marptalk skill](.cursor/skills/marptalk/SKILL.md) tells agents how to write one | Node test runner (fake speech synthesizer and clock) |
| `math-cards/` | Math flash cards for kids at first- and second-grade level. Three modes: addition with sums up to 100, subtraction within 100, and mixed multiplication and division with factors from 1 to 5. Each card shows a problem and two answers; swipe the card toward the right one on a phone, or click it or press the Left or Right arrow key. The wrong answer is a likely mistake (off by one, two, or ten, digits swapped, or the wrong operation). Keeps the selected mode in `localStorage`, and cards answered, the streak, and the best streak for each mode, and celebrates every 10 right in a row. `src/problems.js` registers problem kinds and the modes that deal them | Node test runner |
| `nes-player/` | Play the NEScript games (the ones the README shows, plus SHA-256 and Coin Cavern), fetched from `raw.githubusercontent.com` on `main`, or a dropped `.nes` file, with jsnes. Keyboard, gamepad, and touch controls for two players | Node test runner |
| `nypd-choppers/` | NYPD helicopter daily flight paths, hours, and fuel-cost estimates from ADS-B | Node test runner |
| `nyt-crossword/` | NYT crossword solve times by weekday, and puzzles that were started but not finished | Node test runner |
| `laya-web/` | Fetch Laya and compile the graph to WebGPU | Node test runner |
| `packfile-explorer/` | Fetch a git packfile through the CORS proxy; index objects/deltas in IndexedDB and browse contents | Node test runner |
| `palette-swap/` | Nearest-color palette swap comparing scalar Go, portable simd, and Wasm archsimd | Node smoke test of the vendored Wasm module, plus `go test` |
| `patches/` | Generate and play Patches on phones: divide the grid into non-overlapping rectangles, each matching its clue's shape (square, wide, tall, or any) and area. Three levels set the board size and how many shapes or numbers are omitted; every puzzle has one solution. Hints flag wrong patches first, then highlight the next patch to draw. Workers build puzzles off the main thread, and the URL seed shares a puzzle | Node test runner |
| `population-rays/` | Directional 5° population slices (distance to N people) over Meta/CIESIN HRSL grids | Node test runner |
| `sumbreak/` | Generate and play Sumbreak on phones: merge identical neighboring numbers and wildcards (+ and ×) until one tile remains. Three levels set the board size, tile count, and wildcards; every puzzle is verified solvable. Hints show the next merge, or tell you how many moves to undo from a dead end. Workers build puzzles off the main thread, and the URL seed shares a puzzle | Node test runner |
| `sundial/` | Clock whose long shadow follows the sun; no shadow at night | Node test runner |
| `web-push-demo/` | Browser front-end for `web-push` (subscribe/unsubscribe/notify) | none (static) |
| `zip/` | Generate and play Zip on phones: draw one path through every cell, passing the numbers in order. Three levels set the board size, the walls, and how many numbers a puzzle keeps; every puzzle has one solution. Hints point out a wrong turn, then show the next few cells. Workers build puzzles off the main thread, and the URL seed shares a puzzle | Node test runner |

> **`nypd-choppers` has an intentionally non-standard lifecycle.** Because free
> ADS-B APIs are blocked by CORS and only serve live (current-position) data, it
> relies on the hourly `nypd-choppers-scrape.yml` workflow to fetch full-day
> flight traces and accumulate historical data, which it commits to the
> `gh-pages` branch (never `main`). Do not try to fold this data-collection
> pattern into the shared deploy/test/deps workflows.
>
> **`nyt-crossword` uses the same kind of job.** The NYT puzzle API needs an
> `NYT-S` cookie, so `nyt-crossword-scrape.yml` fetches solve times with the
> `NYT_COOKIE` secret and commits `nyt-crossword/data/stats.json` to `gh-pages`
> (never `main`). It is also not part of the shared deploy/test/deps workflows.

## Current Go apps

| Directory | Type | Tests |
|-----------|------|-------|
| `ci-substrate/` | Multi-tenant Bazel Remote Execution CAS + node-local verified read-through cache (ko apply; demo of multi-tenant isolation and optimized caching on KinD). Optional Agent Substrate actor/egress overlay under `deploy/substrate/`, whose pool scales a burst `WorkerPool` to zero when every actor is suspended | `go test -race ./...`; kind e2e (`CI_SUBSTRATE_KIND_E2E=1`) when `ci-substrate/` changes: `e2e/run-substrate-kind.sh` installs the Substrate release in `go.mod` on a two-node kind cluster and runs the control plane, the dogfood build, and the overlay |
| `gitdb/` | git repository explorer backed by SQLite virtual tables | `go test -race ./...` |
| `apko-frontend/` | BuildKit frontend for apko YAML, built with ko and published as `ghcr.io/imjasonh/playground/apko-frontend` by `apko-frontend-publish.yml`. With `# syntax=ghcr.io/imjasonh/playground/apko-frontend` at the top of an apko file, `docker build` resolves packages with apko's resolver while BuildKit fetches each index and key, and a build step for each package downloads it and checks it against the signed index, so its cache key is the checksum and a `--cache-from` build downloads no packages. A step that runs the same image with no network runs apko's build from those files, and each of apko's layers (origin `layering` included) becomes a BuildKit layer. Supports multi-arch from `archs`, `SOURCE_DATE_EPOCH`, apko lock files (`APKO_LOCK`), keyrings and repositories in the build context, repositories that need credentials (BuildKit's `HTTP_AUTH_HEADER_<host>` and `HTTP_AUTH_TOKEN_<host>` secrets), and `vcs-url` detected from a git checkout; the README lists what it doesn't support | `go test -race ./...` (generates a signed apk repository in memory and runs apko offline; no network or BuildKit) |
| `cloudrun-sqlite/` | HTTP server whose SQLite database lives only in a Litestream replica (Cloud Storage, S3, or a directory), read page by page through the Litestream VFS. It builds against the fork in `litestream/`, because every Litestream release corrupts the database under sustained writes. Writes share transactions and upload before they return; L0 uploads are conditional so overlapping Cloud Run instances can't both publish a transaction. `/stats` and `/metrics` report durable write latency, paged-in and cold VFS page read latency, and object-storage latency, which also go to Cloud Monitoring on Cloud Run. Each click's new count is also broadcast in-process to every browser connected to that instance as a server-sent event. Terraform also deploys a read-only replica as a second service with its own URL: it opens SQLite read-only, its account can only read the bucket, and it refuses POSTs. `cmd/crsim` simulates Cloud Run's instance lifecycle, `cmd/crbench` measures cold starts and runs chaos soaks, and `terraform/` deploys to Cloud Run with a latency dashboard; `dashboard_test.go` checks the dashboard against the metrics the server emits. `deploy-gcp.yml` applies this stack from `main` and comments a Terraform plan on pull requests, once Terraform has created the Workload Identity pool and the state bucket exists | `go test -tags vfs -race ./...` (CGO; Litestream's VFS needs the `vfs` tag; includes a 25-second end-to-end run under the simulator, skipped by `-short`) |
| `litestream/` | Fork of [benbjohnson/litestream](https://github.com/benbjohnson/litestream), imported with `git subtree`. The patches in `PATCHES.md` fix data corruption in the write-enabled VFS and make writes cheaper; `vfs_interleave_test.go` replays each known race deterministically, so keep it passing. Not an app | `go test -race -tags vfs .` and `go test -race ./internal ./abs ./file ./gs ./nats ./s3 ./sftp ./cmd/litestream`. `LITEVFS_INTERLEAVE_SEEDS=N` runs more random VFS schedules |
| `git-k8s/` | Kubernetes controllers built on `kube` (imported at head with `replace ../kube`). The core program keeps a copy of each `GitRepository` on a PersistentVolumeClaim and serves it over smart HTTP as the mirror, which syncs with the external repository. It owns a `GitBranch` for each tracked branch, and lands a branch on its parent by fast-forward, squash, or rebase when the parent's merge policy passes, through a merge queue when the policy lets `base` push. Check programs (`check-base`, `check-gofmt`, `check-risk`, `check-approval`, `check-gotest`, which runs `go test` in a locked-down Pod that it declares with `kube.Own`, and `check-review`, `check-deps`, and `check-conflicts`, which run AI agents in Pods with the `agent` package) fetch from and push to the mirror, and send their results to the core program's results endpoint, so only the core program writes `status.checks`. `git-k8s-deps` pushes Go module updates to `deps/` branches, and `go-cache` gives test Pods a module proxy and a shared build cache. The core program installs the admission policies in `config/policy.yaml` when it starts. git-k8s can also get GitHub tokens from Octo STS, report check runs, and sign commits (see `git-k8s/README.md`) | `go test -race ./...` (uses an in-process smart-HTTP git server); the agent runner's tests are `cd agent/runner && npm ci && npm test`. `GIT_K8S_KIND_E2E=1 go test -count=1 ./e2e/kind/` installs the programs with `generate` in a kind cluster and pushes branches to a git server on the host (needs Docker, kubectl, git, ssh-keygen, and curl; CI runs it when `git-k8s/` or `kube/` changes). The stress harness in `e2e/stress/` measures landing throughput on a kind cluster that its `setup.sh` starts (`go run ./e2e/stress run -scenario clean`; see its `README.md`); CI runs only its unit tests |
| `kube/` | Kubernetes controller runtime: one struct and one `Reconcile` method per controller, generated CRDs with more than one version and conversion webhooks, CRD upgrades that migrate stored objects and refuse changes that lose data, admission webhooks, server-side apply, projection caches that read built-in types as protobuf, replicas that split work with shard Leases, events, an HTTP API whose handlers check callers' service account tokens and trigger reconciles, objects to install when the program starts, and state on a persistent volume. The runtime depends on `clog` for context loggers and otherwise the standard library. go-containerregistry is for the `generate` command (builds, pushes, and writes install YAML with RBAC rules found by type-checking the program); `generate` builds the image's copy of the program with the `kube_nogenerate` tag, which leaves the command and go-containerregistry out. Example controllers and webhooks in `examples/`. Two directories are separate modules that CI doesn't build: the benchmark in `kube/bench/`, which imports `client-go`, and `kube/internal/protobuf/gen/`, which writes `kube/internal/protobuf/schema.txt` from `k8s.io/api` (after changing its `k8s.io/api` version, run `go run . -o ../schema.txt` there). Design and measurements: [`kube/docs/design.md`](kube/docs/design.md) | `go test -race ./...`. End-to-end tests need `kube-apiserver` and `etcd` and skip without `KUBEBUILDER_ASSETS`; CI sets it from `kube/fetch-envtest.sh`. `KUBE_KIND_E2E=1 go test -count=1 ./e2e/kind/` installs the examples with `generate` in a kind cluster with a local registry (needs Docker, kubectl, and curl; CI runs it when `kube/` changes) |
| `liquid/` | Terminal liquid simulation: particles simulated with double density relaxation and drawn with Lip Gloss as half-block pixels or braille dots. bubblezone maps mouse events to the tank and toolbar: drag pushes, right drag pulls, middle drag pours, and Shift, Alt, or Ctrl while moving attracts or disperses | `go test -race ./...` (UI tests drive the model with real bubblezone zones and a fake clock). The uatu job runs `internal/sim` under `uatu exec`, where `TestUatuScript` draws scripts with the uatu Go SDK and checks that particles stay in the tank, under the speed cap, and finite |
| `ocidb/` | OCI registry explorer backed by SQLite virtual tables | `go test -race ./...` |
| `palette-swap/` | Nearest-color palette swap compiled to Wasm, also served as a Pages app. Scalar tests always run. `GOEXPERIMENT=simd` adds the portable mapper | `go test -race ./...` and `npm test` |
| `pasta/` | CUE-described multi-language linters/fixers over tree-sitter ASTs; see [`pasta/AGENTS.md`](pasta/AGENTS.md). Playground style rules are enrolled via `.pasta/examples` → `pasta/analyzers` and gated by the pasta leg of `test.yml` | `go test -race ./...` (incl. e2e shallow-clone smoke); CI also runs `pasta test` + monorepo lint |
| `sshapp/` | Wish SSH apps on GKE Autopilot (shared mux LB; `ssh user@ssh.domain <app>`; includes `hello` + `chess`); Terraform + `ko_build` | `go test -race ./...`; KinD e2e (`SSHAPP_KIND_E2E=1`) when the module changes |
| `stream-boids/` | Renders a flock of boids on the CPU and streams it with a generated soundtrack to YouTube Live through ffmpeg. One boid per viewer up to `BOID_CAP` (10,000), a gold named boid per member who chatted in the last 30 minutes, a viewer HUD, and banners, bells, and pushes for Super Chats and memberships. ffmpeg restarts with backoff and rereads the stream key, and a YouTube stream with Auto-stop off keeps the broadcast up while a preempted Spot VM comes back. Secrets live in Secret Manager with no versions in Terraform. `cmd/fake-youtube` serves a fake YouTube Data API with a control page for running locally. `terraform/` builds an apko base with ffmpeg 9.0 from `apk.cgr.dev/chainguard`, puts the program on it with ko for linux/amd64 and linux/arm64, and runs it on a one-VM Spot managed instance group on Container-Optimized OS, by default an `n4a-highcpu-2` at 1280x720 and 30 fps; `deploy-gcp.yml` applies it. The VM is disabled by default (`running = false`): the stack stays applied with no VM, so re-enabling is a one-line flip to `true` | `go test -race ./...` (`TestStreamsToFile` streams to a file with real ffmpeg against the fake API, and skips without ffmpeg and ffprobe) |
| `testtrace/` | Library that parents OpenTelemetry spans on the span of the Go test that starts them. `Install` wraps the TracerProvider in `TestMain`. Spans started from `t.Context()` pick up that span with no further call. `Hook(t)` names the span after the test | `go test -race ./...` |
| `uatu/go/` | Library (package `uatu`) that lets a Go test draw values (`Intn`, `Bool`, `Pick`, and others) that uatu chooses, records, and shrinks, and report `Always` and `Sometimes` properties. Under `GOOS=wasip1 GOARCH=wasm go test -exec 'uatu exec'` the draws are uatu's choices; under plain `go test` they come from a pseudo-random generator seeded from `UATU_SEED`. `liquid` uses it | `go test -race ./...`; the uatu job runs the apps that use it under uatu |
| `uatu/rust/` | Library (crate `uatu-sdk`, imported as `uatu`) that lets a Rust test draw values (`range`, `bool`, `chance`, `pick`, and others) that uatu chooses, records, and shrinks, and report `always!` and `sometimes` properties. Under `cargo test --target wasm32-wasip1` with `uatu exec` as the runner the draws are uatu's choices, and a panic exits with status 101 so uatu shows it; under plain `cargo test` they come from a pseudo-random generator seeded from `UATU_SEED`. `life-stl` uses it | `cargo test` + clippy; the uatu job runs the apps that use it under uatu |
| `wehadababyitsaboy/go/` | Library (package `whbiab`) that sends one usage ping from a Go CLI to the `wehadababyitsaboy` bucket: `Execute` runs a cobra root command and sends `CLIENT/ARGS?bob=wehadababyitsaboy` for the subcommand and the flag names that ran, then waits for the request. `gitdb`, `ocidb`, `liquid`, and `node-image` use it. It sends no flag value or positional argument, honors `DO_NOT_TRACK=1` and `WHBIAB_DISABLE=1`, and sends nothing from a test binary | `go test -race ./...` (a local server stands in for the bucket) |

## Current Rust apps

| Directory | Type | Tests |
|-----------|------|-------|
| `web-push/` | Web Push backend — Cloudflare Worker (RFC 8030/8188/8291/8292) | `cargo test` + clippy + wasm build |
| `cors-proxy/` | SSRF-hardened CORS proxy — Cloudflare Worker | `cargo test` + clippy + wasm build |
| `inkbot/` | E-ink frame host + Slack `@inkbot` — Cloudflare Worker | `cargo test` + clippy + wasm build |
| `git-server/` | git smart-HTTP server on R2 + Durable Objects — Cloudflare Worker | `cargo test` (incl. real-git integration) + clippy + wasm build |
| `git-fuse/` | read-only FUSE adapter for git-server (mount commits/refs as files) — CLI, not a Worker | `cargo test` (incl. e2e over real FUSE mounts; skips without `/dev/fuse`) + clippy |
| `life-stl/` | Conway's Game of Life → 3D-printable STL (Z = time); self-supporting causality braces (default) or breakaway supports | `cargo test` + clippy; the uatu job runs `tests/uatu.rs` (mesh properties) under uatu |
| `ltx-vfs/` | Object-storage SQLite VFS (`cdylib`, `rlib`, and CLI) over upstream `sqlite3.c`: LTX v2 page segments with CRC64 checksums, 4 KB-aligned `xFetch` / `xUnfetch` Tier 1 S3-FIFO arena and Tier 2 segment cache, ETag CAS writer lease with storage-level epoch fencing, group-commit page coalescing, zero-copy CoW and schema-only branching, and online shadow-table schema promotion (`ltx_deploy_branch`) | `cargo test` + clippy + `wasm32-unknown-unknown` build; the uatu job runs `ltx-vfs/uatu` (multi-node crash, split-brain fencing, bit-flip corruption, and concurrent branch deploy properties) |
| `tank-commander/` | Monte Carlo simulator for [Tank Commander](https://github.com/imjasonh/tank-commander) — skirmish 1v1, platoon 3v3, combined arms (drama + stalemate metrics) | `cargo test` + clippy |
| `uatu/` | Deterministic Wasm hypervisor and coverage-guided explorer. Runs many instances of a guest with fuel limits, a virtual clock, edge coverage, and exact snapshots, and checks `always`, `sometimes`, and `eventually` properties. Guests speak a poll ABI or are WASI commands, with host calls through Asyncify (`uatu.call`); `uatu fuzz` fuzzes any WASI program. Every run records its choices, so failures replay, shrink, and go to a failure database. `uatu exec` runs a `GOOS=wasip1` Go test binary (`go test -exec 'uatu exec'`) or a `wasm32-wasip1` libtest binary (Cargo's runner) many times per test, with draws and properties from the Go SDK in `uatu/go` or the Rust SDK in `uatu/rust`, and shrinks the first failing run. Harnesses live in `<app>/uatu/` (`git-server/uatu` and `rails-server/uatu`) | `cargo test` + clippy (WAT fixtures, including a hand-asyncified guest and a guest that draws through `uatu.draw`) |
| `uatu-cf/` | Library of simulated Cloudflare services for uatu harnesses: an R2 bucket and a KV namespace with fault injection, and Durable Object storage faults | `cargo test` + clippy |
| `uatu-s3/` | Library of a simulated S3 bucket for tests that run under uatu. It answers as S3 does (`412`, `404` for `If-Match` on a missing key, `409 ConditionalRequestConflict`, strongly consistent `ListObjectsV2`, and per-key `DeleteObjects` results) and draws each fault from the uatu Rust SDK inside the guest: transient errors, lost responses, and abandoned or retried writes that land later with their preconditions evaluated at landing | `cargo test` + clippy; the uatu job runs `tests/uatu.rs` (a revalidating cache and an `If-Match` counter over the model) under uatu. Builds with Rust 1.82 or later and pins no toolchain |
| `mapvelopes/` | envelope PDFs with the sender-to-recipient route as the background (requires a Google Maps key; sizes #10, #9, Monarch, #6¾, A7) | `cargo test` + clippy + wasm build |
| `y/` | One-user microblog (D1 + R2); 260-char posts, images, RSS, passkeys | `cargo test` + clippy + wasm build |
| `app-attest/` | App Attest handshake + assertion verifier for the Playground iOS experiment — Cloudflare Worker | `cargo test` + clippy + wasm build |
| `wehadababyitsaboy/rust/` | Library (crate `whbiab`) that sends one usage ping from a Rust CLI to the `wehadababyitsaboy` bucket: `parse` parses a clap CLI, starts a background request for `CLIENT/ARGS?bob=wehadababyitsaboy` with the subcommands and flag names that ran, and returns a `Ping` that waits for it. `git-fuse`, `life-stl`, and `tank-commander` use it. It sends no flag value or positional argument, honors `DO_NOT_TRACK=1` and `WHBIAB_DISABLE=1`, and sends nothing from a debug build | `cargo test` + clippy (a local server stands in for the bucket) |
| `nescript/` | Statically typed compiler from `.ne` source to an iNES ROM. Imported with `git subtree` from [imjasonh/nescript](https://github.com/imjasonh/nescript), so that history stays reachable | `cargo test` + clippy. The nescript job in `test.yml` also runs benches, ROM reproducibility, jsnes frame and audio goldens, and a Mesen2 `.dbg` probe, and uploads the built example ROMs as `nescript-examples` |
| `c3-boot/` | Cargo workspace for the ESP32-C3 OTA verifier that [`docs/esp32c3-verified-ota-plan.md`](docs/esp32c3-verified-ota-plan.md) proves at the machine-code level. `verify` holds every slot check as `no_std` code with no heap or `unsafe`, `crypto` holds the signature checks, `bootloader` is the RISC-V bootloader, `ota` is the host tool, and `fakestore/` is a test-only Go Sigstore. The bootloader compiles in the TUF root that `C3_TUF_ROOT` names (`dev` for the public development root, `release/pinned-root.json` for Sigstore's) and the identity policy that `C3_POLICY` names, and burns eFuses only with `C3_EFUSE_BURN=on`, which a production root requires. A slot's TUF part carries up to 64 roots after the pinned one, which the bootloader reads from flash one at a time. The pinned image is the production build. Formats are in `c3-boot/docs/formats.md` | `cargo test` + clippy. `c3-boot.yml` also builds and lints the RISC-V crates, tests `fakestore`, and boots update scenarios in Espressif's QEMU (`c3-boot/qemu/scenarios.sh`). `c3-release.yml` signs the demo image with production Sigstore from a job that alone holds `id-token: write`, then checks and boots it in QEMU. `c3-trust-root.yml` keeps the pinned Sigstore files current |

> **`git-server` has its own agent guide:** read
> [`git-server/AGENTS.md`](git-server/AGENTS.md) before working in that
> directory. In particular, `git-server` exposes an HTTP API
> (`git-server/docs/api.md`), and any change that adds, removes, or alters an
> API method — a git smart-HTTP route or a `/api/…` endpoint — **must update
> `git-server/docs/api.md` in the same change**, keeping it an accurate list
> of everything the router handles.

## Other tools

These are not browser / Go / Rust / Apple apps, so shared CI does not
auto-discover them. Run their local tests when you change them.

| Directory | Type | Tests |
|-----------|------|-------|
| `its-not-jaws/` | Cursor SDK harness for It's Not Jaws (movie shared-fact guessing); mock backend for tests; live PR game via `its-not-jaws.yml` + `CURSOR_API_KEY` secret | `cd its-not-jaws && npm test` (CI also runs a live game when the secret is set) |
| `nethack-agent/` | Cursor SDK harness that plays NetHack from the terminal and keeps notes in `notebook/`. The fake screen is tests only and cannot write that notebook. Live play is `npm run play` against `/usr/games/nethack` using `grok-4.6`, and each run prints the token cost the SDK reported. The notebook keeps claims that survive the screen, not a turn log. CI play publishes `notebook/` to `automation/nethack-notes` so the next play can read it before that pull request merges | `cd nethack-agent && npm test` (CI also runs `bash .github/scripts/publish-nethack-notes_test.sh`; the play job runs the real binary when `CURSOR_API_KEY` is set) |
| `wehadababyitsaboy/` | Terraform for an empty, unreadable Cloud Storage bucket whose hourly usage logs record every request, query string included. CLIs and web pages request `CLIENT/ARGS?bob=wehadababyitsaboy` in it, and `report.sh` counts those requests with a BigQuery external table over the logs. `deploy-gcp.yml` applies it | `bash -n wehadababyitsaboy/report.sh`; `tofu validate` in `terraform/` |
| `bun-image/` | bun compile + crane image (deno-image cousin; shell scripts, not a Go packager) | `bash bun-image/test.sh` (needs bun; crane for the image half) |
| `inkbot-esp32/` | Rust/ESP-IDF firmware: poll `inkbot` Worker and signed GHCR OTA, or `APP=maze` for an offline maze on the same 7.5″ panel. Secrets in NVS (`make provision`). Agent guide: [`inkbot-esp32/AGENTS.md`](inkbot-esp32/AGENTS.md) | host lib tests + provision dry-run + Xtensa cross-build via the ESP32 jobs in `test.yml`; publish + Cosign on `main` via `inkbot-esp32-publish.yml` |
| `esp32-ble/` | Rust/ESP-IDF firmware: BLE GATT LED control for the iOS ESP32 BLE experiment. USB flash only. Agent guide: [`esp32-ble/AGENTS.md`](esp32-ble/AGENTS.md) | host protocol tests + Xtensa cross-build via the ESP32 jobs in `test.yml` |
| `life-scad/` | OpenSCAD Life sculpture (Z = time) plus optional Python reverse-history search | `python3 life-scad/reverse_life_test.py` (needs `pip install -r life-scad/requirements.txt`) |
| `life-qr/` | Parametric OpenSCAD Life sculpture with a QR-code roof for any text/height | `python3 life-qr/life_qr_test.py` (optional `pip install segno`) |
| `printcheck/` | Repairs and checks STL files for FDM printing: fixes the zero-volume fins and edge contacts that OpenSCAD 2021.01 writes, slices at 0.2 mm to find floating islands, measures footprint clearance, and sweeps random draws of a generator. The [3d-print-validation skill](.cursor/skills/3d-print-validation/SKILL.md) holds the catalog of failures and fixes; add an entry when a sweep finds a new class | `python3 -m unittest discover -s printcheck/tests -t .` (needs `pip install -r printcheck/requirements.txt`) |
| `chrome-extension/` | Chrome extension. The toolbar button closes tabs that share a URL, and the badge shows how many tabs that click will close. Chrome 150 and later show the same action on the tab menu, next to a Copy N tab URLs item that copies the selected tabs' URLs, one per line. Highlighted base64 adds a selection menu item that copies the decoded text. The toolbar button's right-click menu opens a Tab insights side panel, where Chrome's built-in Gemini Nano (the Prompt API) groups tabs by topic and suggests tabs to close, on the device. The panel can turn that into Chrome tab groups, with a collapsed Likely close group, and can undo closes and grouping. The service worker plans that grouping in the background, every 15 minutes and a minute after tabs change, and turns the badge green when an unseen plan is ready. It never groups tabs itself. Not a Pages app. `chrome-extension.yml` publishes the Chrome Web Store item from `main` and keeps `chrome-extension.zip` as a workflow artifact | `cd chrome-extension && npm test` (also `python3 .github/scripts/chrome_web_store_test.py`) |

## The iOS app

| Directory | Type | Tests |
|-----------|------|-------|
| `ios/` | The single "Playground" SwiftUI app — a launcher hosting experiments (e.g. Ride Monitor, T9 Keyboard); TestFlight CD on `main` | XCTest unit tests + XCUITest UI tests (`fastlane test`) |

## Current macOS apps

| Directory | Type | Tests |
|-----------|------|-------|
| `hello-macos/` | Minimal SwiftUI "Hello Mac" sample; notarized Sparkle CD + in-app updater | XCTest via `fastlane test` |
| `onramp/` | Onramp — offline can’t-get-online playbooks + network toolbox (+ optional chat); Sparkle CD | XCTest via `fastlane test` |
| `roll/` | The menu bar app. Click rolls. Right-click lists countdowns and takes a screenshot filtered to look like a phone photo of the monitor. Later menu bar features go here. No Dock icon or window. Sparkle CD | XCTest via `fastlane test` |

> **`onramp` has its own agent guide:** read
> [`onramp/AGENTS.md`](onramp/AGENTS.md) before working in that
> directory. Autonomous diagnostic tools **must never take action** — only
> read and diagnose. Confirmed click-to-run `SuggestedAction` buttons may open
> Settings/URLs or run allowlisted read-only probes and feed output back into
> another playbook pass; do not add mutating commands without an explicit
> product decision. Prefer the install-online → offline Can’t get online golden
> path over once-online Activity Monitor clones.

See each app's `README.md` for app-specific rules and local development.
