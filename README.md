# playground

[![CI](https://github.com/imjasonh/playground/actions/workflows/test.yml/badge.svg)](https://github.com/imjasonh/playground/actions/workflows/test.yml)
[![GitHub Pages](https://github.com/imjasonh/playground/actions/workflows/deploy.yml/badge.svg)](https://github.com/imjasonh/playground/actions/workflows/deploy.yml)
[![Cloudflare Workers](https://github.com/imjasonh/playground/actions/workflows/deploy-workers.yml/badge.svg)](https://github.com/imjasonh/playground/actions/workflows/deploy-workers.yml)
[![Deploy GCP](https://github.com/imjasonh/playground/actions/workflows/deploy-gcp.yml/badge.svg)](https://github.com/imjasonh/playground/actions/workflows/deploy-gcp.yml)
[![Chrome extension](https://github.com/imjasonh/playground/actions/workflows/chrome-extension.yml/badge.svg)](https://github.com/imjasonh/playground/actions/workflows/chrome-extension.yml)
[![iOS](https://github.com/imjasonh/playground/actions/workflows/ios.yml/badge.svg)](https://github.com/imjasonh/playground/actions/workflows/ios.yml)
[![macOS](https://github.com/imjasonh/playground/actions/workflows/macos.yml/badge.svg)](https://github.com/imjasonh/playground/actions/workflows/macos.yml)

This is a pile of small projects I actually wanted to build. Each top-level
directory is one experiment. It builds, tests, and ships on its own: a static
page on GitHub Pages, a Go CLI, a Rust Cloudflare Worker, an iOS experiment
inside the one TestFlight app, or a macOS app. There is no shared build at the
root. There is no grand plan.

Adding a new one should stay cheap. Make a directory, follow a couple of
conventions, open a PR. CI tests whatever you touched. Browser apps get a live
preview. Merge to `main` and they ship: GitHub Pages for the web apps,
TestFlight for iOS, notarized Sparkle updates for macOS if the signing secrets
are present. A daily job bumps each project's dependencies, and only lands the
bump when the tests still pass, so old experiments don't rot.

## Apps

- **[`artillery/`](artillery/)** — a touch-first, turn-based artillery duel with
  shifting wind, destructible terrain, local multiplayer, and an imperfect AI.
- **[`git/`](git/)** — an in-browser, read-only git client: clone a repository
  into local storage and browse its files, branches, and commit history.
- **[`packfile-explorer/`](packfile-explorer/)** — fetch a repository's packfile
  through the CORS proxy, index the objects and deltas locally, and click
  through commits, trees, blobs, and delta chains.
- **[`chrome-ai/`](chrome-ai/)** — chat with the language model built into
  Chrome. The model runs on your device, so prompts and replies don't leave it.
- **[`cold-climb/`](cold-climb/)** — a touch-first, two-handle arcade game:
  balance a ball up the wall while avoiding unlit pockets.
- **[`droneski/`](droneski/)** — pilot an FPV camera drone filming a skier on a
  procedurally generated Olympic downhill course.
- **[`esp-flash/`](esp-flash/)** — flash `inkbot-esp32` / `maze-esp32` (or a
  local `.bin`) to a USB ESP32 from Chrome or Edge.
- **[`gcping/`](gcping/)** — measure HTTPS latency from your browser to
  Cloud Storage in each Google Cloud region, from 404s on
  `storage.REGION.rep.googleapis.com`. A spiritual successor to
  [gcping.com](https://gcping.com).
- **[`hello/`](hello/)** — a minimal static demo.
- **[`hex-sudoku/`](hex-sudoku/)** — generate 16×16 sudoku boards in the hex
  digits 0-9 and A-F. Easy, medium, and hard boards each have one solution,
  and none needs guessing. Print a board, copy it as text, or share its link.
- **[`image-diff/`](image-diff/)** — drop two images and compare them pixel by
  pixel. Matching pixels stay as they are; the more a pixel differs, the more
  red it is tinted. Different sizes are resized. Different aspect ratios are
  center-cropped to a shared canvas, with an outline of the compared region.
- **[`sundial/`](sundial/)** — a clock whose long shadow follows the sun, like
  a sundial. At night there is no shadow.
- **[`kanoodle/`](kanoodle/)** — the Kanoodle puzzle game (5×11 board, 12 pieces).
- **[`kubescheduler-the-game/`](kubescheduler-the-game/)** — play the Kubernetes
  scheduler and cluster operator: bin-pack pods onto nodes, handle spot
  reclaims and rolling upgrades, and keep utilization high without overspending.
- **[`webrtc/`](webrtc/)** — serverless, link-based WebRTC app: share a link to
  open a direct peer-to-peer session with video, voice, text, file transfer,
  live location sharing, and live captions with on-device translation. No
  backend.
- **[`nypd-choppers/`](nypd-choppers/)** — daily flight paths, airborne hours,
  and estimated fuel cost for NYPD Aviation Unit helicopters, from public ADS-B
  data collected by an hourly scrape workflow.
- **[`nyt-crossword/`](nyt-crossword/)** — NYT crossword solve times by weekday,
  and puzzles that were started but not finished. A daily job publishes the
  stats.
- **[`laya-web/`](laya-web/)** — fetch a Laya checkpoint in the browser,
  compile it to WebGPU, and answer typed System One questions.
- **[`population-rays/`](population-rays/)** — from any US point, how far a
  filled 5° slice must go in each direction to hit N people, using Meta/CIESIN
  high-resolution population grids.
- **[`web-push-demo/`](web-push-demo/)** — a browser front-end for the
  `web-push` Worker: subscribe/unsubscribe and send notifications end to end.
- **[`life-lab/`](life-lab/)** — draw a Game of Life starting row, watch it
  grow into a 3D-printable tower (time as the Z axis), and export STL or a
  ready-to-slice Bambu 3MF. Powered by the `life-stl` Rust crate compiled to
  WebAssembly.
- **[`marptalk/`](marptalk/)** — present a Marp deck with its speaker notes
  read aloud by the browser's text-to-speech, with subtitles and speed
  control. Plays three bundled decks or a `.md` file you open.

## Tools

Not every top-level directory is a browser app. Go CLIs, Rust crates, and
Cloudflare Workers live here too. CI still builds and tests them when they
change. They have no `index.html`, so GitHub Pages deploy and preview skip
them:

- **[`gitdb/`](gitdb/)** — query a git repo's history, files, blame, and file
  contents with SQL, via SQLite virtual tables over go-git (Go CLI).
- **[`ocidb/`](ocidb/)** — explore OCI container images on Docker Hub with SQL,
  via SQLite virtual tables over go-containerregistry (Go CLI).
- **[`pasta/`](pasta/)** — multi-language linters and fixers described in CUE
  over tree-sitter ASTs (Go CLI).
- **[`apko-frontend/`](apko-frontend/)** — a BuildKit frontend that builds an
  image from an apko YAML file with `docker build`. BuildKit fetches the
  packages, apko's own code lays out the files, and apko's layers become the
  image's layers (Go, built with ko).
- **[`liquid/`](liquid/)** — a tank of liquid in the terminal that you push,
  pull into blobs, pour, and tilt with the mouse, simulated as particles
  (Go TUI with Bubble Tea, Lip Gloss, and bubblezone).
- **[`sshapp/`](sshapp/)** — Wish SSH apps on GKE Autopilot behind one SSH mux
  (`hello`, `chess`; Terraform + `ko_build`).
- **[`cloudrun-sqlite/`](cloudrun-sqlite/)** — a Cloud Run service whose
  SQLite database lives only in Cloud Storage or S3. It reads pages on demand
  through the Litestream VFS, so cold starts don't download the database, and
  uploads each write before responding (Go + Terraform, with a local Cloud Run
  simulator).
- **[`litestream/`](litestream/)** — a fork of
  [Litestream](https://github.com/benbjohnson/litestream), imported with
  `git subtree`, that `cloudrun-sqlite` builds against. Its patches, listed in
  `PATCHES.md`, fix data corruption in the write-enabled VFS and make writes
  cheaper. A nightly workflow pulls upstream into it (Go library).
- **[`kube/`](kube/)** — a Kubernetes controller runtime written on the Go
  standard library alone, without `client-go`. A controller is one struct and
  one `Reconcile` method. The framework generates CRDs, tracks what each
  reconcile reads, applies declared objects with server-side apply, and caches
  only the fields that a type declares. It also serves admission and
  conversion webhooks and HTTP APIs that check callers' service account
  tokens, records events, splits work across replicas, and reads built-in
  types as protobuf. `generate` pushes a program's image with
  go-containerregistry and writes its install YAML, RBAC rules included
  (Go library).
- **[`git-k8s/`](git-k8s/)** — Kubernetes controllers built on `kube` that
  keep a copy of a git repository on a git server in the cluster, track its
  branches as `GitBranch` objects, run checks that can push fixes, such as
  merging the parent in or running `gofmt`, and land a branch on its parent
  by fast-forward, squash, or rebase when the parent's merge policy passes
  (Go).
- **[`app-attest/`](app-attest/)** — Apple App Attest handshake and assertion
  verifier for Cloudflare Workers, in Rust. The Playground iOS **App Attest**
  experiment registers a device once; later `POST /v1/whoami` calls send a
  fresh `generateAssertion` and return the bound user id and device id.
- **[`web-push/`](web-push/)** — a Web Push application-server backend
  (RFC 8030/8188/8291/8292) for Cloudflare Workers, in Rust.
- **[`y/`](y/)** — a one-user microblog for Cloudflare Workers, in Rust
  (D1 + R2): 260-char posts, images, RSS. Deployed as Worker `y`.
- **[`inkbot/`](inkbot/)** — e-ink desk-frame backend for Cloudflare Workers:
  hosts one 800×480 B/W PNG, accepts signed uploads, and turns Slack
  `@inkbot` image mentions into dithered frames.
- **[`inkbot-esp32/`](inkbot-esp32/)** — Rust/ESP-IDF firmware for the Waveshare
  ESP32 + 7.5″ panel: poll `inkbot` every minute, signed OTA from GHCR
  after a USB NVS provision, or flash `APP=maze` for an offline maze that
  partial-refreshes a correct solve.
- **[`esp32-ble/`](esp32-ble/)** — Rust/ESP-IDF firmware that advertises as
  PlaygroundBLE. The Playground iOS **ESP32 BLE** experiment writes LED
  commands and displays status notifications.
- **[`xiao-esp32c3/`](xiao-esp32c3/)** — Rust/ESP-IDF firmware for the Seeed
  Studio XIAO ESP32C3: times wake-cycle phases (`sensor`, `compute`,
  `epd_refresh`, and `radio`), toggles a GPIO logic probe for hardware power
  profilers, and broadcasts 24-byte BLE Manufacturer Specific Data bursts to
  the Playground iOS **XIAO ESP32C3** dashboard and OTLP forwarder.
- **[`mcu-lab-backend/`](mcu-lab-backend/)** — Go service on Cloud Run that verifies Apple
  App Attest assertions from the Playground iOS app and writes XIAO ESP32C3
  OTLP/HTTP telemetry to Google Cloud Monitoring (Go + Terraform).
- **[`git-server/`](git-server/)** — a git smart-HTTP server for Cloudflare
  Workers, in Rust: repositories in R2, refs in Durable Objects, plus
  file/tree/blame APIs and streaming pack ingest.
- **[`git-fuse/`](git-fuse/)** — a read-only FUSE adapter for `git-server`,
  in Rust: mount a repo and read `refs/<ref>` and `commits/<sha>/<path>` as
  plain files, with reads racing a shared local clone cache against the
  server's read API so first byte never waits on a clone.
- **[`nescript/`](nescript/)** — a statically typed compiler for NES games.
  `.ne` source becomes an iNES ROM directly, with no external assembler.
  Sprites, states, palettes, backgrounds, and controller input are language
  constructs. The test suite includes a jsnes screenshot and audio check for
  every example.
- **[`life-stl/`](life-stl/)** — generate a 3D-printable STL of Conway's Game of
  Life with time as the Z axis (Rust CLI). Self-supporting by construction:
  every birth leans on its three B3 parents via small diagonal braces, so even
  gliders print as one piece with no supports to remove.
- **[`mapvelopes/`](mapvelopes/)** — printable US envelope PDFs with the
  driving route from sender to recipient as the background (Rust Cloudflare
  Worker, plus a native CLI for spot-checking).
- **[`scad-print/`](scad-print/)** — paste, upload, or point at OpenSCAD on
  GitHub; a Cloudflare Worker renders it to STL (cached in R2 by digest),
  previews it, and orders a print from Slant 3D, paid for through Stripe
  Checkout. Deployed as Worker
  `scad-print`.
- **[`life-scad/`](life-scad/)** — OpenSCAD Game of Life sculpture (Z = time)
  plus an offline reverse-history searcher for shallow roof targets.
- **[`life-qr/`](life-qr/)** — parametric OpenSCAD Life sculpture whose roof is
  a scannable QR code for any text and height (time runs toward the bed).
- **[`its-not-jaws/`](its-not-jaws/)** — Cursor Agent SDK harness for It's Not
  Jaws: knower picks a movie, guesser uses shared-fact clues; tracks outcomes,
  leaks in published traces, game length, and token cost.
- **[`nethack-agent/`](nethack-agent/)** — Cursor Agent SDK harness that plays
  NetHack from the terminal. The prompt does not name the game or list
  commands. Later lives see claims and short key sequences earlier lives wrote,
  plus the screens those lives ended on. Play and the learning notebook use
  the real `nethack` binary. The fake screen is tests only. Play uses
  Grok 4.6 and reports the token cost the SDK returned for the run. CI play publishes those
  notes to `automation/nethack-notes` for the next run, and does not write
  them onto the triggering pull request.
- **[`bun-image/`](bun-image/)** — compile a JS file with Bun and pack the
  executable onto `cgr.dev/chainguard/glibc-dynamic` with crane (shell
  scripts; no Docker daemon). The Bun cousin of
  [deno-image](https://github.com/imjasonh/deno-image).
- **[`chrome-extension/`](chrome-extension/)** — a Chrome extension. The toolbar
  button closes tabs that share a URL, and the badge shows how many tabs
  that click will close. Chrome 150 and later also list that action on the
  tab menu. Pushes to `main` publish the Chrome Web Store item when the
  store secrets are set.

## iOS app

There is one iOS app. It builds on a macOS runner and ships to **TestFlight** on
merge to `main`. It is not published to GitHub Pages. Experiments live as folders
inside the app, not as extra iOS projects.

- **[`ios/`](ios/)** — the **Playground** app: a launcher that hosts many
  experiments (one folder each under `ios/Sources/Experiments/`). Add an
  experiment by creating that folder, self-declaring a `*Experiment.swift`, and
  appending it to the catalog. No new app, no CI changes. Unit + UI tests,
  continuous delivery to TestFlight.

See [`docs/ios-testflight-design.md`](docs/ios-testflight-design.md) for the iOS
CD/preview design, and [`docs/ios-testflight-setup.md`](docs/ios-testflight-setup.md)
for a click-by-click Apple/TestFlight setup guide.

## macOS apps

macOS apps are ordinary top-level directories. One app per directory. CI finds
them from an XcodeGen `project.yml` that declares `platform: macOS`:

- **[`hello-macos/`](hello-macos/)** — minimal SwiftUI "Hello Mac" sample (the
  macOS counterpart of static `hello/`). Discovery, CI, notarized Sparkle CD,
  and in-app **Check for Updates…** against the gh-pages appcast.
- **[`onramp/`](onramp/)** — Onramp offline Mac can’t-get-online triage
  (playbooks + network toolbox; optional on-device chat). Same Sparkle CD path; see
  [`docs/onramp-design.md`](docs/onramp-design.md).
- **[`roll/`](roll/)** is the menu bar app. Click rolls. Right-click lists
  countdowns, a fake phone photo of the screen, updates, and quit. Later menu bar features go here. No Dock icon
  and no window. Same Sparkle CD path.

See [`docs/macos-sparkle-design.md`](docs/macos-sparkle-design.md) for the macOS
release design (Developer ID + notarization + Sparkle appcast on GitHub Pages).

Human-authored posts (`posts/<stub>.md`) publish to
[`/posts/`](https://imjasonh.github.io/playground/posts/) (with an
[RSS feed](https://imjasonh.github.io/playground/posts/feed.xml)). The home
page header links to that catalog.

See [`AGENTS.md`](AGENTS.md) for repository conventions, CI, and how to add a new app.
