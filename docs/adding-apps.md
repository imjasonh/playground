# Adding new apps and posts

Use these checklists when creating a new top-level app, adding an iOS experiment, or previewing posts. CI discovers new apps automatically from their marker files, so no workflow edits are needed.

## Adding a new browser app

1. Create a top-level directory (for example, `my-app/`).
2. Add `my-app/index.html` as the entry point. Keep all CSS, JS, and media inside `my-app/`.
3. For non-trivial apps, add `my-app/package.json` with a `test` script (commit `package-lock.json`), `my-app/README.md`, and `my-app/.gitignore` (at least `node_modules/`). Follow `kanoodle/` as a reference layout (`src/`, `tests/`, optional `e2e/`).
4. Wire usage tracking:

   ```bash
   bash .github/scripts/check-whbiab-web.sh --fix
   ```

   This links `wehadababyitsaboy/web/whbiab.js` into the app and inserts `<script src="whbiab.js" data-app="my-app"></script>` before `</body>`. If the page defines a Content-Security-Policy, allow `https://storage.googleapis.com` in `img-src`. The `test` check fails if a browser app omits visit tracking.
5. Open a PR. Preview deploy and CI run automatically.

Run locally:

```bash
npx serve my-app
# For apps with package.json:
cd my-app && npm install && npm test
```

## Adding a new Go app

1. Create a top-level directory (for example, `my-tool/`).
2. Initialize an independent module at `my-tool/go.mod` and commit `go.sum` when it has dependencies.
3. Keep all Go sources and tests inside `my-tool/`. Import local library modules (such as `kube` or `wehadababyitsaboy/go`) with a relative `replace` directive.
4. Add `my-tool/README.md` and `my-tool/.gitignore` for local binaries.
5. Do not add `index.html`.
6. Follow [`.cursor/rules/go.mdc`](../.cursor/rules/go.mdc) for logging (`slog`/`clog`), `go-envconfig`, and `whbiab` CLI usage tracking.

Run locally:

```bash
cd my-tool
bash ../.github/scripts/check-gofmt.sh .
go build ./...
go test -race ./...
```

## Adding a new Rust app

1. Create a top-level directory (for example, `my-worker/`).
2. Initialize an independent crate at `my-worker/Cargo.toml` with `[lints.rust] unused = "deny"` and commit `Cargo.lock`.
3. Add `my-worker/rust-toolchain.toml` pinning the channel, components, and extra targets such as `wasm32-unknown-unknown` for Workers. For library crates built by other projects (such as `uatu`, `uatu/rust`, or `uatu-cf`), omit `rust-toolchain.toml` and set `rust-version` in `Cargo.toml` instead.
4. Add `my-worker/README.md` and `my-worker/.gitignore` (at least `target/`).
5. Do not add `index.html`. For a browser UI, create a companion static browser app (such as `web-push-demo/`).
6. For Cloudflare Workers, add `wrangler.toml` with Workers Logs, Traces, and Issues enabled (enforced by the `wrangler_observability` pasta rule). See [`.cursor/rules/rust.mdc`](../.cursor/rules/rust.mdc) for Worker self-provisioning and `whbiab` CLI tracking.

Run locally:

```bash
cd my-worker
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
```

## Adding an experiment to the iOS app

There is only one iOS host app (`ios/`). Never create a second top-level iOS directory. Read [`ios/AGENTS.md`](../ios/AGENTS.md) before changing targets, entitlements, or signing.

1. Create `ios/Sources/Experiments/<YourExperiment>/` with a SwiftUI view. Keep logic in plain Swift types so it unit-tests without a simulator, and add accessibility identifiers to controls for UI tests.
2. Add a `*Experiment.swift` exposing a static `experiment: Experiment` with a unique `id`, title, summary, icon, and destination.
3. Append that static to `ExperimentCatalog.all` in `ios/Sources/Experiment.swift`.
4. Add tests under `ios/Tests/PlaygroundTests/` (and `ios/Tests/PlaygroundUITests/` when useful).

In-app experiments share the host Bundle ID and need no signing bootstrap. App extensions (such as a Custom Keyboard, Widget, or Watch target) require a second Bundle ID and one-time bootstrap; see [`ios/AGENTS.md`](../ios/AGENTS.md) and [`docs/ios-testflight-setup.md`](ios-testflight-setup.md).

Run locally (macOS with Xcode):

```bash
cd ios
brew install xcodegen && bundle install
xcodegen generate
bundle exec fastlane test
```

## Adding a new macOS app

1. Create a top-level directory (for example, `my-mac-app/`). Do not nest macOS apps under `ios/`.
2. Add `my-mac-app/project.yml` (XcodeGen) with a target declaring `platform: macOS`.
3. Keep sources, tests, `fastlane/`, and `Gemfile` inside `my-mac-app/`.
4. Add `my-mac-app/README.md` and `.gitignore` (at least `*.xcodeproj`, `DerivedData/`, and `*.dmg`).
5. Do not add `index.html`.

Sparkle releases on `main` need Developer ID and notarization secrets; see [`docs/macos-sparkle-design.md`](macos-sparkle-design.md) and [`docs/macos-sparkle-setup.md`](macos-sparkle-setup.md).

Run locally (macOS with Xcode):

```bash
cd my-mac-app
brew install xcodegen && bundle install
xcodegen generate
bundle exec fastlane test
```

## Previewing posts

Human authors write `posts/<stub>.md` files, which `deploy.yml` builds to `/posts/<stub>/` and `/posts/feed.xml`. Dates come from git author history, and local images relative to `posts/` are copied beside the generated HTML (a missing image fails the build). The builder injects `whbiab.js` automatically.

**Agents must not create, edit, or rewrite `posts/<stub>.md` files.**

To test or preview the catalog builder locally:

```bash
python3 .github/scripts/build-blog.py --out /tmp/posts \
  --base-url https://example.github.io/playground/posts
python3 .github/scripts/build-blog_test.py
```
