# Agent guide: playground

This repository is a multi-app playground. Each top-level directory is an independent app, CLI, library, or firmware project with no shared build at the repo root.

Keep this file short. CI enforces a 12 KiB limit on root `AGENTS.md` so every agent harness reads the full file without truncation. Put CI details in [`.github/AGENTS.md`](.github/AGENTS.md), ecosystem rules in [`.cursor/rules/`](.cursor/rules/), and app-specific notes in `<app>/AGENTS.md`.

## Hard rules

- **Do not write `posts/<stub>.md` files.** Blog posts under `posts/` are human-authored. Do not create, edit, or rewrite them, and do not commit generated HTML under `posts/`.
- **No control helper text.** Do not place secondary caption or footnote prose under a button, toggle, link, or section action that restates what the control already says. The label is the explanation. This applies to every UI surface (iOS, macOS, browser apps, Worker demos, SSH apps, and firmware). Empty states, validation and error messages, live status lines, and text-field placeholders are fine.
- **No invented taglines or slogans.** If existing tagline copy should go, delete it and wait for an explicit replacement.
- **Keep apps isolated and minimize scope.** Do not add a repo-root `package.json`, `go.mod`, `go.work`, or Cargo workspace. When fixing or extending one app, avoid unrelated changes in other directories.
- **Do not restyle `litestream/`.** It is a `git subtree` fork of upstream Litestream. See [`litestream/AGENTS.md`](litestream/AGENTS.md) and [`litestream/PATCHES.md`](litestream/PATCHES.md) before changing it.
- **Do not commit build outputs or secrets.** Never commit `node_modules/`, secrets, `.env` files, `target/`, `*.xcodeproj`, `*.dmg`, `test-results/`, or `coverage/`.

## Pull requests and verification

- **Target `main` and open a PR.** Unless asked otherwise, commit changes on a branch off `main`, push the branch, and open a pull request.
- **Watch CI after opening or pushing to a PR.** After creating a PR or pushing new commits to one, watch the workflow runs (for example, `gh run list --branch <branch>` and `gh run watch <run-id> --exit-status` in the background) until checks finish, and inspect/fix any failures before wrapping up.
- **No stacked PRs.** Branch every PR directly off `main` so each PR is independently mergeable in any order.
- **Treat merged PRs as immutable.** Before pushing more commits to an existing PR branch, check that the PR is still open with `gh pr view <number> --json state`. If it is merged or closed, create a new branch off `main` and open a new PR.
- **Run a dead-code pass before opening a PR.** Run `pasta facts dead_code --no-tests <dir>` (and `pasta facts unused_symbols --no-tests --min-confidence high <dir>` or `pasta facts unused_imports <dir>`) over the directories you touched. Delete high-confidence first-party dead code instead of adding `#[allow(dead_code)]`. Findings are name-and-arity leads, not proofs, so keep C/dlopen entrypoints and skip `litestream/`.
- **Use `pasta facts` for targeted code lookups.** When tracing unfamiliar code, prefer `pasta facts definitions|references|impact <app-dir>` scoped to the target app directory over reading whole files.
- **Pre-commit hook in Cloud Agents.** `.cursor/environment.json` runs `.cursor/install.sh`, which builds `pasta` and installs its pre-commit hook (`pasta -fail-on=warning -quiet -staged`). If you edit Go code under `pasta/`, rerun `.cursor/install.sh`.
- **Linear issues.** When working on a Linear issue, include `Resolves ABC-123` in the PR body.

## App types and discovery

Hidden directories (names starting with `.`) are ignored by discovery scripts. Do not maintain a manual app list in this file; use `<app>/README.md`, `<app>/AGENTS.md`, or `.github/scripts/discover-<type>.sh --all`.

| Marker file | App type | Local checks |
|---|---|---|
| `index.html` | Browser app (GitHub Pages) | `npm test` (and `npm run test:e2e` if defined); track visits with `bash .github/scripts/check-whbiab-web.sh --fix` |
| `go.mod` | Independent Go module | `bash .github/scripts/check-gofmt.sh <dir>`, `go build ./...`, `go test -race ./...` |
| `Cargo.toml` | Independent Rust crate (Worker if `wrangler.toml` is present) | `cargo fmt --check`, `cargo clippy --all-targets -- -D warnings`, `cargo test` |
| `project.yml` (`platform: iOS`) | Single iOS Playground host app (`ios/` only) | `xcodegen generate && bundle exec fastlane test` (add experiments inside `ios/`, never a second top-level iOS dir) |
| `project.yml` (`platform: macOS`) | Independent top-level macOS app | `xcodegen generate && bundle exec fastlane test` |
| `<app>/uatu/` or `uatu/{go,rust}` dep | Deterministic Uatu test suite | `bash .github/scripts/test-uatu-app.sh <app>` |

## Where to find more guidance

Read only the guide that matches your task:

| Topic | Location |
|---|---|
| GitHub Actions, `test.yml`, cache budgets, `deps.yaml`, discovery scripts | [`.github/AGENTS.md`](.github/AGENTS.md) |
| Adding a new browser, Go, Rust, iOS, or macOS app, or previewing posts | [`docs/adding-apps.md`](docs/adding-apps.md) |
| Cloud Run, GCP Terraform stacks, and Workload Identity Federation | [`gcp/AGENTS.md`](gcp/AGENTS.md) |
| Go logging (`slog`/`clog`), `go-envconfig`, and CLI usage tracking | [`.cursor/rules/go.mdc`](.cursor/rules/go.mdc) |
| Rust lints, Worker observability, and CLI usage tracking | [`.cursor/rules/rust.mdc`](.cursor/rules/rust.mdc) |
| Browser apps, `whbiab.js`, Modern Web Guidance, and typography | [`.cursor/rules/web.mdc`](.cursor/rules/web.mdc) |
| iOS, macOS, Apple HIG, and Foundation Models context | [`.cursor/rules/apple.mdc`](.cursor/rules/apple.mdc) |
| Code style guides and `pasta:ignore` syntax | [`.cursor/skills/google-style/SKILL.md`](.cursor/skills/google-style/SKILL.md) |
| Documentation style and removing AI tells from prose | [`.cursor/skills/google-developer-style/SKILL.md`](.cursor/skills/google-developer-style/SKILL.md), [`.cursor/skills/unslop/SKILL.md`](.cursor/skills/unslop/SKILL.md) |
| Routing complex tasks with vendored pstack skills | `/poteto-mode` ([`.cursor/pstack-SOURCE`](.cursor/pstack-SOURCE)) |
| App-specific rules and local commands | `<app>/AGENTS.md` (when present) and `<app>/README.md` |
