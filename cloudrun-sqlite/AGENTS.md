# Agent guide: cloudrun-sqlite

- Build and test with `-tags vfs` (CGO is required for Litestream's VFS): `go test -tags vfs -race ./...`. Pass `-short` to skip the 25-second simulator end-to-end test.
- This module replaces `github.com/benbjohnson/litestream` with `../litestream`. Follow [`litestream/AGENTS.md`](../litestream/AGENTS.md) and [`litestream/PATCHES.md`](../litestream/PATCHES.md) if you change `../litestream`.
- Deployment uses [`gcp/AGENTS.md`](../gcp/AGENTS.md) and `.github/workflows/deploy-gcp.yml`.
