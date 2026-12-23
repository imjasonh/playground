# scad-print

OpenSCAD in, a printed part in the mail out. A Cloudflare Worker renders
OpenSCAD to STL with the OpenSCAD WebAssembly build, caches each STL in R2 by
the digest of its source, and orders prints from
[Slant 3D](https://www.slant3d.com/).

Deployed at <https://scad-print.imjasonh.workers.dev>.

1. **Give it .scad** — type in the editor, upload `.scad` files, a folder, or a
   `.zip` (README.md and other non-.scad files are skipped), or load a GitHub
   repository, branch, and path.
2. **Render** — every selected file renders in the Worker. Files that other
   files `include` or `use` are libraries and are left unchecked. Models show
   in a 3D viewer, one at a time or all together.
3. **Download** the STLs.
4. **Print** — choose a filament and quantity per model, get a price from
   Slant 3D, enter a shipping address for a quote, then pay to place the
   order. Slant 3D prints, packs, and ships it.

## API

| Route | |
|-------|---|
| `POST /api/stl[?name=]` | Body is one `.scad` file. Returns the binary STL, with `x-scad-digest` and `x-cache: HIT` or `MISS`. 422 with the OpenSCAD log when it doesn't render. |
| `POST /api/render` | A project: JSON `{files: {path: source}, main?, targets?}`, JSON `{github: "owner/repo", ref?, path?}`, an `application/zip` body, multipart files, or plain text. Renders each target and returns `{results: [{path, status, digest, url, cached, log, ...}]}`. Status is `ok`, `empty` (a library with no top-level geometry), or `error`. |
| `GET /stl/<digest>.stl[?download&name=]` | A rendered STL. |
| `GET /api/config` | OpenSCAD version, and whether Slant 3D and ordering are configured. |
| `GET /api/slant/filaments` | Filaments in stock. |
| `POST /api/slant/estimate` | `{digest, name, filamentId, quantity}`: uploads the STL to Slant 3D once (remembered in R2) and prices it. |
| `POST /api/slant/orders` | `{customer: {email, address}, items: [{digest, name, filamentId, quantity}]}`: drafts an order with printing and shipping costs. Nothing is charged. |
| `POST /api/slant/orders/<id>/process` | Pays for and places a drafted order. Needs `Authorization: Bearer <ORDER_PASSCODE>`. |
| `GET`, `DELETE /api/slant/orders/<id>` | Order status, or cancel. Same passcode. |

```sh
curl --data-binary @model.scad https://scad-print.imjasonh.workers.dev/api/stl -o model.stl
curl -H 'content-type: application/zip' --data-binary @project.zip https://scad-print.imjasonh.workers.dev/api/render
curl -H 'content-type: application/json' -d '{"github":"imjasonh/playground","path":"life-scad"}' https://scad-print.imjasonh.workers.dev/api/render
```

### Cache key

A file with no `include` or `use` is keyed by the sha256 of its text, so
`sha256sum model.scad` names its STL. A file with dependencies is keyed by
the sha256 of a manifest listing the sha256 and path of every file it pulls
in. The key doesn't include the OpenSCAD version; after an upgrade, old STLs
are served from the cache until the bucket is cleared.

## Setup

Rendering needs the **Workers Paid plan**: OpenSCAD needs seconds of CPU, and
`[limits] cpu_ms` is 120000; the free plan allows 10 ms. The bundle is about
4 MB gzipped.

Secrets, set with `wrangler secret put <NAME>`:

- `SLANT_API_KEY` — a Slant 3D API key. Without it the print step is hidden.
- `ORDER_PASSCODE` — anyone who knows it can pay for orders; see below.
  Without it, quotes work and paying is disabled.
- `GITHUB_TOKEN` (optional) — raises the GitHub API rate limit for
  `/api/render` with `github`. The browser UI fetches from GitHub itself.

Vars: `SLANT_PLATFORM_ID` picks a Slant 3D platform (the first enabled one
otherwise), and `SLANT_API_BASE` points the Worker at another Slant 3D API,
which the end-to-end tests use for a fake.

The R2 bucket `scad-print` is created on the first deploy.

### Paying

Slant 3D's API has no checkout for a shopper's own card: processing an order
charges the payment method on the Slant 3D account that owns the API key.
So paying here spends that account's money, and it needs `ORDER_PASSCODE`.
Share the passcode only with people you'll pay for. A draft order costs
nothing and can be left alone.

## Limitations

- Only `.scad` sources. Imports of STL, SVG, or DXF files and libraries not in
  the project (BOSL2 and so on) aren't available; vendor a library into the
  project to use it.
- Fonts: Liberation Sans, in regular, bold, italic, and bold italic.
- A render is one Worker request, within 128 MB of memory and the CPU limit.
- Slant 3D's build volume is 220 mm a side; the UI flags larger models.
- Slant 3D accepts 100 uploads a day per platform. Each distinct STL uploads
  once.

## Development

```sh
npm install
npm test            # fetch OpenSCAD, unit tests, wrangler deploy --dry-run
npm run test:e2e    # Playwright against wrangler dev and a fake Slant 3D
npm run dev         # wrangler dev on http://localhost:8787
```

`scripts/fetch-openscad.sh` downloads
[`@kreijstal/openscad-wasm`](https://www.npmjs.com/package/@kreijstal/openscad-wasm)
(OpenSCAD 2026.07.26 with Manifold), checks its sha512, and unpacks it into
`vendor/`, which isn't committed. Workers can't compile WebAssembly at
runtime, so the Worker imports the `.wasm` as a module and hands it to
OpenSCAD's loader.

OpenSCAD and the Liberation fonts are GPL-3.0-or-later and OFL-1.1; their
license texts are in `vendor/openscad/LICENSES/` after a build.
