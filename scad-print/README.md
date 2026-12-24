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
   Slant 3D, and enter a shipping address for a quote. Pay on Stripe's
   checkout page; once the payment goes through, the Worker places the order
   and Slant 3D prints, packs, and ships it.

## API

| Route | |
|-------|---|
| `POST /api/stl[?name=]` | Body is one `.scad` file. Returns the binary STL, with `x-scad-digest`, `x-cache: HIT` or `MISS`, and `x-scad-warnings`, the number of missing parts. 422 with the OpenSCAD log when it doesn't render. |
| `POST /api/render` | A project: JSON `{files: {path: source}, main?, targets?}`, JSON `{github: "owner/repo", ref?, path?}`, an `application/zip` body, multipart files, or plain text. Renders up to 20 targets and returns `{results: [{path, status, digest, url, cached, log, warnings, ...}]}`. Status is `ok`, `empty` (a library with no top-level geometry), or `error`. |
| `GET /stl/<digest>.stl[?download&name=]` | A rendered STL. |
| `GET /api/config` | OpenSCAD version, and whether Slant 3D and payments are configured. |
| `GET /api/slant/filaments` | Filaments in stock. |
| `POST /api/slant/estimate` | `{digest, name, filamentId, quantity}`: uploads the STL to Slant 3D once (remembered in R2) and prices it. |
| `POST /api/slant/orders` | `{customer: {email, address}, items: [{digest, name, filamentId, quantity}]}`: drafts a Slant 3D order and returns the quote and a `token`. Nothing is charged. |
| `POST /api/orders/<id>/checkout` | `{token}`: returns the `url` of a Stripe Checkout page for the quote. |
| `GET /api/orders/<id>?session=<id>` | The order's status, for whoever paid through that checkout session. |
| `POST /api/stripe/webhook` | Stripe's webhook. A paid checkout places the Slant 3D order. |

```sh
curl --data-binary @model.scad https://scad-print.imjasonh.workers.dev/api/stl -o model.stl
curl -H 'content-type: application/zip' --data-binary @project.zip https://scad-print.imjasonh.workers.dev/api/render
curl -H 'content-type: application/json' -d '{"github":"imjasonh/playground","path":"life-scad"}' https://scad-print.imjasonh.workers.dev/api/render
```

### Cache key

A file with no `include` or `use` is keyed by the sha256 of its text, so
`sha256sum model.scad` names its STL. Any other file is keyed by the sha256
of a manifest of its path and the sha256 and path of every file it may pull
in, because what an include finds depends on where the file is. The key doesn't include the OpenSCAD version; after an upgrade, old STLs
are served from the cache until the `stl/` and `slant/` keys in the
`scad-print` bucket are deleted. Orders are in their own bucket, which must
never be cleared.

## Setup

Rendering needs the **Workers Paid plan**: OpenSCAD needs seconds of CPU, and
`[limits] cpu_ms` is 120000; the free plan allows 10 ms. The bundle is about
4 MB gzipped.

Secrets, set with `wrangler secret put <NAME>`:

- `SLANT_API_KEY` — a Slant 3D API key. Without it the print step is hidden.
- `STRIPE_SECRET_KEY` and `STRIPE_WEBHOOK_SECRET` — turn on paying; see
  [Payments](#payments). Without them, quotes work and paying is disabled.
- `GITHUB_TOKEN` (optional) — raises the GitHub API rate limit for
  `/api/render` with `github`. Use a token that can't read private
  repositories: anyone can ask the Worker to fetch with it. The browser UI
  fetches from GitHub itself.

Vars:

- `PRICE_MARKUP_PERCENT` — added to Slant 3D's price before Stripe's fee.
  Defaults to 0.
- `SLANT_PLATFORM_ID` — the Slant 3D platform; the first enabled one
  otherwise.
- `SLANT_API_BASE` and `STRIPE_API_BASE` — other API hosts, which the
  end-to-end tests use for fakes.

The first deploy creates two R2 buckets: `scad-print` for the STL cache and
`scad-print-orders` for quotes and their payments. A cron trigger runs every
15 minutes to finish orders whose webhooks stopped and to watch placed
orders.

### Payments

Slant 3D charges the payment method on the account that owns
`SLANT_API_KEY` when an order is placed, so buyers pay scad-print through
[Stripe Checkout](https://docs.stripe.com/payments/checkout) first:

1. A quote drafts a Slant 3D order and prices it: Slant 3D's printing and
   shipping, plus `PRICE_MARKUP_PERCENT`, plus Stripe's 2.9% + 30¢ card fee,
   shown as a service fee.
2. **Pay** opens a Checkout page for that amount.
3. When Stripe reports the payment, the webhook checks it against the quote
   and places the Slant 3D order. If Slant 3D's price went up, or Slant 3D
   refuses or cancels the order, the payment is refunded. While Slant 3D
   doesn't answer, the webhook asks Stripe to retry. An order that Slant 3D
   still lists as a draft after a day is refunded; one whose state can't be
   read is left for a person, because Slant 3D may be printing it. Before a
   payment is refunded, the Slant 3D order is canceled, which also refunds
   Slant 3D's charge and stops a call that lands late from printing it. After
   a call to place the order gets an unclear answer, the next try waits five
   minutes, so that call can land first.
4. The cron trigger retries orders whose webhooks stopped, finds quotes that
   were paid while every webhook failed, and refunds a placed order if Slant
   3D cancels it before it ships. Each run starts after the last order the
   previous run reached, so a long list of quotes can't starve the orders
   behind it. A payment refunded or disputed in the Stripe dashboard before
   the order is placed buys no print, and its Slant 3D order is canceled.

To set it up:

1. In the Stripe dashboard, add a webhook endpoint for
   `https://scad-print.imjasonh.workers.dev/api/stripe/webhook` with the
   events `checkout.session.completed` and
   `checkout.session.async_payment_succeeded`.
2. `wrangler secret put STRIPE_SECRET_KEY` with a secret or restricted key
   that can write Checkout Sessions and Refunds and read PaymentIntents.
3. `wrangler secret put STRIPE_WEBHOOK_SECRET` with the endpoint's signing
   secret (`whsec_...`).
4. Keep a payment method on the Slant 3D account: Slant 3D charges it for
   each order.

Stripe Tax isn't turned on, so no sales tax is collected. Checkout events
for other products on the same Stripe account are ignored.

## Limitations

- Only `.scad` sources. Imports of STL, SVG, or DXF files and libraries not in
  the project (BOSL2 and so on) aren't available; vendor a library into the
  project to use it.
- Fonts: Liberation Sans, in regular, bold, italic, and bold italic.
- A render is one Worker request, within 128 MB of memory and the CPU limit.
  Renders run one at a time per isolate.
- Each address can make 30 render requests and 20 Slant 3D requests
  (estimates, quotes, and checkouts) a minute.
- Slant 3D's build volume is 220 mm a side; the UI flags larger models.
- Slant 3D accepts 100 uploads a day per platform. Each distinct STL uploads
  once.

## Development

```sh
npm install
npm test            # fetch OpenSCAD, unit tests, wrangler deploy --dry-run
npm run test:e2e    # Playwright against wrangler dev and fake Slant 3D and Stripe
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

### uatu

[`uatu/`](uatu/) fuzzes the pure JavaScript (`public/lib/` and
`summarizeOrder`) and the order and payment flow in `src/app.js` with
[Uatu](../uatu/README.md). The build bundles `uatu/guest/main.js` with the
app's modules and compiles the bundle to WebAssembly with Javy. Each run
turns random bytes into projects, zip files,
GitHub URLs, or orders, and checks properties of the results, many of them
against a second implementation in `uatu/guest/model.js`. QuickJS has no
`crypto.subtle` or `DecompressionStream`, so the guest brings its own SHA-256
and builds only stored zip entries.

For the order and payment flow, `uatu/guest/world.js` simulates R2, Stripe,
Slant 3D, and the clock. A request stops at each external call until the
scheduler runs the call, so checkouts, webhooks, and order sweeps interleave.
Calls fail before they take effect, after, or take effect late, and the
Worker crashes between calls. `uatu/guest/orders.js` checks that an order is
placed at most once, that each payment ends in a placed order or a full
refund, and that the order record changes only as allowed. It also runs
scripted schedules that random ones rarely reach.

```sh
cd uatu
cargo test --release
cargo run --release -- explore --seed 1 --branches 40 --steps 200 --workers 3
```

`KNOWN_BUGS` in `uatu/src/target.rs` lists the properties that the app breaks
today, and is empty. A listed property doesn't fail a run unless
`SCAD_PRINT_UATU_STRICT=1` is set, which replaying one of its recipes needs.
When you fix one, remove it from the list, or `known_bugs_still_reproduce`
fails.
