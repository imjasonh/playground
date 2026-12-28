# Agent guide: nypd-choppers

`nypd-choppers` has an intentionally non-standard lifecycle. Because free ADS-B APIs block CORS and serve only live position data, `.github/workflows/nypd-choppers-scrape.yml` runs hourly to fetch full-day traces and commit historical data to the `gh-pages` branch under `nypd-choppers/data/` (never `main`).

- Do not fold `nypd-choppers-scrape.yml` into the shared deploy, test, or dependency workflows.
- Keep `nypd-choppers-scrape.yml` in the shared `gh-pages-publish` concurrency group.
