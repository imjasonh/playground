# Agent guide: nyt-crossword

`nyt-crossword` has an intentionally non-standard lifecycle. The NYT puzzle API requires an `NYT-S` cookie, so `.github/workflows/nyt-crossword-scrape.yml` runs daily with the `NYT_COOKIE` secret and commits `nyt-crossword/data/stats.json` to the `gh-pages` branch (never `main`).

- Do not fold `nyt-crossword-scrape.yml` into the shared deploy, test, or dependency workflows.
- Keep `nyt-crossword-scrape.yml` in the shared `gh-pages-publish` concurrency group.
