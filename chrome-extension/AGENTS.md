# Agent guide: chrome-extension

- Read [`.cursor/skills/chrome-extensions/SKILL.md`](../.cursor/skills/chrome-extensions/SKILL.md) and [`.cursor/skills/modern-web-guidance/SKILL.md`](../.cursor/skills/modern-web-guidance/SKILL.md) before modifying extension code or pages.
- This extension runs only in Chrome and needs no fallbacks for other browsers.
- Not a GitHub Pages app: do not add `index.html` at the directory root.
- CI tests and publishes the store zip through `.github/workflows/chrome-extension.yml`. Run `npm test` here and `python3 ../.github/scripts/chrome_web_store_test.py` after changing publish logic.
