#!/bin/sh
# Build a Chrome Web Store upload zip. manifest.json is at the archive root.
set -eu
cd "$(dirname "$0")"
out="${1:-chrome-extension.zip}"
rm -f "$out"
zip -q -X -D -r "$out" manifest.json background.js background_diloco.js controller.js duplicates.js base64.js selection.js clipboard.js offscreen.js offscreen.html insights.html insights.js tab_insights.js tab_urls.js analysis.js background_insights.js icons vendor/diloco_wasm/diloco_server.js vendor/diloco_wasm/diloco_server_bg.wasm
echo "$out"
