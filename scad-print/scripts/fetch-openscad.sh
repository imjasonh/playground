#!/usr/bin/env bash
# Download the pinned OpenSCAD WebAssembly build into vendor/openscad/.
#
# The .wasm is 11 MB, so it isn't committed. Wrangler's [build] command and
# `npm test` both run this; it is a no-op when vendor/ already holds the
# pinned version. The tarball is checked against the npm registry's sha512
# integrity before anything is extracted.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."

version=2026.7.26-build.1
url="https://registry.npmjs.org/@kreijstal/openscad-wasm/-/openscad-wasm-${version}.tgz"
integrity="sha512-TwaYORknfZiw5SGp2E8hq6eFKp8LNJfME4JNYtasV8/XCSR1szu4c3yByg2xXuQuZbVFLsvjEFoUy6TYQ5Z7ug=="

dest=vendor/openscad
stamp="$dest/.pinned"
if [[ -f "$stamp" && "$(cat "$stamp")" == "$integrity" && -f "$dest/openscad.wasm" && -f "$dest/openscad.js" && -d "$dest/fonts" ]]; then
  exit 0
fi

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT

curl -fsSL --retry 4 --retry-delay 4 "$url" -o "$scratch/pkg.tgz"
got="sha512-$(openssl dgst -sha512 -binary "$scratch/pkg.tgz" | openssl base64 -A)"
if [[ "$got" != "$integrity" ]]; then
  echo "fetch-openscad: integrity mismatch for $url" >&2
  echo "  want $integrity" >&2
  echo "  got  $got" >&2
  exit 1
fi

tar -xzf "$scratch/pkg.tgz" -C "$scratch"
rm -rf "$dest"
mkdir -p "$dest"
cp "$scratch/package/openscad.js" "$scratch/package/openscad.wasm" "$scratch/package/BUILDINFO.txt" "$dest/"
cp -R "$scratch/package/LICENSES" "$dest/LICENSES"
cp -R "$scratch/package/fonts" "$dest/fonts"
printf '%s' "$integrity" > "$stamp"
echo "fetch-openscad: vendored OpenSCAD ${version} into $dest"
