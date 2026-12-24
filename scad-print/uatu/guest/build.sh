#!/usr/bin/env bash
# Build the uatu guest: bundle main.js and the app code it imports with
# esbuild, then compile the bundle into a WASI command with Javy.
#
# build.rs runs this. Both tools are prebuilt binaries at pinned versions,
# checked against a pinned digest before they run, so the build needs
# neither npm nor `npm ci`.
#
# Usage: build.sh OUT_DIR    (writes OUT_DIR/guest.wasm)
set -euo pipefail

out=$(cd "${1:?usage: build.sh OUT_DIR}" && pwd)
cd "$(dirname "${BASH_SOURCE[0]}")"

javy_version=9.1.0
esbuild_version=0.28.2

# The Javy digests are SHA-256 of the release asset. The esbuild digests are
# the npm registry's sha512 integrity values.
platform="$(uname -s)-$(uname -m)"
case "$platform" in
  Linux-x86_64)
    javy_platform=x86_64-linux
    javy_sha256=a68b122d48eb3dfc1b801d4e14c39271fde3638243d3272d206e376ac9189e39
    esbuild_platform=linux-x64
    esbuild_integrity="sha512-4xTZr1FUmSoQW4XIWmit3tzQrUTZM+N3P0XV8xROKYF50XfI7xeO90+1bZvNwxIufQ9hDQVRJH5YhgPVF8A/HQ=="
    ;;
  Linux-aarch64)
    javy_platform=arm-linux
    javy_sha256=826962f0e82354cf97d6e928ea36777872bbae76c626e326948e0367c4b55cb5
    esbuild_platform=linux-arm64
    esbuild_integrity="sha512-pW4AC0P3it8c7do9MVM4p51FzHzdM/TZrerurgRcHJ2WTa1VQ1CIq18xncfpBJw4ojkiZZrKW2yIBWBP92j6Ug=="
    ;;
  Darwin-arm64)
    javy_platform=arm-macos
    javy_sha256=99e9ec6a8e8c98e119d137c08a921d2443d3b873c675a5571e1800f4451e6294
    esbuild_platform=darwin-arm64
    esbuild_integrity="sha512-n4KqkOQrraxHJcgjM1RvwbigfQKIKJVpM7xp+KsxiyUSrRdIXnt73VhrPAx0fV44hgfmIVKjxMN9J1t5jySVkw=="
    ;;
  Darwin-x86_64)
    javy_platform=x86_64-macos
    javy_sha256=6eed2927575dc2b3fb5a1563eee1ce0874e6da91c9cec39a728c9377a8cc7b5a
    esbuild_platform=darwin-x64
    esbuild_integrity="sha512-uq6suIWYP37qzGddBKPw5QEQPi6HiLGsO7UmkpfyaYNQ3D+rN6w6WfwH+nuqcGXWvawGwxOEroO4YGnFh95azw=="
    ;;
  *)
    echo "build.sh: no pinned Javy and esbuild for $platform" >&2
    exit 1
    ;;
esac

# fetch URL FILE WANT: WANT is sha256-<hex> or sha512-<base64>.
fetch() {
  local url="$1" file="$2" want="$3" got
  curl -fsSL --retry 4 --retry-delay 4 "$url" -o "$file"
  case "$want" in
    sha256-*) got="sha256-$(openssl dgst -sha256 -r "$file" | cut -d' ' -f1)" ;;
    *) got="sha512-$(openssl dgst -sha512 -binary "$file" | openssl base64 -A)" ;;
  esac
  if [[ "$got" != "$want" ]]; then
    echo "build.sh: digest mismatch for $url" >&2
    echo "  want $want" >&2
    echo "  got  $got" >&2
    exit 1
  fi
}

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT

# The digest is in the file name, so a new pin downloads again.
javy="$out/javy-$javy_sha256"
if [[ ! -x "$javy" ]]; then
  fetch "https://github.com/bytecodealliance/javy/releases/download/v${javy_version}/javy-${javy_platform}-v${javy_version}.gz" \
    "$scratch/javy.gz" "sha256-$javy_sha256"
  gunzip "$scratch/javy.gz"
  chmod +x "$scratch/javy"
  mv "$scratch/javy" "$javy"
fi

esbuild="$out/esbuild-$(printf '%s' "$esbuild_integrity" | openssl dgst -sha256 -r | cut -d' ' -f1)"
if [[ ! -x "$esbuild" ]]; then
  fetch "https://registry.npmjs.org/@esbuild/${esbuild_platform}/-/${esbuild_platform}-${esbuild_version}.tgz" \
    "$scratch/esbuild.tgz" "$esbuild_integrity"
  tar -xzf "$scratch/esbuild.tgz" -C "$scratch"
  mv "$scratch/package/bin/esbuild" "$esbuild"
fi

"$esbuild" main.js --bundle --format=esm --target=es2022 --log-level=warning \
  --outfile="$out/guest.js"
"$javy" build -J event-loop=y -J text-encoding=y -J javy-stream-io=y \
  "$out/guest.js" -o "$out/guest.wasm"
