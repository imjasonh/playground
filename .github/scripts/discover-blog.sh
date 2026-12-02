#!/usr/bin/env bash
# Decide whether the posts catalog CI / preview legs should run.
#
# Usage:
#   discover-blog.sh --all
#     Always enable (first push / full suite).
#   discover-blog.sh --from-changes [path...]
#     Enable when a file under posts/ or the posts builder / templates
#     changed. Paths may also be piped on stdin.
set -euo pipefail

emit() {
  printf 'blog=%s\n' "$1"
}

is_blog_path() {
  case "$1" in
    posts/*) return 0 ;;
    .github/mermaid/*) return 0 ;;
    .github/scripts/build-blog.py|.github/scripts/build-blog_test.py) return 0 ;;
    .github/scripts/test-blog.sh|.github/scripts/discover-blog.sh|.github/scripts/discover-blog_test.sh) return 0 ;;
    .github/pages/blog-index.html.tmpl|.github/pages/blog-post.html.tmpl|.github/pages/blog-shared.css) return 0 ;;
  esac
  return 1
}

from_changes() {
  local path
  while IFS= read -r path; do
    [ -z "$path" ] && continue
    if is_blog_path "$path"; then
      echo true
      return 0
    fi
  done
  echo false
}

case "${1:-}" in
  --all)
    emit true
    ;;
  --from-changes)
    shift
    if [ "$#" -gt 0 ]; then
      printf '%s\n' "$@" | from_changes | { read -r v; emit "$v"; }
    else
      from_changes | { read -r v; emit "$v"; }
    fi
    ;;
  *)
    echo "usage: $0 --all | --from-changes [path...]" >&2
    exit 2
    ;;
esac
