#!/usr/bin/env python3
"""Build the published /posts/ catalog from posts/<stub>.md files.

Discovers every ``posts/<stub>.md`` in a repository source tree, converts the
Markdown to HTML, copies local images the posts reference, and writes a
reverse-chronological index plus an RSS 2.0 feed. The index and each post
load ``wehadababyitsaboy/web/whbiab.js``. Publication and update
dates come from git author dates of commits that changed the file's
contents: the oldest such commit, then the newest. A rename that keeps
the contents, including a git subtree import, does not move either date.

Usage:
  python3 .github/scripts/build-blog.py --out dist/posts
  python3 .github/scripts/build-blog.py --source /path/to/repo --out /tmp/posts
  python3 .github/scripts/build-blog.py --out dist/posts --base-url https://example.github.io/playground/posts
"""
from __future__ import annotations

import argparse
import html
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from collections.abc import Callable
from dataclasses import dataclass
from datetime import datetime, timezone
from email.utils import format_datetime
from pathlib import Path
from urllib.parse import unquote, urljoin, urlparse


SCRIPT_DIR = Path(__file__).resolve().parent
PAGES_DIR = SCRIPT_DIR.parent / "pages"
MERMAID_DIR = SCRIPT_DIR.parent / "mermaid"
INDEX_TEMPLATE_PATH = PAGES_DIR / "blog-index.html.tmpl"
POST_TEMPLATE_PATH = PAGES_DIR / "blog-post.html.tmpl"
SHARED_CSS_PATH = PAGES_DIR / "blog-shared.css"
SOURCE_ROOT = SCRIPT_DIR.parents[1]
WHBIAB_JS = SOURCE_ROOT / "wehadababyitsaboy" / "web" / "whbiab.js"

POSTS_DIR = "posts"
MERMAID_SCALE = 2
MERMAID_LARGE_WIDTH = 600
MERMAID_LARGE_HEIGHT = 600

ALERT_TYPES = {
    "NOTE": "Note",
    "TIP": "Tip",
    "IMPORTANT": "Important",
    "WARNING": "Warning",
    "CAUTION": "Caution",
}

IMAGE_EXTS = {".png", ".jpg", ".jpeg", ".gif", ".webp", ".svg", ".avif"}


class BuildError(Exception):
    """A catalog build failed (missing image, escaped path, and similar)."""


@dataclass
class Post:
    path: Path
    slug: str
    title_md: str
    body_md: str
    published: datetime | None
    updated: datetime | None
    body_html: str | None = None

    @property
    def title_text(self) -> str:
        return strip_markup(self.title_md)

    @property
    def title_html(self) -> str:
        return render_inline(self.title_md)


@dataclass
class MermaidDiagram:
    filename: str
    alt: str
    width: int
    height: int

    @property
    def is_large(self) -> bool:
        return self.width > MERMAID_LARGE_WIDTH or self.height > MERMAID_LARGE_HEIGHT


def find_post_paths(root: Path) -> list[Path]:
    """Return ``posts/<stub>.md`` paths under ``root``, skipping hidden files."""
    posts_dir = root.resolve() / POSTS_DIR
    if not posts_dir.is_dir():
        return []
    found = [
        path
        for path in posts_dir.glob("*.md")
        if path.is_file() and not path.name.startswith(".")
    ]
    found.sort()
    return found


RESERVED_SLUGS = {"index.html", "index.json", "feed.xml", "whbiab.js"}


def assign_slugs(paths: list[Path]) -> dict[Path, str]:
    """Map each ``posts/<stub>.md`` path to its URL slug (``<stub>``)."""
    slugs: dict[Path, str] = {}
    for path in paths:
        slug = path.stem
        if slug in RESERVED_SLUGS:
            raise BuildError(f"post slug {slug!r} conflicts with a generated catalog file")
        slugs[path] = slug
    return slugs


def git_author_dates(repo: Path, rel_path: str) -> tuple[datetime | None, datetime | None]:
    """Return the author dates of the first and last content changes.

    The first date is when the file was published. The second is the latest
    change to its contents. Rename detection follows the file across a move,
    including the directory prefix a git subtree import adds. A commit that
    only renames the file, and a merge that keeps the existing contents, are
    ignored. Missing history yields ``(None, None)``.
    """
    result = subprocess.run(
        [
            "git",
            "-C",
            str(repo),
            "log",
            "--follow",
            "-m",
            "-M",
            "--abbrev=40",
            "--format=%x1e%H%x1f%P%x1f%aI",
            "--raw",
            "--",
            rel_path,
        ],
        check=False,
        capture_output=True,
        text=True,
    )
    dates: list[datetime] = []
    for group in _follow_groups(result.stdout):
        if not _content_changed(group):
            continue
        parsed = _parse_iso(group["date"])
        if parsed is not None:
            dates.append(parsed)
    if not dates:
        return None, None
    # ``git log`` lists newest first.
    return dates[-1], dates[0]


def _follow_groups(stdout: str) -> list[dict]:
    """Group ``git log --follow -m --raw`` output by commit.

    ``-m`` prints one record per parent. Records for the same commit are
    combined so a rename on one parent can cancel an add on the other.
    """
    groups: dict[str, dict] = {}
    order: list[str] = []
    for chunk in stdout.split("\x1e"):
        chunk = chunk.strip()
        if not chunk:
            continue
        header, _, rest = chunk.partition("\n")
        parts = header.split("\x1f")
        if len(parts) != 3:
            continue
        sha, parents, date = parts
        diffs = _raw_blob_pairs(rest)
        if sha in groups:
            groups[sha]["diffs"].extend(diffs)
            continue
        groups[sha] = {
            "date": date,
            "parents": [p for p in parents.split(" ") if p],
            "diffs": diffs,
        }
        order.append(sha)
    return [groups[sha] for sha in order]


def _raw_blob_pairs(rest: str) -> list[tuple[str, str]]:
    pairs: list[tuple[str, str]] = []
    for line in rest.splitlines():
        if not line.startswith(":"):
            continue
        meta = line.split("\t", 1)[0]
        fields = meta.split()
        if len(fields) < 5:
            continue
        pairs.append((fields[2], fields[3]))
    return pairs


def _is_zero_blob(blob: str) -> bool:
    return bool(blob) and set(blob) <= {"0"}


def _content_changed(group: dict) -> bool:
    """True when this commit writes new contents for the followed file.

    A parent diff that keeps the same blob is a rename or a mode change.
    A missing parent diff means that parent already had these contents, so
    the merge did not change them. ``git log -m`` omits that empty diff.
    """
    diffs: list[tuple[str, str]] = group["diffs"]
    if not diffs:
        return False
    for old, new in diffs:
        if old == new and not _is_zero_blob(old):
            return False
    parents: list[str] = group["parents"]
    if parents and len(diffs) < len(parents):
        return False
    return any(old != new and not _is_zero_blob(new) for old, new in diffs)


def _parse_iso(value: str) -> datetime | None:
    try:
        return datetime.fromisoformat(value)
    except ValueError:
        return None


def format_date(value: datetime) -> str:
    """Format an author-date in the author's calendar day, e.g. August 19, 2026."""
    return f"{value.strftime('%B')} {value.day}, {value.year}"


def iso_date(value: datetime | None) -> str | None:
    if value is None:
        return None
    return value.date().isoformat()


def extract_title(body: str, fallback: str) -> tuple[str, str]:
    """Take the first ATX h1 as the title and remove it from the body."""
    lines = body.splitlines()
    for i, line in enumerate(lines):
        if line.startswith("# "):
            title = line[2:].strip()
            rest = "\n".join(lines[:i] + lines[i + 1 :]).lstrip("\n")
            return title or fallback, rest
    return fallback, body


def strip_markup(text: str) -> str:
    """Approximate plain text for titles and ``<title>`` tags."""
    text = re.sub(r"!\[([^\]]*)\]\([^)]+\)", r"\1", text)
    text = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", text)
    text = re.sub(r"`([^`]+)`", r"\1", text)
    text = re.sub(r"\*\*([^*]+)\*\*", r"\1", text)
    text = re.sub(r"__([^_]+)__", r"\1", text)
    text = re.sub(r"~~([^~]+)~~", r"\1", text)
    text = re.sub(r"(?<![A-Za-z0-9])_([^_]+)_(?![A-Za-z0-9])", r"\1", text)
    text = re.sub(r"(?<![A-Za-z0-9])\*([^*]+)\*(?![A-Za-z0-9])", r"\1", text)
    return re.sub(r"\s+", " ", text).strip()


_IMG_TAG_RE = re.compile(r"<img\b([^>]*?)/?>(?:\s*</img>)?", re.IGNORECASE)
_ATTR_RE = re.compile(
    r"""([A-Za-z_][A-Za-z0-9_-]*)\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'=<>`]+))"""
)
_HTML_P_START_RE = re.compile(r"^<p(?:\s|>)", re.IGNORECASE)
_HTML_P_BLOCK_RE = re.compile(r"^<p(?:\s+([^>]*?))?>(.*)</p>\s*$", re.IGNORECASE | re.DOTALL)
_IMG_ALLOWED_ATTRS = ("src", "alt", "title", "width", "height")
_DIM_RE = re.compile(r"^\d+(?:%|px)?$", re.IGNORECASE)
_ALIGN_VALUES = {"left", "center", "right"}


def _parse_html_attrs(raw: str) -> dict[str, str] | None:
    """Parse HTML attribute pairs; return None on malformed or duplicate attrs."""
    attrs: dict[str, str] = {}
    pos = 0
    n = len(raw)
    while pos < n:
        while pos < n and raw[pos].isspace():
            pos += 1
        if pos >= n:
            break
        match = _ATTR_RE.match(raw, pos)
        if not match:
            return None
        name = match.group(1).lower()
        if name in attrs:
            return None
        val = match.group(2)
        if val is None:
            val = match.group(3) if match.group(3) is not None else match.group(4)
        attrs[name] = html.unescape(val)
        pos = match.end()
    return attrs


def _parse_html_img(raw_attrs: str) -> dict[str, str] | None:
    """Validate an HTML <img> tag's attributes against a safe allowlist."""
    attrs = _parse_html_attrs(raw_attrs)
    if attrs is None:
        return None
    if any(k not in _IMG_ALLOWED_ATTRS for k in attrs):
        return None
    src = attrs.get("src", "").strip()
    if not src:
        return None
    if urlparse(src).scheme.lower() not in {"", "http", "https"}:
        return None
    for dim in ("width", "height"):
        if dim in attrs and not _DIM_RE.match(attrs[dim].strip()):
            return None
    return attrs


def _strip_code_for_refs(markdown: str) -> str:
    text = markdown.replace("\r\n", "\n").replace("\r", "\n")
    out: list[str] = []
    in_fence = False
    for line in text.split("\n"):
        if line.startswith("```"):
            in_fence = not in_fence
            continue
        if not in_fence:
            out.append(line)
    return re.sub(r"`+[^`]*`+", "", "\n".join(out))


def local_asset_refs(markdown: str) -> list[str]:
    """Relative image destinations referenced in Markdown or HTML <img> tags."""
    cleaned = _strip_code_for_refs(markdown)
    refs = [m.group(1).strip() for m in re.finditer(r"!\[[^\]]*\]\(([^)]+)\)", cleaned)]
    for match in _IMG_TAG_RE.finditer(cleaned):
        attrs = _parse_html_img(match.group(1))
        if attrs is not None:
            refs.append(attrs["src"].strip())
    return refs


def resolve_local_asset(post_dir: Path, ref: str) -> Path | None:
    """Return the on-disk path for a same-directory relative asset, or None.

    Rejects URLs and absolute paths. Destinations that escape the post
    directory raise ``BuildError``.
    """
    raw = unquote(ref.strip())
    if raw.startswith("<") and raw.endswith(">"):
        raw = raw[1:-1]
    parsed = urlparse(raw)
    if parsed.scheme or parsed.netloc:
        return None
    if raw.startswith("/") or raw.startswith("\\"):
        raise BuildError(f"absolute image path is not allowed: {ref}")
    dest = (post_dir / raw).resolve()
    try:
        dest.relative_to(post_dir.resolve())
    except ValueError as exc:
        raise BuildError(f"image path escapes the post directory: {ref}") from exc
    return dest


def copy_local_assets(markdown: str, post_dir: Path, dest_dir: Path) -> None:
    """Copy local image files next to the generated HTML.

    Missing files and path-escape attempts raise ``BuildError``.
    """
    seen: set[Path] = set()
    for ref in local_asset_refs(markdown):
        src = resolve_local_asset(post_dir, ref)
        if src is None:
            continue
        if src.suffix.lower() not in IMAGE_EXTS:
            continue
        if src in seen:
            continue
        seen.add(src)
        rel = src.relative_to(post_dir.resolve())
        dest = dest_dir / rel
        if not src.is_file():
            raise BuildError(f"missing image {post_dir / rel}")
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dest)


# --- Mermaid ---------------------------------------------------------------

_PNG_SIG = b"\x89PNG\r\n\x1a\n"

_MERMAID_ALT_PREFIXES: list[tuple[str, str]] = [
    ("flowchart", "Mermaid flowchart"),
    ("graph", "Mermaid flowchart"),
    ("sequencediagram", "Mermaid sequence diagram"),
    ("statediagram", "Mermaid state diagram"),
    ("classdiagram", "Mermaid class diagram"),
    ("erdiagram", "Mermaid entity-relationship diagram"),
    ("gantt", "Mermaid Gantt chart"),
    ("pie", "Mermaid pie chart"),
    ("gitgraph", "Mermaid git graph"),
    ("timeline", "Mermaid timeline"),
    ("mindmap", "Mermaid mindmap"),
    ("journey", "Mermaid user journey diagram"),
    ("quadrantchart", "Mermaid quadrant chart"),
    ("sankey", "Mermaid Sankey diagram"),
    ("xychart", "Mermaid chart"),
    ("block", "Mermaid block diagram"),
    ("architecture", "Mermaid architecture diagram"),
]


def read_png_dimensions(path: Path) -> tuple[int, int]:
    """Read ``(width, height)`` in pixels from a PNG file's IHDR chunk."""
    data = path.read_bytes()
    if len(data) < 24 or data[:8] != _PNG_SIG or data[12:16] != b"IHDR":
        raise BuildError(f"invalid PNG output from Mermaid renderer: {path}")
    width, height = struct.unpack(">II", data[16:24])
    return width, height


def mermaid_alt_text(source: str) -> str:
    """Derive descriptive alt text from the Mermaid diagram declaration."""
    for raw in source.splitlines():
        line = raw.strip()
        if not line or line.startswith("%%"):
            continue
        token = line.split()[0].lower()
        for prefix, label in _MERMAID_ALT_PREFIXES:
            if token == prefix or token.startswith(prefix + "-"):
                return label
        break
    return "Mermaid diagram"


def find_mmdc() -> Path:
    """Locate the Mermaid CLI binary (local ``.github/mermaid`` first, then PATH)."""
    local = MERMAID_DIR / "node_modules" / ".bin" / "mmdc"
    if local.is_file():
        return local
    on_path = shutil.which("mmdc")
    if on_path:
        return Path(on_path)
    raise BuildError(
        "mmdc not found; install with: "
        "PUPPETEER_SKIP_DOWNLOAD=true npm --prefix .github/mermaid ci"
    )


def find_chrome() -> str | None:
    """Locate a Chrome/Chromium binary for headless Puppeteer rendering."""
    for env_var in ("PUPPETEER_EXECUTABLE_PATH", "CHROME_PATH"):
        candidate = os.environ.get(env_var)
        if candidate and Path(candidate).is_file():
            return candidate
    for name in ("google-chrome", "google-chrome-stable", "chromium", "chromium-browser"):
        found = shutil.which(name)
        if found:
            return found
    mac_chrome = Path("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome")
    if mac_chrome.is_file():
        return str(mac_chrome)
    return None


def render_mermaid_png(source: str, out_path: Path, scale: int = MERMAID_SCALE) -> None:
    """Render a Mermaid diagram definition to a PNG file using ``mmdc``."""
    mmdc = find_mmdc()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)
        input_mmd = tmp_dir / "diagram.mmd"
        input_mmd.write_text(source, encoding="utf-8")
        puppeteer_cfg: dict[str, object] = {
            "args": ["--no-sandbox", "--disable-setuid-sandbox"],
        }
        chrome = find_chrome()
        if chrome:
            puppeteer_cfg["executablePath"] = chrome
        cfg_path = tmp_dir / "puppeteer-config.json"
        cfg_path.write_text(json.dumps(puppeteer_cfg), encoding="utf-8")
        result = subprocess.run(
            [
                str(mmdc),
                "-i",
                str(input_mmd),
                "-o",
                str(out_path),
                "-p",
                str(cfg_path),
                "-s",
                str(scale),
                "-b",
                "white",
            ],
            check=False,
            capture_output=True,
            text=True,
        )
    if result.returncode != 0 or not out_path.is_file():
        detail = (result.stderr or result.stdout).strip()
        raise BuildError(f"failed to render Mermaid diagram: {detail or 'mmdc exited non-zero'}")


def render_mermaid_figure(diagram: MermaidDiagram) -> str:
    """Render a Mermaid diagram ``<figure>``, linking large diagrams to open in a new tab."""
    src = html.escape(diagram.filename, quote=True)
    alt = html.escape(diagram.alt, quote=True)
    size_attrs = (
        f' width="{diagram.width}" height="{diagram.height}"'
        if diagram.width > 0 and diagram.height > 0
        else ""
    )
    img_tag = f'<img src="{src}" alt="{alt}"{size_attrs}>'
    if diagram.is_large:
        return (
            '<figure class="mermaid-diagram mermaid-diagram-large">\n'
            f'  <a href="{src}" target="_blank" rel="noopener noreferrer" '
            'title="Open full-size diagram in a new tab">\n'
            f"    {img_tag}\n"
            "  </a>\n"
            "  <figcaption>Click diagram to open full size in a new tab</figcaption>\n"
            "</figure>"
        )
    return f'<figure class="mermaid-diagram">\n  {img_tag}\n</figure>'


# --- Markdown --------------------------------------------------------------

_HEADING_RE = re.compile(r"^(#{1,6}) (.+)$")
_UL_RE = re.compile(r"^([-*]) (.+)$")
_OL_RE = re.compile(r"^(\d+)\. (.+)$")
_HR_RE = re.compile(r"^(\*{3,}|-{3,})\s*$")
_ALERT_RE = re.compile(r"^\[!(NOTE|TIP|IMPORTANT|WARNING|CAUTION)\]\s*$", re.I)


def markdown_to_html(
    text: str,
    mermaid_handler: Callable[[str], str] | None = None,
) -> str:
    """Render a small Markdown dialect used by playground posts."""
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    lines = text.split("\n")
    blocks: list[str] = []
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        if not line.strip():
            i += 1
            continue
        if line.startswith("```"):
            info = line[3:].strip()
            fence: list[str] = []
            i += 1
            while i < n and not lines[i].startswith("```"):
                fence.append(lines[i])
                i += 1
            if i < n:
                i += 1
            lang = info.split()[0].lower() if info else ""
            if lang == "mermaid" and mermaid_handler is not None:
                blocks.append(mermaid_handler("\n".join(fence)))
                continue
            klass = f' class="language-{html.escape(info)}"' if info else ""
            code = html.escape("\n".join(fence), quote=False)
            blocks.append(f"<pre><code{klass}>{code}\n</code></pre>")
            continue
        heading = _HEADING_RE.match(line)
        if heading:
            level = len(heading.group(1))
            blocks.append(f"<h{level}>{render_inline(heading.group(2).strip())}</h{level}>")
            i += 1
            continue
        if _HR_RE.match(line):
            blocks.append("<hr>")
            i += 1
            continue
        if line.startswith(">"):
            quote_lines: list[str] = []
            while i < n and lines[i].startswith(">"):
                raw = lines[i][1:]
                if raw.startswith(" "):
                    raw = raw[1:]
                quote_lines.append(raw)
                i += 1
            blocks.append(_render_blockquote(quote_lines, mermaid_handler=mermaid_handler))
            continue
        if _UL_RE.match(line) or _OL_RE.match(line):
            html_list, i = _render_list(lines, i)
            blocks.append(html_list)
            continue
        if _HTML_P_START_RE.match(line):
            html_p = _render_html_p_block(lines, i)
            if html_p is not None:
                block, i = html_p
                blocks.append(block)
                continue
        para = [line]
        i += 1
        while i < n and lines[i].strip() and not _starts_block(lines[i]):
            para.append(lines[i])
            i += 1
        blocks.append(f"<p>{render_inline(' '.join(para))}</p>")
    return "\n".join(blocks)


def _starts_block(line: str) -> bool:
    if line.startswith("```") or line.startswith(">"):
        return True
    if _HEADING_RE.match(line) or _HR_RE.match(line):
        return True
    if _UL_RE.match(line) or _OL_RE.match(line):
        return True
    if _HTML_P_START_RE.match(line):
        return True
    return False


def _render_html_p_block(lines: list[str], start: int) -> tuple[str, int] | None:
    """Render a safe ``<p [align="..."]>...</p>`` block without double-wrapping."""
    buf: list[str] = []
    i = start
    n = len(lines)
    while i < n and lines[i].strip():
        buf.append(lines[i])
        i += 1
        if buf[-1].rstrip().lower().endswith("</p>"):
            break
    else:
        return None
    match = _HTML_P_BLOCK_RE.match(" ".join(buf))
    if not match:
        return None
    raw_attrs = match.group(1)
    if raw_attrs:
        attrs = _parse_html_attrs(raw_attrs)
        if attrs is None or set(attrs) != {"align"}:
            return None
        align = attrs["align"].strip().lower()
        if align not in _ALIGN_VALUES:
            return None
        open_tag = f'<p align="{align}">'
    else:
        open_tag = "<p>"
    inner = render_inline(match.group(2).strip())
    return f"{open_tag}{inner}</p>", i


def _render_blockquote(
    quote_lines: list[str],
    mermaid_handler: Callable[[str], str] | None = None,
) -> str:
    if quote_lines:
        alert = _ALERT_RE.match(quote_lines[0].strip())
        if alert:
            kind = alert.group(1).upper()
            label = ALERT_TYPES[kind]
            css = kind.lower()
            inner = markdown_to_html("\n".join(quote_lines[1:]), mermaid_handler=mermaid_handler)
            return (
                f'<aside class="alert alert-{css}" role="note">\n'
                f'<p class="alert-label">{html.escape(label)}</p>\n'
                f"{inner}\n"
                "</aside>"
            )
    inner = markdown_to_html("\n".join(quote_lines), mermaid_handler=mermaid_handler)
    return f"<blockquote>\n{inner}\n</blockquote>"


def _render_list(lines: list[str], start: int) -> tuple[str, int]:
    first = lines[start]
    ordered = bool(_OL_RE.match(first))
    tag = "ol" if ordered else "ul"
    items: list[str] = []
    i = start
    n = len(lines)
    while i < n:
        raw = lines[i]
        match = _OL_RE.match(raw) if ordered else _UL_RE.match(raw)
        if not match:
            break
        items.append(f"<li>{render_inline(match.group(2).strip())}</li>")
        i += 1
    return f"<{tag}>\n" + "\n".join(items) + f"\n</{tag}>", i


def _consume_html_img(text: str, i: int, out: list[str]) -> int | None:
    match = _IMG_TAG_RE.match(text, i)
    if not match:
        return None
    attrs = _parse_html_img(match.group(1))
    if attrs is None:
        return None
    parts = [
        f'{name}="{html.escape(attrs[name].strip(), quote=True)}"'
        for name in _IMG_ALLOWED_ATTRS
        if name in attrs
    ]
    out.append(f"<img {' '.join(parts)}>")
    return match.end()


def render_inline(text: str) -> str:
    """Render inline Markdown: images, links, code, emphasis, autolinks."""
    out: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        if text[i] == "<":
            consumed = _consume_html_img(text, i, out)
            if consumed:
                i = consumed
                continue
        if text.startswith("![", i):
            consumed = _consume_image(text, i, out)
            if consumed:
                i = consumed
                continue
        if text[i] == "[":
            consumed = _consume_link(text, i, out)
            if consumed:
                i = consumed
                continue
        if text[i] == "`":
            consumed = _consume_code(text, i, out)
            if consumed:
                i = consumed
                continue
        if text.startswith("~~", i):
            end = text.find("~~", i + 2)
            if end > i + 2:
                out.append(f"<del>{render_inline(text[i + 2 : end])}</del>")
                i = end + 2
                continue
        if text.startswith("**", i):
            end = text.find("**", i + 2)
            if end > i + 2:
                out.append(f"<strong>{render_inline(text[i + 2 : end])}</strong>")
                i = end + 2
                continue
        if text.startswith("__", i) and _left_open(text, i):
            end = text.find("__", i + 2)
            if end > i + 2 and _right_close(text, end + 1):
                out.append(f"<strong>{render_inline(text[i + 2 : end])}</strong>")
                i = end + 2
                continue
        if text[i] == "*" and _left_open(text, i):
            end = _find_closing_mark(text, i + 1, "*")
            if end is not None:
                out.append(f"<em>{render_inline(text[i + 1 : end])}</em>")
                i = end + 1
                continue
        if text[i] == "_" and _left_open(text, i):
            end = _find_closing_mark(text, i + 1, "_")
            if end is not None:
                out.append(f"<em>{render_inline(text[i + 1 : end])}</em>")
                i = end + 1
                continue
        if text.startswith("http://", i) or text.startswith("https://", i):
            consumed = _consume_autolink(text, i, out)
            if consumed:
                i = consumed
                continue
        out.append(html.escape(text[i], quote=False))
        i += 1
    return "".join(out)


def _left_open(text: str, i: int) -> bool:
    return i == 0 or not text[i - 1].isalnum()


def _right_close(text: str, last: int) -> bool:
    return last + 1 >= len(text) or not text[last + 1].isalnum()


def _find_closing_mark(text: str, start: int, mark: str) -> int | None:
    j = start
    while j < len(text):
        if text[j] == "`":
            skip = _skip_code(text, j)
            if skip is None:
                return None
            j = skip
            continue
        if text[j] == mark and _right_close(text, j) and j > start:
            return j
        j += 1
    return None


def _skip_code(text: str, i: int) -> int | None:
    ticks = 0
    while i + ticks < len(text) and text[i + ticks] == "`":
        ticks += 1
    if ticks == 0:
        return None
    end = text.find("`" * ticks, i + ticks)
    if end < 0:
        return None
    return end + ticks


def _consume_code(text: str, i: int, out: list[str]) -> int | None:
    ticks = 0
    while i + ticks < len(text) and text[i + ticks] == "`":
        ticks += 1
    end = text.find("`" * ticks, i + ticks)
    if end < 0:
        return None
    out.append(f"<code>{html.escape(text[i + ticks : end], quote=False)}</code>")
    return end + ticks


def _consume_image(text: str, i: int, out: list[str]) -> int | None:
    parsed = _parse_link_dest(text, i + 1)
    if parsed is None:
        return None
    alt, dest, end = parsed
    out.append(
        f'<img src="{html.escape(dest, quote=True)}" alt="{html.escape(alt, quote=True)}">'
    )
    return end


def _consume_link(text: str, i: int, out: list[str]) -> int | None:
    parsed = _parse_link_dest(text, i)
    if parsed is None:
        return None
    label, dest, end = parsed
    out.append(f'<a href="{html.escape(dest, quote=True)}">{render_inline(label)}</a>')
    return end


def _parse_link_dest(text: str, i: int) -> tuple[str, str, int] | None:
    """Parse ``[label](dest)`` starting at the opening ``[``."""
    if i >= len(text) or text[i] != "[":
        return None
    depth = 1
    j = i + 1
    while j < len(text) and depth:
        if text[j] == "\\":
            j += 2
            continue
        if text[j] == "[":
            depth += 1
        elif text[j] == "]":
            depth -= 1
        j += 1
    if depth != 0 or j >= len(text) or text[j] != "(":
        return None
    label = text[i + 1 : j - 1]
    k = j + 1
    dest_chars: list[str] = []
    while k < len(text) and text[k] != ")":
        dest_chars.append(text[k])
        k += 1
    if k >= len(text) or text[k] != ")":
        return None
    return label, "".join(dest_chars).strip(), k + 1


def _consume_autolink(text: str, i: int, out: list[str]) -> int | None:
    match = re.match(r"https?://[^\s<>]+", text[i:])
    if not match:
        return None
    url = match.group(0)
    while url and url[-1] in ".,;:!?":
        url = url[:-1]
    if not url:
        return None
    out.append(f'<a href="{html.escape(url, quote=True)}">{html.escape(url, quote=False)}</a>')
    return i + len(url)


# --- Load / render ---------------------------------------------------------


def load_post(root: Path, path: Path, slug: str) -> Post:
    raw = path.read_text(encoding="utf-8")
    title_md, body = extract_title(raw, slug)
    rel = str(path.relative_to(root))
    published, updated = git_author_dates(root, rel)
    return Post(
        path=path,
        slug=slug,
        title_md=title_md,
        body_md=body,
        published=published,
        updated=updated,
    )


def show_updated(post: Post) -> bool:
    """True when the update day is later than the publish day."""
    if post.updated is None:
        return False
    return post.published is None or post.updated.date() != post.published.date()


def dates_html(post: Post) -> str:
    if post.published is None and post.updated is None:
        return ""
    bits: list[str] = []
    if post.published is not None:
        bits.append(
            f'<span class="published">Published {html.escape(format_date(post.published))}</span>'
        )
    if show_updated(post) and post.updated is not None:
        bits.append(
            f'<span class="updated">Updated {html.escape(format_date(post.updated))}</span>'
        )
    if not bits:
        return ""
    return f'      <p class="meta">{" · ".join(bits)}</p>\n'


def apply_shared_css(template: str) -> str:
    """Inline the shared reading theme when the template asks for it."""
    if "__SHARED_CSS__" not in template:
        return template
    return template.replace("__SHARED_CSS__", SHARED_CSS_PATH.read_text())


def render_post(post: Post, template: str) -> str:
    body = post.body_html if post.body_html is not None else markdown_to_html(post.body_md)
    page_title = f"{post.title_text} · Posts"
    template = apply_shared_css(template)
    return (
        template.replace("__TITLE__", html.escape(page_title))
        .replace("__TITLE_HTML__", post.title_html)
        .replace("__SLUG__", html.escape(post.slug, quote=True))
        .replace("__DATES__", dates_html(post))
        .replace("__BODY__", body)
    )


def render_index_items(posts: list[Post]) -> str:
    if not posts:
        return '    <li class="empty">No posts yet.</li>'
    items: list[str] = []
    for post in posts:
        items.append(
            "    <li>\n"
            f'      <a href="{html.escape(post.slug, quote=True)}/">\n'
            f'        <span class="title">{post.title_html}</span>\n'
            f'        <span class="meta">{dates_label_html(post)}</span>\n'
            "      </a>\n"
            "    </li>"
        )
    return "\n".join(items)


def dates_label_html(post: Post) -> str:
    bits: list[str] = []
    if post.published is not None:
        bits.append(f'<span class="published">{html.escape(format_date(post.published))}</span>')
    if show_updated(post) and post.updated is not None:
        bits.append(
            f'<span class="updated">Updated {html.escape(format_date(post.updated))}</span>'
        )
    return " · ".join(bits)


def posts_to_json(posts: list[Post]) -> list[dict[str, str | None]]:
    return [
        {
            "slug": post.slug,
            "title": post.title_text,
            "published": iso_date(post.published),
            "updated": iso_date(post.updated),
        }
        for post in posts
    ]


def sort_posts(posts: list[Post]) -> list[Post]:
    def key(post: Post) -> tuple:
        stamp = post.published or post.updated
        has_date = 0 if stamp is None else 1
        return (has_date, stamp or datetime.min, post.slug)

    return sorted(posts, key=key, reverse=True)


_REL_URL_ATTR = re.compile(
    r"""(?P<attr>\b(?:src|href))=(?P<q>["'])(?P<url>[^"']+)(?P=q)""",
    re.IGNORECASE,
)


def normalize_base_url(base_url: str) -> str:
    return base_url.rstrip("/")


def post_page_url(base_url: str, slug: str) -> str:
    base = normalize_base_url(base_url)
    if base:
        return f"{base}/{slug}/"
    return f"{slug}/"


def absolutize_html(fragment: str, page_url: str) -> str:
    """Turn relative src/href values into absolute URLs for the feed."""
    if not urlparse(page_url).scheme:
        return fragment
    if not page_url.endswith("/"):
        page_url += "/"

    def repl(match: re.Match[str]) -> str:
        url = match.group("url")
        parsed = urlparse(url)
        if parsed.scheme or url.startswith("//") or url.startswith(("#", "data:", "mailto:")):
            return match.group(0)
        return (
            f"{match.group('attr')}={match.group('q')}"
            f"{urljoin(page_url, url)}{match.group('q')}"
        )

    return _REL_URL_ATTR.sub(repl, fragment)


def rfc822(value: datetime | None) -> str:
    if value is None:
        return ""
    if value.tzinfo is None:
        value = value.replace(tzinfo=timezone.utc)
    return format_datetime(value)


def cdata(text: str) -> str:
    return "<![CDATA[" + text.replace("]]>", "]]]]><![CDATA[>") + "]]>"


def render_rss(posts: list[Post], base_url: str) -> str:
    """RSS 2.0 channel of the catalog, newest first."""
    base = normalize_base_url(base_url)
    channel_link = f"{base}/" if base else "./"
    feed_href = f"{base}/feed.xml" if base else "feed.xml"
    last = ""
    for post in posts:
        stamp = post.updated or post.published
        if stamp is not None:
            last = rfc822(stamp)
            break
    items: list[str] = []
    for post in posts:
        page = post_page_url(base, post.slug)
        raw_body = post.body_html if post.body_html is not None else markdown_to_html(post.body_md)
        body = absolutize_html(raw_body, page)
        pub = post.published or post.updated
        guid_attr = ' isPermaLink="true"' if base else ' isPermaLink="false"'
        guid = page if base else post.slug
        parts = [
            "    <item>",
            f"      <title>{html.escape(post.title_text)}</title>",
            f"      <link>{html.escape(page, quote=True)}</link>",
            f"      <guid{guid_attr}>{html.escape(guid, quote=True)}</guid>",
            f"      <description>{html.escape(post.title_text)}</description>",
        ]
        if pub is not None:
            parts.append(f"      <pubDate>{html.escape(rfc822(pub))}</pubDate>")
        parts.append(f"      <content:encoded>{cdata(body)}</content:encoded>")
        parts.append("    </item>")
        items.append("\n".join(parts))
    last_line = f"    <lastBuildDate>{html.escape(last)}</lastBuildDate>\n" if last else ""
    return (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<rss version="2.0" xmlns:atom="http://www.w3.org/2005/Atom" '
        'xmlns:content="http://purl.org/rss/1.0/modules/content/">\n'
        "  <channel>\n"
        "    <title>Posts · Playground</title>\n"
        f"    <link>{html.escape(channel_link, quote=True)}</link>\n"
        "    <description>Posts from Playground.</description>\n"
        f'    <atom:link href="{html.escape(feed_href, quote=True)}" '
        'rel="self" type="application/rss+xml"/>\n'
        f"{last_line}"
        + ("\n".join(items) + "\n" if items else "")
        + "  </channel>\n"
        "</rss>\n"
    )


def build(
    source: Path,
    dest: Path,
    index_template: str | None = None,
    post_template: str | None = None,
    base_url: str = "",
    mermaid_renderer: Callable[[str, Path], None] | None = None,
    mermaid_scale: int = MERMAID_SCALE,
) -> list[Post]:
    """Write the catalog into ``dest``. Raises ``BuildError`` on missing images."""
    source = source.resolve()
    dest = dest.resolve()
    posts_dir = source / POSTS_DIR
    if dest == posts_dir or posts_dir in dest.parents or dest in posts_dir.parents:
        raise BuildError(
            f"output directory {dest} overlaps source posts directory {posts_dir}"
        )
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True)
    shutil.copyfile(WHBIAB_JS, dest / "whbiab.js")

    renderer = mermaid_renderer if mermaid_renderer is not None else render_mermaid_png
    paths = find_post_paths(source)
    slugs = assign_slugs(paths)
    posts: list[Post] = []
    post_tmpl = post_template if post_template is not None else POST_TEMPLATE_PATH.read_text()
    for path in paths:
        post = load_post(source, path, slugs[path])
        post_dir = dest / post.slug
        post_dir.mkdir(parents=True, exist_ok=True)
        copy_local_assets(path.read_text(encoding="utf-8"), path.parent, post_dir)
        diagram_index = 0

        def render_mermaid_block(mermaid_src: str) -> str:
            nonlocal diagram_index
            diagram_index += 1
            while (post_dir / f"mermaid-{diagram_index}.png").exists():
                diagram_index += 1
            filename = f"mermaid-{diagram_index}.png"
            out_path = post_dir / filename
            renderer(mermaid_src, out_path)
            png_w, png_h = read_png_dimensions(out_path)
            logical_w = max(1, round(png_w / mermaid_scale))
            logical_h = max(1, round(png_h / mermaid_scale))
            diagram = MermaidDiagram(
                filename=filename,
                alt=mermaid_alt_text(mermaid_src),
                width=logical_w,
                height=logical_h,
            )
            return render_mermaid_figure(diagram)

        post.body_html = markdown_to_html(post.body_md, mermaid_handler=render_mermaid_block)
        (post_dir / "index.html").write_text(render_post(post, post_tmpl), encoding="utf-8")
        posts.append(post)

    posts = sort_posts(posts)
    index_html = apply_shared_css(
        index_template if index_template is not None else INDEX_TEMPLATE_PATH.read_text()
    )
    index_html = (
        index_html.replace("__TITLE__", "Posts · Playground")
        .replace("__HEADING__", "Posts")
        .replace("__ITEMS__", render_index_items(posts))
    )
    (dest / "index.html").write_text(index_html, encoding="utf-8")
    (dest / "index.json").write_text(
        json.dumps(posts_to_json(posts), indent=2) + "\n", encoding="utf-8"
    )
    (dest / "feed.xml").write_text(render_rss(posts, base_url), encoding="utf-8")
    return posts


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--source",
        default=str(SOURCE_ROOT),
        help="repository source tree to scan (default: this checkout)",
    )
    parser.add_argument("--out", required=True, help="directory to write the generated catalog")
    parser.add_argument(
        "--base-url",
        default="",
        help="public URL of the /posts/ catalog (used for absolute RSS links)",
    )
    args = parser.parse_args(argv)
    try:
        posts = build(Path(args.source), Path(args.out), base_url=args.base_url)
    except BuildError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    print(f"Wrote {len(posts)} post(s) to {args.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
