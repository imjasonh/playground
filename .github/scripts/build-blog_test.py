#!/usr/bin/env python3
"""Dependency-free tests for build-blog.py.

Run locally with:  python3 .github/scripts/build-blog_test.py
Exits non-zero on the first failed assertion.
"""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path


spec = importlib.util.spec_from_file_location(
    "build_blog", Path(__file__).resolve().parent / "build-blog.py"
)
bb = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = bb
spec.loader.exec_module(bb)

REPO_ROOT = Path(__file__).resolve().parents[2]


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def test_find_posts_only_reads_posts_dir() -> None:
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        posts = root / "posts"
        posts.mkdir()
        (posts / "pasta.md").write_text("# Pasta\n")
        (posts / "kontain.me-compromise.md").write_text("# Postmortem\n")
        (posts / ".draft.md").write_text("# hidden\n")
        (posts / "notes.txt").write_text("not markdown\n")
        (posts / "nested").mkdir()
        (posts / "nested" / "sub.md").write_text("# nested ignored\n")
        (root / "pasta").mkdir()
        (root / "pasta" / "blog-post.md").write_text("# old path ignored\n")
        paths = [p.relative_to(root).as_posix() for p in bb.find_post_paths(root)]
        check(
            paths == [
                "posts/kontain.me-compromise.md",
                "posts/pasta.md",
            ],
            f"only posts/<stub>.md kept: {paths}",
        )


def test_find_posts_missing_dir_returns_empty() -> None:
    with tempfile.TemporaryDirectory() as d:
        check(bb.find_post_paths(Path(d)) == [], "missing posts/ returns empty")


def test_slugs_come_from_filename_stem() -> None:
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        posts = root / "posts"
        posts.mkdir()
        p1 = posts / "pasta.md"
        p2 = posts / "kontain.me-compromise.md"
        p1.write_text("# Pasta\n")
        p2.write_text("# Postmortem\n")
        slugs = bb.assign_slugs([p1, p2])
        check(
            slugs == {p1: "pasta", p2: "kontain.me-compromise"},
            f"slugs from stem: {slugs}",
        )


def test_reserved_slug_fails_build() -> None:
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        posts = root / "posts"
        posts.mkdir()
        (posts / "feed.xml.md").write_text("# Collides\n")
        try:
            bb.build(root, root / "out")
        except bb.BuildError as exc:
            check("conflicts" in str(exc), f"message: {exc}")
        else:
            raise AssertionError("expected BuildError for reserved slug")


def test_out_overlapping_posts_dir_fails_build() -> None:
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        posts = root / "posts"
        posts.mkdir()
        post = posts / "pasta.md"
        post.write_text("# Pasta\n")
        for bad_dest in (posts, posts / "sub", root):
            try:
                bb.build(root, bad_dest)
            except bb.BuildError as exc:
                check("overlaps" in str(exc), f"message: {exc}")
            else:
                raise AssertionError(f"expected BuildError for dest={bad_dest}")
        check(post.is_file(), "source post preserved when build rejects overlapping dest")


def test_markdown_basics() -> None:
    html = bb.markdown_to_html(
        "# Title\n\n"
        "A paragraph with **bold**, *em*, `code`, and [a link](https://example.com/x).\n\n"
        "![alt text](./pic.jpg)\n\n"
        "> a quote\n\n"
        "1. one\n"
        "2. two\n\n"
        "- bullet\n\n"
        "See https://example.com/z.\n"
    )
    check("<h1>Title</h1>" in html, "heading")
    check("<strong>bold</strong>" in html, "bold")
    check("<em>em</em>" in html, "italic")
    check("<code>code</code>" in html, "code")
    check('<a href="https://example.com/x">a link</a>' in html, "link")
    check('<img src="./pic.jpg" alt="alt text">' in html, "image alt")
    check("<blockquote>" in html and "a quote" in html, "blockquote")
    check("<ol>" in html and "<li>one</li>" in html, "ordered list")
    check("<ul>" in html and "<li>bullet</li>" in html, "unordered list")
    check(
        '<a href="https://example.com/z">https://example.com/z</a>' in html,
        "autolink",
    )


def test_markdown_github_alert_and_inline_code_heading() -> None:
    html = bb.markdown_to_html(
        "# `pasta`\n\n"
        "> [!IMPORTANT]\n"
        "> Be careful with `cue`.\n\n"
        "> [!WARNING]\n"
        "> Second alert.\n\n"
        "-----\n"
    )
    check("<h1><code>pasta</code></h1>" in html, "code in heading")
    check('class="alert alert-important"' in html, "alert class")
    check("Important" in html, "alert label")
    check("<code>cue</code>" in html, "code inside alert")
    check('class="alert alert-warning"' in html, "second alert separated by blank line")
    check("[!WARNING]" not in html, "second alert marker not leaked into first alert")
    check("<hr>" in html, "5-dash horizontal rule renders as hr")
    check("-----" not in html, "5-dash horizontal rule not left as text")


def test_markdown_escapes_html() -> None:
    html = bb.markdown_to_html("Use <script>alert(1)</script> & more.")
    check("<script>" not in html, "raw script not injected")
    check("&lt;script&gt;" in html, "script escaped")
    check("&amp;" in html, "ampersand escaped")


def test_markdown_html_p_and_img() -> None:
    md = (
        '<p align="center">'
        '<img src="./esp32c3.png" alt="XIAO ESP32-C3" width="10%"></img>'
        "</p>\n\n"
        '<img src="https://example.com/a.png" width="200" height="100" />\n'
    )
    rendered = bb.markdown_to_html(md)
    check(
        '<p align="center"><img src="./esp32c3.png" alt="XIAO ESP32-C3" width="10%"></p>'
        in rendered,
        f"centered html img: {rendered}",
    )
    check("<p><p" not in rendered, "p block not double-wrapped")
    check("</img>" not in rendered, "stray closing img tag stripped")
    check(
        '<p><img src="https://example.com/a.png" width="200" height="100"></p>' in rendered,
        f"standalone html img: {rendered}",
    )


def test_markdown_html_img_rejects_unsafe_attrs() -> None:
    cases = [
        '<img src="javascript:alert(1)">',
        '<img src="./pic.png" onerror="alert(1)">',
        '<p onclick="alert(1)"><img src="./pic.png"></p>',
        '<p align="center"><script>alert(1)</script></p>',
    ]
    for md in cases:
        rendered = bb.markdown_to_html(md)
        check("<img " not in rendered or "onerror" not in rendered, f"onerror escaped: {rendered}")
        check("<p onclick" not in rendered, f"onclick escaped: {rendered}")
        check('<img src="javascript:' not in rendered, f"js scheme escaped: {rendered}")
        check("<script>" not in rendered, f"script inside p escaped: {rendered}")


def test_copies_html_img_and_ignores_code_examples() -> None:
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / "posts").mkdir()
        (root / "posts" / "board.png").write_bytes(b"png")
        (root / "posts" / "app.md").write_text(
            "# Hi\n\n"
            '<p align="center"><img src="./board.png" alt="board" width="10%"></img></p>\n\n'
            'Inline `<img src="./not-real.png">` and fenced:\n\n'
            "```html\n"
            '<img src="./also-not-real.png">\n'
            "```\n"
        )
        dest = root / "out"
        bb.build(root, dest, base_url="https://example.com/posts")
        check((dest / "app" / "board.png").is_file(), "html img copied")
        page = (dest / "app" / "index.html").read_text()
        check(
            '<p align="center"><img src="./board.png" alt="board" width="10%"></p>' in page,
            f"rendered html img in page: {page}",
        )
        feed = (dest / "feed.xml").read_text()
        check(
            'src="https://example.com/posts/app/board.png"' in feed,
            "html img src absolutized in feed",
        )


def test_underscore_emphasis_skips_identifiers() -> None:
    html = bb.render_inline("see file_match and _before_ LLMs")
    check("file_match" in html, "identifier underscores kept")
    check("<em>before</em>" in html, "word-boundary italic")


def test_extract_title_strips_h1() -> None:
    title, body = bb.extract_title("# `pasta`\n\nHello.\n", "fallback")
    check(title == "`pasta`", f"title: {title}")
    check(body == "Hello.", f"body: {body!r}")


def test_missing_image_fails_build() -> None:
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / "posts").mkdir()
        (root / "posts" / "app.md").write_text("# Hi\n\n![x](./gone.jpg)\n")
        try:
            bb.build(root, root / "out")
        except bb.BuildError as exc:
            check("missing image" in str(exc), f"message: {exc}")
        else:
            raise AssertionError("expected BuildError for missing image")


def test_escaped_image_path_fails_build() -> None:
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / "posts").mkdir()
        (root / "secret.jpg").write_text("x")
        (root / "posts" / "app.md").write_text("# Hi\n\n![x](../secret.jpg)\n")
        try:
            bb.build(root, root / "out")
        except bb.BuildError as exc:
            check("escapes" in str(exc), f"message: {exc}")
        else:
            raise AssertionError("expected BuildError for escaped path")


def test_copies_local_image_and_remote_urls_stay() -> None:
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / "posts").mkdir()
        (root / "posts" / "pic.jpg").write_bytes(b"jpeg")
        (root / "posts" / "app.md").write_text(
            "# Hi\n\n![local](./pic.jpg)\n\n![remote](https://example.com/x.png)\n"
        )
        bb.build(root, root / "out")
        copied = root / "out" / "app" / "pic.jpg"
        check(copied.is_file(), "local image copied")
        html = (root / "out" / "app" / "index.html").read_text()
        check('src="./pic.jpg"' in html, "local src preserved")
        check('src="https://example.com/x.png"' in html, "remote src preserved")
        feed = (root / "out" / "feed.xml").read_text()
        check('src="./pic.jpg"' in feed, "relative image kept when no base-url")


def test_rss_uses_absolute_urls_and_full_html() -> None:
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / "posts").mkdir()
        (root / "posts" / "pic.jpg").write_bytes(b"jpeg")
        (root / "posts" / "app.md").write_text(
            "# Hello\n\nA paragraph.\n\n![local](./pic.jpg)\n"
        )
        dest = root / "out"
        bb.build(
            root,
            dest,
            base_url="https://example.test/playground/posts",
        )
        feed = (dest / "feed.xml").read_text()
        check("<rss version=" in feed, "rss root")
        check(
            "<link>https://example.test/playground/posts/app/</link>" in feed,
            "item link is absolute",
        )
        check(
            'href="https://example.test/playground/posts/feed.xml"' in feed,
            "self link is absolute",
        )
        check(
            'src="https://example.test/playground/posts/app/pic.jpg"' in feed,
            "local image rewritten",
        )
        check("<p>A paragraph.</p>" in feed, "full body in content:encoded")


def _git(repo: Path, *args: str, env: dict[str, str] | None = None) -> None:
    import os

    full_env = dict(os.environ)
    if env:
        full_env.update(env)
    subprocess.run(
        ["git", "-C", str(repo), *args],
        check=True,
        capture_output=True,
        env=full_env,
    )


def test_git_dates_first_and_last() -> None:
    with tempfile.TemporaryDirectory() as d:
        repo = Path(d)
        _git(repo, "init")
        _git(repo, "config", "user.email", "dev@example.com")
        _git(repo, "config", "user.name", "Dev")
        (repo / "posts").mkdir()
        post = repo / "posts" / "app.md"
        post.write_text("# Hi\n\nfirst\n")
        _git(repo, "add", "posts/app.md")
        _git(
            repo,
            "commit",
            "-m",
            "add",
            env={
                "GIT_AUTHOR_DATE": "2026-01-15T12:00:00-05:00",
                "GIT_COMMITTER_DATE": "2026-01-15T12:00:00-05:00",
            },
        )
        post.write_text("# Hi\n\nsecond\n")
        _git(repo, "add", "posts/app.md")
        _git(
            repo,
            "commit",
            "-m",
            "update",
            env={
                "GIT_AUTHOR_DATE": "2026-03-02T09:00:00-05:00",
                "GIT_COMMITTER_DATE": "2026-03-02T09:00:00-05:00",
            },
        )
        published, updated = bb.git_author_dates(repo, "posts/app.md")
        check(published is not None and updated is not None, "dates present")
        check(published.date().isoformat() == "2026-01-15", f"published {published}")
        check(updated.date().isoformat() == "2026-03-02", f"updated {updated}")
        check(published.isoformat() == "2026-01-15T12:00:00-05:00", f"published time {published}")
        check(updated.isoformat() == "2026-03-02T09:00:00-05:00", f"updated time {updated}")
        posts = bb.build(repo, repo / "out")
        html = (repo / "out" / "app" / "index.html").read_text()
        check("Published January 15, 2026" in html, "published label")
        check("Updated March 2, 2026" in html, "updated label")
        check('class="updated"' in html, "updated date is marked for lighter type")
        check(posts[0].slug == "app", "slug from stem")


def test_git_dates_ignore_pure_rename() -> None:
    with tempfile.TemporaryDirectory() as d:
        repo = Path(d)
        _git(repo, "init", "-b", "main")
        _git(repo, "config", "user.email", "dev@example.com")
        _git(repo, "config", "user.name", "Dev")
        (repo / "app").mkdir()
        post = repo / "app" / "intro.md"
        post.write_text("# Hi\n\nfirst\n")
        _git(repo, "add", "app/intro.md")
        _git(
            repo,
            "commit",
            "-m",
            "add",
            env={
                "GIT_AUTHOR_DATE": "2026-04-24T12:11:51-04:00",
                "GIT_COMMITTER_DATE": "2026-04-24T12:11:51-04:00",
            },
        )
        (repo / "posts").mkdir()
        _git(repo, "mv", "app/intro.md", "posts/app.md")
        _git(
            repo,
            "commit",
            "-m",
            "move",
            env={
                "GIT_AUTHOR_DATE": "2026-10-27T12:00:00-04:00",
                "GIT_COMMITTER_DATE": "2026-10-27T12:00:00-04:00",
            },
        )
        published, updated = bb.git_author_dates(repo, "posts/app.md")
        check(published is not None and updated is not None, "dates present")
        check(published.isoformat() == "2026-04-24T12:11:51-04:00", f"published {published}")
        check(updated.isoformat() == "2026-04-24T12:11:51-04:00", f"updated {updated}")


def test_git_dates_subtree_import_keeps_original_timestamps() -> None:
    """A subtree import and later renames keep the original author dates."""
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        upstream = root / "upstream"
        repo = root / "repo"
        upstream.mkdir()
        repo.mkdir()
        for path in (upstream, repo):
            _git(path, "init", "-b", "main")
            _git(path, "config", "user.email", "dev@example.com")
            _git(path, "config", "user.name", "Dev")
        (upstream / "intro.md").write_text("# Introducing\n\nfirst\n")
        _git(upstream, "add", "intro.md")
        _git(
            upstream,
            "commit",
            "-m",
            "add introduction",
            env={
                "GIT_AUTHOR_DATE": "2026-04-24T12:11:51-04:00",
                "GIT_COMMITTER_DATE": "2026-04-24T12:11:51-04:00",
            },
        )
        (upstream / "intro.md").write_text("# Introducing\n\nsecond\n")
        _git(upstream, "add", "intro.md")
        _git(
            upstream,
            "commit",
            "-m",
            "update introduction",
            env={
                "GIT_AUTHOR_DATE": "2026-04-24T16:04:54-04:00",
                "GIT_COMMITTER_DATE": "2026-04-24T16:04:54-04:00",
            },
        )
        (repo / "README.md").write_text("playground\n")
        _git(repo, "add", "README.md")
        _git(
            repo,
            "commit",
            "-m",
            "init",
            env={
                "GIT_AUTHOR_DATE": "2026-01-01T00:00:00+00:00",
                "GIT_COMMITTER_DATE": "2026-01-01T00:00:00+00:00",
            },
        )
        _git(repo, "remote", "add", "up", str(upstream))
        _git(repo, "fetch", "up")
        # Merge the remote branch by name. FETCH_HEAD is marked not-for-merge
        # for a local remote, so merging it would skip the second parent.
        _git(repo, "merge", "-s", "ours", "--no-commit", "--allow-unrelated-histories", "up/main")
        _git(repo, "read-tree", "--prefix=nescript/", "-u", "up/main")
        _git(
            repo,
            "commit",
            "-m",
            "import",
            env={
                "GIT_AUTHOR_DATE": "2026-10-25T20:48:42+00:00",
                "GIT_COMMITTER_DATE": "2026-10-25T20:48:42+00:00",
            },
        )
        _git(repo, "branch", "side", "HEAD^1")
        _git(repo, "checkout", "side")
        (repo / "other.md").write_text("unrelated\n")
        _git(repo, "add", "other.md")
        _git(
            repo,
            "commit",
            "-m",
            "side",
            env={
                "GIT_AUTHOR_DATE": "2026-10-26T08:00:00-04:00",
                "GIT_COMMITTER_DATE": "2026-10-26T08:00:00-04:00",
            },
        )
        _git(repo, "checkout", "main")
        _git(repo, "merge", "-s", "ours", "--no-commit", "side")
        _git(
            repo,
            "commit",
            "-m",
            "unrelated merge",
            env={
                "GIT_AUTHOR_DATE": "2026-10-26T08:53:38-04:00",
                "GIT_COMMITTER_DATE": "2026-10-26T08:53:38-04:00",
            },
        )
        (repo / "posts").mkdir()
        _git(repo, "mv", "nescript/intro.md", "posts/nescript.md")
        _git(
            repo,
            "commit",
            "-m",
            "move to post",
            env={
                "GIT_AUTHOR_DATE": "2026-10-27T12:00:00-04:00",
                "GIT_COMMITTER_DATE": "2026-10-27T12:00:00-04:00",
            },
        )
        published, updated = bb.git_author_dates(repo, "posts/nescript.md")
        check(published is not None and updated is not None, "dates present")
        check(published.isoformat() == "2026-04-24T12:11:51-04:00", f"published {published}")
        check(updated.isoformat() == "2026-04-24T16:04:54-04:00", f"updated {updated}")
        posts = bb.build(repo, repo / "out")
        html = (repo / "out" / "nescript" / "index.html").read_text()
        check("Published April 24, 2026" in html, "published label")
        check("Updated" not in html, "same-day update stays off the page")
        check(posts[0].slug == "nescript", "slug from stem")

        post = repo / "posts" / "nescript.md"
        post.write_text("# Introducing\n\nthird\n")
        _git(repo, "add", "posts/nescript.md")
        _git(
            repo,
            "commit",
            "-m",
            "edit post",
            env={
                "GIT_AUTHOR_DATE": "2026-10-28T09:30:00-04:00",
                "GIT_COMMITTER_DATE": "2026-10-28T09:30:00-04:00",
            },
        )
        published, updated = bb.git_author_dates(repo, "posts/nescript.md")
        check(published.isoformat() == "2026-04-24T12:11:51-04:00", f"published after edit {published}")
        check(updated.isoformat() == "2026-10-28T09:30:00-04:00", f"updated after edit {updated}")


def test_sort_is_reverse_chronological() -> None:
    older = bb.Post(
        path=Path("old.md"),
        slug="old",
        title_md="Old",
        body_md="",
        published=datetime(2026, 1, 1, tzinfo=timezone.utc),
        updated=None,
    )
    newer = bb.Post(
        path=Path("new.md"),
        slug="new",
        title_md="New",
        body_md="",
        published=datetime(2026, 8, 1, tzinfo=timezone.utc),
        updated=None,
    )
    undated = bb.Post(
        path=Path("x.md"),
        slug="x",
        title_md="X",
        body_md="",
        published=None,
        updated=None,
    )
    ordered = bb.sort_posts([older, undated, newer])
    check([p.slug for p in ordered] == ["new", "old", "x"], "newest dated first")


def test_newer_post_sorts_ahead_of_existing() -> None:
    with tempfile.TemporaryDirectory() as d:
        repo = Path(d)
        _git(repo, "init")
        _git(repo, "config", "user.email", "dev@example.com")
        _git(repo, "config", "user.name", "Dev")
        (repo / "posts").mkdir()
        (repo / "posts" / "pasta.md").write_text("# pasta\n\nexisting\n")
        _git(repo, "add", "posts/pasta.md")
        _git(
            repo,
            "commit",
            "-m",
            "pasta",
            env={
                "GIT_AUTHOR_DATE": "2026-08-19T12:00:00-05:00",
                "GIT_COMMITTER_DATE": "2026-08-19T12:00:00-05:00",
            },
        )
        (repo / "posts" / "ios.md").write_text("# iOS\n\ndraft\n")
        _git(repo, "add", "posts/ios.md")
        _git(
            repo,
            "commit",
            "-m",
            "ios",
            env={
                "GIT_AUTHOR_DATE": "2026-08-20T12:00:00-05:00",
                "GIT_COMMITTER_DATE": "2026-08-20T12:00:00-05:00",
            },
        )
        posts = bb.build(repo, repo / "out")
        slugs = [p.slug for p in posts]
        check(slugs == ["ios", "pasta"], f"new post is newest: {slugs}")
        pasta_html = (repo / "out" / "pasta" / "index.html").read_text()
        check("existing" in pasta_html, "existing post still renders")
        ios_html = (repo / "out" / "ios" / "index.html").read_text()
        check("draft" in ios_html, "new post renders")
        index = json.loads((repo / "out" / "index.json").read_text())
        check([e["slug"] for e in index] == slugs, "index.json matches catalog")


def test_real_repo_posts_build() -> None:
    with tempfile.TemporaryDirectory() as d:
        dest = Path(d) / "posts"
        posts = bb.build(REPO_ROOT, dest)
        slugs = [p.slug for p in posts]
        check("pasta" in slugs, f"pasta post present: {slugs}")
        check("its-not-jaws" in slugs, f"its-not-jaws post present: {slugs}")
        check("nescript" in slugs, f"nescript post present: {slugs}")
        check("wehadababyitsaboy" in slugs, f"wehadababyitsaboy post present: {slugs}")
        # Do not pin the newest slug. A PR that adds a post has a later
        # git author date than pasta, so a pasta-is-newest check fails those PRs.
        pasta_html = (dest / "pasta" / "index.html").read_text()
        check("__SHARED_CSS__" not in pasta_html, "shared CSS inlined")
        check("--font-text" in pasta_html, "reading theme tokens present")
        check("Source Serif 4" in pasta_html, "screen reading face linked")
        check('type="application/rss+xml"' in pasta_html, "post page links the feed")
        feed = (dest / "feed.xml").read_text()
        check("<rss version=" in feed, "feed is RSS 2.0")
        check("<item>" in feed, "feed has items")
        positions = []
        for slug in slugs:
            pos = feed.find(f">{slug}</guid>")
            check(pos != -1, f"feed lists {slug}")
            positions.append(pos)
        check(positions == sorted(positions), f"feed is newest first: {slugs}")
        check(
            slugs.index("pasta") < slugs.index("its-not-jaws"),
            "pasta is newer than its-not-jaws",
        )
        pasta = next(p for p in posts if p.slug == "pasta")
        check(
            pasta.published is not None
            and pasta.published.isoformat() == "2026-08-19T09:41:18-04:00",
            f"pasta published timestamp {pasta.published}",
        )
        check("Published August 19, 2026" in pasta_html, "pasta published date")
        # The author keeps editing the pasta post, so don't pin its updated date.
        check(
            pasta.updated is not None and pasta.updated.date() > pasta.published.date(),
            f"pasta updated after publish: {pasta.updated}",
        )
        pasta_updated = bb.format_date(pasta.updated)
        check(f"Updated {pasta_updated}" in pasta_html, f"pasta updated {pasta_updated}")
        nescript_html = (dest / "nescript" / "index.html").read_text()
        check("Introducing NEScript" in nescript_html, "nescript title")
        check("Published April 24, 2026" in nescript_html, "nescript keeps the original publish day")
        check("Updated" not in nescript_html, "nescript update is the same day")
        check('src="./docs/platformer.gif"' in nescript_html, "platformer gif")
        check((dest / "nescript" / "docs" / "platformer.gif").is_file(), "platformer gif copied")
        nescript = next(p for p in posts if p.slug == "nescript")
        check(
            nescript.published is not None
            and nescript.published.isoformat() == "2026-04-24T12:11:51-04:00",
            f"nescript published timestamp {nescript.published}",
        )
        check(
            nescript.updated is not None
            and nescript.updated.isoformat() == "2026-04-24T16:04:54-04:00",
            f"nescript updated timestamp {nescript.updated}",
        )
        check("<code>pasta</code>" in pasta_html, "pasta title code")
        check('src="./monorepo.jpg"' in pasta_html, "monorepo image")
        check((dest / "pasta" / "monorepo.jpg").is_file(), "monorepo.jpg copied")
        check("alert-important" in pasta_html, "important alert")
        jaws = (dest / "its-not-jaws" / "index.html").read_text()
        check("It" in jaws and "Jaws" in jaws, "jaws title")
        index = json.loads((dest / "index.json").read_text())
        check([e["slug"] for e in index] == slugs, "index.json newest first")
        check("published" in index[0], "index.json has published")


def _fake_png(width: int, height: int) -> bytes:
    import struct

    return b"\x89PNG\r\n\x1a\n" + struct.pack(">I", 13) + b"IHDR" + struct.pack(">II", width, height)


def test_mermaid_small_and_large_diagrams() -> None:
    sizes = [
        (600, 200),   # logical 300x100 -> small
        (1800, 800),  # logical 900x400 -> large (wide)
        (800, 1400),  # logical 400x700 -> large (tall)
    ]
    seen_sources: list[str] = []

    def fake_renderer(src: str, out_path: Path) -> None:
        idx = len(seen_sources)
        seen_sources.append(src)
        w, h = sizes[idx]
        out_path.write_bytes(_fake_png(w, h))

    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / "posts").mkdir()
        (root / "posts" / "diag.md").write_text(
            "# Diagrams\n\n"
            "```mermaid\n"
            "flowchart LR\n"
            "  A --> B\n"
            "```\n\n"
            "```mermaid\n"
            "sequenceDiagram\n"
            "  Alice->>Bob: Hi\n"
            "```\n\n"
            "```mermaid\n"
            "stateDiagram-v2\n"
            "  [*] --> Ready\n"
            "```\n\n"
            "```go\n"
            "package main\n"
            "```\n"
        )
        dest = root / "out"
        bb.build(
            root,
            dest,
            base_url="https://example.test/playground/posts",
            mermaid_renderer=fake_renderer,
        )
        check(len(seen_sources) == 3, f"rendered 3 mermaid blocks: {len(seen_sources)}")
        post_dir = dest / "diag"
        for i in (1, 2, 3):
            check((post_dir / f"mermaid-{i}.png").is_file(), f"mermaid-{i}.png exists")
        post_html = (post_dir / "index.html").read_text()
        check("language-mermaid" not in post_html, "mermaid fences replaced")
        check('class="language-go"' in post_html, "non-mermaid code fence preserved")
        check(
            '<img src="mermaid-1.png" alt="Mermaid flowchart" width="300" height="100">'
            in post_html,
            "small diagram img tag with logical dimensions",
        )
        check(
            'href="mermaid-1.png"' not in post_html,
            "small diagram is not wrapped in a new-tab link",
        )
        check(
            'href="mermaid-2.png" target="_blank" rel="noopener noreferrer"' in post_html,
            "wide large diagram opens in new tab",
        )
        check(
            'alt="Mermaid sequence diagram" width="900" height="400"' in post_html,
            "wide large diagram alt and dimensions",
        )
        check(
            'href="mermaid-3.png" target="_blank" rel="noopener noreferrer"' in post_html,
            "tall large diagram opens in new tab",
        )
        check(
            'alt="Mermaid state diagram" width="400" height="700"' in post_html,
            "tall large diagram alt and dimensions",
        )
        feed = (dest / "feed.xml").read_text()
        check(
            'src="https://example.test/playground/posts/diag/mermaid-1.png"' in feed,
            "RSS absolutizes mermaid img src",
        )
        check(
            'href="https://example.test/playground/posts/diag/mermaid-2.png"' in feed,
            "RSS absolutizes large mermaid link href",
        )


def test_mermaid_avoids_existing_filename_collision() -> None:
    def fake_renderer(_src: str, out_path: Path) -> None:
        out_path.write_bytes(_fake_png(400, 200))

    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / "posts").mkdir()
        (root / "posts" / "mermaid-1.png").write_bytes(b"existing-asset")
        (root / "posts" / "mix.md").write_text(
            "# Mix\n\n"
            "![existing](./mermaid-1.png)\n\n"
            "```mermaid\n"
            "flowchart LR\n"
            "  A --> B\n"
            "```\n"
        )
        dest = root / "out"
        bb.build(root, dest, mermaid_renderer=fake_renderer)
        check(
            (dest / "mix" / "mermaid-1.png").read_bytes() == b"existing-asset",
            "existing mermaid-1.png preserved",
        )
        check((dest / "mix" / "mermaid-2.png").is_file(), "rendered diagram written to mermaid-2.png")
        post_html = (dest / "mix" / "index.html").read_text()
        check('src="mermaid-2.png"' in post_html, "rendered diagram uses non-colliding name")


def test_mermaid_real_render() -> None:
    with tempfile.TemporaryDirectory() as d:
        out = Path(d) / "diagram.png"
        bb.render_mermaid_png("flowchart LR\n  A[One] --> B[Two]\n", out)
        check(out.is_file(), "mmdc wrote PNG")
        w, h = bb.read_png_dimensions(out)
        check(w > 0 and h > 0, f"valid PNG dimensions: {w}x{h}")


def test_catalog_loads_whbiab() -> None:
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / "posts").mkdir()
        (root / "posts" / "pasta.md").write_text("# Pasta\n\nHello.\n")
        dest = root / "out"
        bb.build(root, dest)
        script = (dest / "whbiab.js").read_text()
        check("storage.googleapis.com/wehadababyitsaboy" in script, "script copied")
        index = (dest / "index.html").read_text()
        check(
            '<script src="whbiab.js" data-app="posts"></script>' in index,
            "index tag",
        )
        post = (dest / "pasta" / "index.html").read_text()
        check(
            '<script src="../whbiab.js" data-app="posts-pasta"></script>' in post,
            "post tag",
        )
        check("whbiab" not in (dest / "feed.xml").read_text(), "feed has no tracker")


def main() -> None:
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    for t in tests:
        t()
        print(f"ok - {t.__name__}")
    print(f"\n{len(tests)} tests passed")


if __name__ == "__main__":
    main()
