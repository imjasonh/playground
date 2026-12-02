# Mermaid Diagrams in Blog Posts

Posts in this playground can now include [Mermaid](https://mermaid.js.org/) diagrams using standard ```` ```mermaid ```` fenced code blocks. At build time, `build-blog.py` extracts each block, renders it to a high-DPI PNG with `mermaid-cli`, and embeds the image directly in both the HTML page and the RSS feed.

## A small diagram

Compact diagrams render inline at their natural size without needing a separate view:

```mermaid
flowchart LR
    MD[Markdown] --> MMDC[mermaid-cli] --> PNG[Embedded PNG]
```

## A large diagram

When a diagram is wider or taller than the reading column, it scales down to fit the page and becomes clickable so you can open the full-resolution PNG in a new tab.

```mermaid
sequenceDiagram
    autonumber
    participant Author
    participant GitHub as GitHub Repo
    participant Actions as GitHub Actions
    participant Builder as build-blog.py
    participant Chrome as mermaid-cli
    participant Pages as GitHub Pages
    participant Reader

    Author->>GitHub: Push posts/*.md with fenced mermaid blocks
    GitHub->>Actions: Trigger preview or deploy workflow
    Actions->>Builder: Run build-blog.py --out dist/posts
    loop For each mermaid code fence
        Builder->>Chrome: Render diagram source to 2x PNG
        Chrome-->>Builder: mermaid-N.png (width x height)
        Builder->>Builder: Wrap large diagrams in target="_blank" link
    end
    Builder-->>Actions: HTML pages, PNGs, index.json, feed.xml
    Actions->>Pages: Publish site to gh-pages
    Reader->>Pages: Open blog post
    Pages-->>Reader: Rendered post with embedded PNG diagrams
    Reader->>Pages: Click large diagram
    Pages-->>Reader: Full-resolution PNG in a new tab
```

## Another diagram type

Mermaid supports flowcharts, sequence diagrams, state diagrams, entity-relationship diagrams, and more. Here is a state diagram showing how a diagram is classified at build time:

```mermaid
stateDiagram-v2
    [*] --> Extracted: Find ```mermaid fence
    Extracted --> Rendered: Render 2x PNG via mmdc
    Rendered --> Measured: Read PNG IHDR dimensions
    Measured --> Inline: Logical size <= 600px
    Measured --> Clickable: Logical width or height > 600px
    Inline --> [*]
    Clickable --> [*]: Wrap in target="_blank" link
```
