/**
 * Content-search overlay: a modal grep across file *contents* (as opposed to the
 * command palette, which matches file *names*). Results stream in grouped by file
 * as the worker-backed client (see contentSearchClient.js) scans, and each match
 * line opens the file at that line — reusing the viewer's line-targeting from the
 * deep-link work.
 *
 * Owns its own UI state and restores focus to its trigger on close, mirroring the
 * command palette.
 */
import { el, debounce } from './dom.js';

const DEBOUNCE_MS = 180;
// Cap rendered rows so a broad query can't build an enormous DOM (the client also
// caps total matches; this is the view-side guard).
const MAX_RENDERED = 500;

/**
 * @param {{state: object, dom: Record<string, HTMLElement>, contentSearch: object, openFile: Function}} ctx
 */
export function createContentSearch(ctx) {
  const { state, dom } = ctx;
  let activeSignal = null; // { aborted } for the in-flight search
  let rows = []; // flat, navigable list of { el, path, line }
  let activeIndex = -1;
  let rendered = 0;
  let truncatedDom = false;

  const runDebounced = debounce(run, DEBOUNCE_MS);

  dom.contentSearchInput.addEventListener('input', runDebounced);
  dom.contentSearchInput.addEventListener('keydown', onKey);
  dom.csRegex.addEventListener('change', run);
  dom.csCase.addEventListener('change', run);
  // closedby="any" dismisses the modal on Esc and on a click outside it. Safari
  // lacks closedby, so there detect an outside pointer press and release instead.
  if (!('closedBy' in HTMLDialogElement.prototype)) {
    let pressedOutside = false;
    const outside = (event) => {
      const r = dom.contentSearch.getBoundingClientRect();
      return (
        event.clientX < r.left ||
        event.clientX > r.right ||
        event.clientY < r.top ||
        event.clientY > r.bottom
      );
    };
    dom.contentSearch.addEventListener('pointerdown', (event) => {
      pressedOutside = outside(event);
    });
    dom.contentSearch.addEventListener('pointerup', (event) => {
      if (pressedOutside && outside(event)) { close(); }
    });
  }

  // Fires however the dialog closes (Esc, outside click, or close()), so the
  // in-flight search is abandoned in every case.
  dom.contentSearch.addEventListener('close', () => {
    if (activeSignal) { activeSignal.aborted = true; }
  });

  function isOpen() {
    return dom.contentSearch.open;
  }

  function open() {
    if (!state.source) { return; }
    dom.contentSearch.showModal();
    dom.contentSearchInput.focus();
    dom.contentSearchInput.select();
    // Warm the trigram index up front so the first keystroke is fast. Building is
    // a one-time cost per repo content state; afterwards it's loaded from memory
    // or IndexedDB. Only surface a status when a build actually has to happen.
    warmIndex();
    run(); // re-run any retained query so reopening shows current results
  }

  function indexKey() {
    return typeof ctx.contentIndexKey === 'function' ? ctx.contentIndexKey() : {};
  }

  async function warmIndex() {
    const key = indexKey();
    if (!key || ctx.contentSearch.hasIndex(key.repoId, key.oid)) { return; }
    // If the query box already has text, run() shows its own status; don't fight
    // it. Otherwise surface a lightweight "building" note while it warms.
    const quiet = Boolean(dom.contentSearchInput.value.trim());
    await ctx.contentSearch.prepareIndex({
      ...key,
      files: state.files,
      readFile: (path) => state.source.readFile(path),
      onStatus: (info) => {
        if (!quiet && isOpen() && info.phase === 'building') { setStatus(indexingText(info)); }
      },
    });
  }

  function indexingText(info) {
    if (info && info.total) { return `Building search index… ${info.processed}/${info.total}`; }
    return 'Building search index…';
  }

  function close() {
    // The 'close' listener abandons the in-flight search, and the native modal
    // returns focus to the opener.
    dom.contentSearch.close();
  }

  function queryOptions() {
    return { regex: dom.csRegex.checked, caseSensitive: dom.csCase.checked };
  }

  function resetResults() {
    rows = [];
    activeIndex = -1;
    rendered = 0;
    truncatedDom = false;
    dom.contentSearchResults.replaceChildren();
    dom.contentSearchEmpty.hidden = true;
  }

  async function run() {
    if (!state.source) { return; }
    // Supersede any search still in flight.
    if (activeSignal) { activeSignal.aborted = true; }
    const signal = { aborted: false };
    activeSignal = signal;

    const query = dom.contentSearchInput.value;
    resetResults();
    if (!query.trim()) {
      setStatus('');
      return;
    }
    setStatus('Searching…');

    const summary = await ctx.contentSearch.search(state.files, query, queryOptions(), {
      ...indexKey(),
      readFile: (path) => state.source.readFile(path),
      onResult: (result) => {
        if (!signal.aborted) { appendResult(result); }
      },
      onProgress: (processed, total) => {
        if (!signal.aborted) { setStatus(`Searching… ${processed}/${total}`); }
      },
      onStatus: (info) => {
        // Shown only while the one-time index build runs; once it's cached,
        // subsequent searches skip straight to the candidate scan.
        if (!signal.aborted && info.phase === 'building') { setStatus(indexingText(info)); }
      },
      signal,
    });

    if (signal.aborted) { return; }
    showSummary(summary);
  }

  function showSummary(summary) {
    if (summary.error) {
      setStatus(`Invalid pattern: ${summary.error}`, true);
      return;
    }
    if (summary.matches === 0) {
      setStatus('');
      dom.contentSearchEmpty.hidden = false;
      return;
    }
    const files = `${summary.files} file${summary.files === 1 ? '' : 's'}`;
    const hits = `${summary.matches} match${summary.matches === 1 ? '' : 'es'}`;
    const capped = summary.truncated || truncatedDom ? ' · showing first results' : '';
    setStatus(`${hits} in ${files}${capped}`);
  }

  function setStatus(text, isError = false) {
    dom.contentSearchStatus.textContent = text;
    dom.contentSearchStatus.classList.toggle('error', isError);
  }

  function appendResult({ path, matches }) {
    if (rendered >= MAX_RENDERED) {
      truncatedDom = true;
      return;
    }
    const group = el('div', 'cs-file');
    const head = el('button', 'cs-file-head');
    head.type = 'button';
    head.appendChild(el('span', 'cs-file-path', path));
    head.appendChild(el('span', 'cs-file-count', String(matches.length)));
    head.addEventListener('click', () => openAt(path, matches[0].line));
    group.appendChild(head);

    for (const match of matches) {
      if (rendered >= MAX_RENDERED) {
        truncatedDom = true;
        break;
      }
      const row = el('button', 'cs-line');
      row.type = 'button';
      row.appendChild(el('span', 'cs-line-no', String(match.line)));
      row.appendChild(highlightPreview(match.text, match.ranges));
      const index = rows.length;
      row.addEventListener('click', () => {
        activeIndex = index;
        openAt(path, match.line);
      });
      group.appendChild(row);
      rows.push({ el: row, path, line: match.line });
      rendered += 1;
    }
    dom.contentSearchResults.appendChild(group);
  }

  /** Build the line preview with the matched spans wrapped for highlighting. */
  function highlightPreview(text, ranges) {
    const span = el('span', 'cs-line-text');
    if (!ranges || ranges.length === 0) {
      span.textContent = text;
      return span;
    }
    let cursor = 0;
    for (const [start, end] of ranges) {
      if (start > cursor) { span.appendChild(document.createTextNode(text.slice(cursor, start))); }
      span.appendChild(el('span', 'cs-hit', text.slice(start, end)));
      cursor = end;
    }
    if (cursor < text.length) { span.appendChild(document.createTextNode(text.slice(cursor))); }
    return span;
  }

  function openAt(path, line) {
    ctx.openFile(path, { lines: { start: line, end: line } });
    close();
  }

  function setActive(index) {
    if (rows.length === 0) { return; }
    if (activeIndex >= 0 && rows[activeIndex]) { rows[activeIndex].el.classList.remove('active'); }
    activeIndex = Math.max(0, Math.min(index, rows.length - 1));
    const entry = rows[activeIndex];
    entry.el.classList.add('active');
    entry.el.scrollIntoView({ block: 'nearest' });
  }

  function onKey(event) {
    if (event.key === 'ArrowDown') {
      event.preventDefault();
      setActive(activeIndex + 1);
    } else if (event.key === 'ArrowUp') {
      event.preventDefault();
      setActive(activeIndex - 1);
    } else if (event.key === 'Enter') {
      event.preventDefault();
      const entry = rows[activeIndex] || rows[0];
      if (entry) { openAt(entry.path, entry.line); }
    }
  }

  return { open, close, isOpen, run };
}
