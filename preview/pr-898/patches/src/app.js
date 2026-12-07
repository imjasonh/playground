import {formatSeed, parseLevel, parseSeed} from './patches.js';
import {
  coveredCells,
  evaluateRect,
  findHint,
  isSolved,
  patchAt,
  placePatch,
  rectFromCells,
  removePatch,
  replayPatches,
} from './game.js';

const DEFAULT_LEVEL = 'easy';
const STORAGE_KEY = 'patches:v1';
const LEVEL_NAMES = {easy: 'Easy', medium: 'Medium', hard: 'Hard'};
// Leaves time for the clue chips to pop before the dialog covers them.
const WIN_DIALOG_DELAY_MS = 900;

const boardEl = document.querySelector('#board');
const cellsEl = document.querySelector('#cells');
const cluesEl = document.querySelector('#clues');
const previewEl = document.querySelector('#preview');
const hintBoxEl = document.querySelector('#hint-box');
const infoEl = document.querySelector('#info');
const timerEl = document.querySelector('#timer');
const messageEl = document.querySelector('#message');
const levelInputs = [...document.querySelectorAll('input[name="level"]')];
const undoButton = document.querySelector('#undo');
const clearButton = document.querySelector('#clear');
const hintButton = document.querySelector('#hint');
const newButton = document.querySelector('#new');
const wonDialog = document.querySelector('#won');
const wonText = document.querySelector('#won-text');
const reducedMotion = window.matchMedia('(prefers-reduced-motion: reduce)');

const state = {
  level: DEFAULT_LEVEL,
  puzzle: null,
  placed: [],
  history: [],
  hint: null,
  hints: 0,
  elapsed: 0,
  startedAt: null,
  solved: false,
  cursor: 0,
  anchor: null,
};
let cells = [];
let clueEls = [];
let loadToken = 0;
let drag = null;
let prefetched = null;

// Puzzles by key, as promises. The foreground worker builds the puzzle on
// screen and the background worker builds the next one, so a slow background
// build never holds up the board.
const puzzles = new Map();
const resolvers = new Map();
const workers = {foreground: null, background: null};
const busy = {foreground: new Set(), background: new Set()};

function startWorker(lane) {
  const worker = new Worker(new URL('./worker.js', import.meta.url),
      {type: 'module'});
  worker.addEventListener('message', (event) => {
    const {key, puzzle} = event.data;
    busy[lane].delete(key);
    resolvers.get(key)?.(puzzle);
    resolvers.delete(key);
  });
  workers[lane] = worker;
}

function puzzleKey(level, seed) {
  return `${level}:${formatSeed(seed)}`;
}

function requestPuzzle(level, seed, lane) {
  const key = puzzleKey(level, seed);
  if (puzzles.has(key)) {
    return puzzles.get(key);
  }
  if (lane === 'foreground' && busy.foreground.size > 0) {
    workers.foreground.terminate();
    for (const stale of busy.foreground) {
      puzzles.delete(stale);
      resolvers.delete(stale);
    }
    busy.foreground.clear();
    startWorker(lane);
  }
  if (!workers[lane]) {
    startWorker(lane);
  }
  const promise = new Promise((resolve) => {
    resolvers.set(key, resolve);
  });
  puzzles.set(key, promise);
  busy[lane].add(key);
  workers[lane].postMessage({key, level, seed});
  return promise;
}

function randomSeed() {
  return crypto.getRandomValues(new Uint32Array(1))[0];
}

function prefetch() {
  prefetched = {level: state.level, seed: randomSeed()};
  requestPuzzle(prefetched.level, prefetched.seed, 'background');
  const keep = new Set([
    puzzleKey(state.level, state.puzzle.seed),
    puzzleKey(prefetched.level, prefetched.seed),
  ]);
  for (const key of puzzles.keys()) {
    if (!keep.has(key)) {
      puzzles.delete(key);
    }
  }
}

function loadSaved() {
  try {
    return JSON.parse(localStorage.getItem(STORAGE_KEY)) ?? {};
  } catch {
    return {};
  }
}

function save() {
  if (!state.puzzle) {
    return;
  }
  const saved = {
    level: state.level,
    seed: formatSeed(state.puzzle.seed),
    placed: state.placed,
    elapsed: Math.round(elapsedMs()),
    hints: state.hints,
    solved: state.solved,
  };
  try {
    localStorage.setItem(STORAGE_KEY, JSON.stringify(saved));
  } catch {
    // Storage can be full or turned off; the puzzle still plays.
  }
}

function elapsedMs() {
  const running = state.startedAt === null ?
      0 : performance.now() - state.startedAt;
  return state.elapsed + running;
}

function startTimer() {
  if (state.puzzle && state.startedAt === null && !state.solved &&
      !document.hidden) {
    state.startedAt = performance.now();
  }
}

function stopTimer() {
  state.elapsed = elapsedMs();
  state.startedAt = null;
}

function formatTime(ms) {
  const seconds = Math.floor(ms / 1000);
  const minutes = Math.floor(seconds / 60);
  const rest = String(seconds % 60).padStart(2, '0');
  if (minutes < 60) {
    return `${minutes}:${rest}`;
  }
  const hours = Math.floor(minutes / 60);
  return `${hours}:${String(minutes % 60).padStart(2, '0')}:${rest}`;
}

function renderTimer() {
  timerEl.textContent = formatTime(elapsedMs());
}

function positionBox(el, size, rect) {
  el.style.left = `${(rect.c / size) * 100}%`;
  el.style.top = `${(rect.r / size) * 100}%`;
  el.style.width = `${(rect.w / size) * 100}%`;
  el.style.height = `${(rect.h / size) * 100}%`;
}

function buildBoard() {
  const {size, clues} = state.puzzle;
  boardEl.style.setProperty('--n', String(size));
  boardEl.classList.remove('won');
  cells = [];
  clueEls = [];
  const rows = [];
  for (let r = 0; r < size; r += 1) {
    const row = document.createElement('div');
    row.className = 'row';
    row.setAttribute('role', 'row');
    for (let c = 0; c < size; c += 1) {
      const i = r * size + c;
      const cell = document.createElement('div');
      cell.className = 'cell';
      cell.id = `cell-${i}`;
      cell.setAttribute('role', 'gridcell');
      cell.classList.toggle('last-col', c === size - 1);
      cell.classList.toggle('last-row', r === size - 1);
      row.append(cell);
      cells.push(cell);
    }
    rows.push(row);
  }
  for (const clue of clues) {
    const chip = document.createElement('div');
    chip.className = `clue shape-${clue.shape}`;
    chip.textContent = clue.area > 0 ? String(clue.area) : '';
    chip.style.gridArea = `${clue.row + 1} / ${clue.col + 1}`;
    chip.style.setProperty('--clue-bg', `var(--r${clue.color})`);
    chip.style.setProperty('--order', String(clue.id));
    clueEls.push(chip);
  }
  cellsEl.replaceChildren(...rows);
  cluesEl.replaceChildren(...clueEls);
}

function activeSelection() {
  if (drag && (drag.moved || drag.existingClueId < 0)) {
    const rect = rectFromCells(state.puzzle.size, drag.startCell,
        drag.currentCell);
    const evalResult = evaluateRect(state.puzzle, state.placed, rect);
    return {rect, evalResult};
  }
  if (state.anchor !== null) {
    const rect = rectFromCells(state.puzzle.size, state.anchor, state.cursor);
    const evalResult = evaluateRect(state.puzzle, state.placed, rect);
    return {rect, evalResult};
  }
  return null;
}

function selectionMessage(rect, evalResult) {
  const area = rect.w * rect.h;
  const dims = `${rect.w}×${rect.h} (${area})`;
  if (evalResult.valid) {
    return `${dims} — release to place.`;
  }
  if (evalResult.reason === 'overlap') {
    return `${dims} — overlaps another patch.`;
  }
  if (evalResult.reason === 'multi-clue') {
    return `${dims} — holds more than one clue.`;
  }
  if (evalResult.reason === 'no-clue') {
    return `${dims} — include one clue.`;
  }
  if (evalResult.reason === 'wrong-area') {
    return `${dims} — needs ${evalResult.clue.area} cells.`;
  }
  if (evalResult.reason === 'wrong-shape') {
    return `${dims} — needs a ${evalResult.clue.shape} patch.`;
  }
  return dims;
}

function statusText(selection) {
  const {puzzle, placed} = state;
  if (state.solved) {
    return `Solved in ${formatTime(elapsedMs())}.`;
  }
  if (selection) {
    return selectionMessage(selection.rect, selection.evalResult);
  }
  const totalCells = puzzle.size * puzzle.size;
  const covered = coveredCells(placed);
  if (placed.length === 0) {
    return 'Drag across the grid to draw a patch.';
  }
  return `${placed.length} of ${puzzle.clues.length} patches · ` +
      `${covered} of ${totalCells} cells.`;
}

function clueLabel(clue) {
  const shape = clue.shape === 'any' ? 'any shape' : clue.shape;
  return clue.area > 0 ? `clue ${clue.area} ${shape}` : `clue ${shape}`;
}

function render() {
  const {puzzle, placed, hint} = state;
  const {size, clues} = puzzle;
  const owner = new Int16Array(size * size).fill(-1);
  const placedIds = new Set();
  for (const patch of placed) {
    placedIds.add(patch.clueId);
    for (let r = patch.r; r < patch.r + patch.h; r += 1) {
      for (let c = patch.c; c < patch.c + patch.w; c += 1) {
        owner[r * size + c] = patch.clueId;
      }
    }
  }
  const clueByCell = new Map(clues.map((c) => [c.row * size + c.col, c]));
  const wrongClueId = hint?.rule === 'wrong' ? hint.clueId : -1;

  for (let i = 0; i < cells.length; i += 1) {
    const r = Math.floor(i / size);
    const c = i % size;
    const cell = cells[i];
    const id = owner[i];
    const hasPatch = id >= 0;
    const isWrong = hasPatch && id === wrongClueId;
    if (hasPatch && !isWrong) {
      cell.style.setProperty('--patch-bg', `var(--r${clues[id].color})`);
    } else {
      cell.style.removeProperty('--patch-bg');
    }
    const topDiff = hasPatch && r > 0 && owner[i - size] !== id;
    const leftDiff = hasPatch && c > 0 && owner[i - 1] !== id;
    const rightDiff = c < size - 1 &&
        ((hasPatch && owner[i + 1] !== id) ||
        (!hasPatch && owner[i + 1] >= 0));
    const bottomDiff = r < size - 1 &&
        ((hasPatch && owner[i + size] !== id) ||
        (!hasPatch && owner[i + size] >= 0));
    cell.classList.toggle('edge-top', topDiff);
    cell.classList.toggle('edge-left', leftDiff);
    cell.classList.toggle('edge-right', rightDiff);
    cell.classList.toggle('edge-bottom', bottomDiff);
    cell.classList.toggle('wrong', isWrong);
    cell.classList.toggle('focused', i === state.cursor);

    const parts = [`Row ${r + 1}`, `column ${c + 1}`];
    const clue = clueByCell.get(i);
    if (clue) {
      parts.push(clueLabel(clue));
    }
    if (hasPatch) {
      parts.push('covered');
    }
    cell.setAttribute('aria-label', parts.join(', '));
  }

  for (let i = 0; i < clueEls.length; i += 1) {
    clueEls[i].classList.toggle('placed', placedIds.has(clues[i].id));
  }

  const selection = activeSelection();
  if (selection) {
    const {rect, evalResult} = selection;
    previewEl.hidden = false;
    positionBox(previewEl, size, rect);
    previewEl.classList.toggle('valid', evalResult.valid);
    previewEl.classList.toggle('invalid',
        evalResult.reason === 'overlap' || evalResult.reason === 'multi-clue');
    if (evalResult.clue) {
      previewEl.style.setProperty('--preview-bg',
          `var(--r${evalResult.clue.color})`);
    } else {
      previewEl.style.removeProperty('--preview-bg');
    }
  } else {
    previewEl.hidden = true;
  }

  if (hint) {
    hintBoxEl.hidden = false;
    positionBox(hintBoxEl, size, hint.rect);
    hintBoxEl.classList.toggle('wrong', hint.rule === 'wrong');
  } else {
    hintBoxEl.hidden = true;
  }

  boardEl.setAttribute('aria-activedescendant', `cell-${state.cursor}`);
  messageEl.textContent = selection ? statusText(selection) :
      (hint?.text ?? statusText(null));
  messageEl.classList.toggle('hint', !selection && Boolean(hint));
  undoButton.disabled = state.solved || state.history.length === 0;
  clearButton.disabled = state.solved || placed.length === 0;
  hintButton.disabled = state.solved;
  renderTimer();
}

async function showPuzzle(level, seed, historyMode) {
  const url = new URL(window.location.href);
  url.searchParams.set('level', level);
  url.searchParams.set('seed', formatSeed(seed));
  if (historyMode === 'push') {
    window.history.pushState(null, '', url);
  } else {
    window.history.replaceState(null, '', url);
  }
  if (state.puzzle) {
    stopTimer();
    save();
  }
  state.level = level;
  for (const input of levelInputs) {
    input.checked = input.value === level;
  }
  infoEl.textContent = LEVEL_NAMES[level];
  wonDialog.close();
  loadToken += 1;
  const token = loadToken;
  boardEl.setAttribute('aria-busy', 'true');
  const puzzle = await requestPuzzle(level, seed, 'foreground');
  if (token !== loadToken) {
    return;
  }
  const saved = loadSaved();
  const resume = saved.level === level && saved.seed === formatSeed(seed) &&
      Array.isArray(saved.placed);
  const placed = resume ? replayPatches(puzzle, saved.placed) : [];
  Object.assign(state, {
    puzzle,
    placed,
    history: [],
    hint: null,
    hints: resume ? saved.hints ?? 0 : 0,
    elapsed: resume ? saved.elapsed ?? 0 : 0,
    startedAt: null,
    solved: isSolved(puzzle, placed),
    cursor: 0,
    anchor: null,
  });
  drag = null;
  infoEl.textContent = `${LEVEL_NAMES[level]} · ${puzzle.size}×${puzzle.size}`;
  buildBoard();
  boardEl.classList.toggle('won', state.solved);
  boardEl.setAttribute('aria-busy', 'false');
  startTimer();
  render();
  save();
  prefetch();
}

function showPuzzleFromUrl() {
  const params = new URLSearchParams(window.location.search);
  const saved = loadSaved();
  let level = parseLevel(params.get('level'));
  let seed = parseSeed(params.get('seed'));
  if (!level && seed === null && parseLevel(saved.level) &&
      parseSeed(saved.seed) !== null) {
    level = saved.level;
    seed = parseSeed(saved.seed);
  }
  showPuzzle(level ?? DEFAULT_LEVEL, seed ?? randomSeed(), 'replace');
}

function newPuzzle(level) {
  const ready = prefetched?.level === level;
  showPuzzle(level, ready ? prefetched.seed : randomSeed(), 'push');
}

function celebrate() {
  stopTimer();
  boardEl.classList.add('won');
  const {hints} = state;
  const used = hints === 0 ? 'no hints' :
      `${hints} ${hints === 1 ? 'hint' : 'hints'}`;
  wonText.textContent = `${LEVEL_NAMES[state.level]}. Solved in ` +
      `${formatTime(elapsedMs())} with ${used}.`;
  const token = loadToken;
  setTimeout(() => {
    if (token === loadToken && state.solved) {
      wonDialog.showModal();
    }
  }, reducedMotion.matches ? 0 : WIN_DIALOG_DELAY_MS);
}

function playable() {
  return state.puzzle !== null && !state.solved &&
      boardEl.getAttribute('aria-busy') !== 'true';
}

function commit(after) {
  state.history.push(state.placed);
  state.placed = after;
  state.hint = null;
  if (isSolved(state.puzzle, after)) {
    state.solved = true;
    celebrate();
  }
  render();
  save();
}

function cellAt(x, y) {
  const {size} = state.puzzle;
  const rect = cellsEl.getBoundingClientRect();
  const col = Math.floor((x - rect.left) / rect.width * size);
  const row = Math.floor((y - rect.top) / rect.height * size);
  if (col < 0 || col >= size || row < 0 || row >= size) {
    return -1;
  }
  return row * size + col;
}

boardEl.addEventListener('pointerdown', (event) => {
  if (!event.isPrimary || event.button !== 0 || !playable()) {
    return;
  }
  const cell = cellAt(event.clientX, event.clientY);
  if (cell < 0) {
    return;
  }
  const {size} = state.puzzle;
  const existing = patchAt(state.placed, Math.floor(cell / size), cell % size);
  boardEl.setPointerCapture(event.pointerId);
  state.anchor = null;
  state.cursor = cell;
  drag = {
    pointerId: event.pointerId,
    startCell: cell,
    currentCell: cell,
    moved: false,
    existingClueId: existing ? existing.clueId : -1,
  };
  render();
});

boardEl.addEventListener('pointermove', (event) => {
  if (!drag || event.pointerId !== drag.pointerId) {
    return;
  }
  const cell = cellAt(event.clientX, event.clientY);
  if (cell < 0 || cell === drag.currentCell) {
    return;
  }
  drag.currentCell = cell;
  drag.moved = true;
  state.cursor = cell;
  render();
});

function endDrag(event) {
  if (!drag || event.pointerId !== drag.pointerId) {
    return;
  }
  const finished = drag;
  drag = null;
  if (event.type === 'pointercancel') {
    render();
    return;
  }
  if (!finished.moved && finished.existingClueId >= 0) {
    const next = removePatch(state.placed, finished.existingClueId);
    if (next) {
      commit(next);
      return;
    }
  }
  const rect = rectFromCells(state.puzzle.size, finished.startCell,
      finished.currentCell);
  const next = placePatch(state.puzzle, state.placed, rect);
  if (next) {
    commit(next);
  } else {
    render();
  }
}

boardEl.addEventListener('pointerup', endDrag);
boardEl.addEventListener('pointercancel', endDrag);

const ARROWS = {
  ArrowUp: [-1, 0],
  ArrowDown: [1, 0],
  ArrowLeft: [0, -1],
  ArrowRight: [0, 1],
};

boardEl.addEventListener('keydown', (event) => {
  if (event.defaultPrevented || event.altKey || event.ctrlKey ||
      event.metaKey || !playable()) {
    return;
  }
  const {size} = state.puzzle;
  if (Object.hasOwn(ARROWS, event.key)) {
    const [dr, dc] = ARROWS[event.key];
    const row = Math.max(0, Math.min(size - 1,
        Math.floor(state.cursor / size) + dr));
    const col = Math.max(0, Math.min(size - 1, (state.cursor % size) + dc));
    state.cursor = row * size + col;
    event.preventDefault();
    render();
    return;
  }
  if (event.key === 'Escape' && state.anchor !== null) {
    state.anchor = null;
    event.preventDefault();
    render();
    return;
  }
  if (event.key === 'Backspace' || event.key === 'Delete') {
    event.preventDefault();
    if (state.anchor !== null) {
      state.anchor = null;
      render();
      return;
    }
    const existing = patchAt(state.placed, Math.floor(state.cursor / size),
        state.cursor % size);
    if (existing) {
      const next = removePatch(state.placed, existing.clueId);
      if (next) {
        commit(next);
      }
    }
    return;
  }
  if (event.key === 'Enter' || event.key === ' ') {
    event.preventDefault();
    if (state.anchor === null) {
      const existing = patchAt(state.placed, Math.floor(state.cursor / size),
          state.cursor % size);
      if (existing) {
        const next = removePatch(state.placed, existing.clueId);
        if (next) {
          commit(next);
        }
      } else {
        state.anchor = state.cursor;
        render();
      }
    } else {
      const rect = rectFromCells(size, state.anchor, state.cursor);
      const next = placePatch(state.puzzle, state.placed, rect);
      state.anchor = null;
      if (next) {
        commit(next);
      } else {
        render();
      }
    }
  }
});

undoButton.addEventListener('click', () => {
  if (!playable() || state.history.length === 0) {
    return;
  }
  state.placed = state.history.pop();
  state.hint = null;
  state.anchor = null;
  render();
  save();
});

clearButton.addEventListener('click', () => {
  if (playable() && state.placed.length > 0) {
    state.anchor = null;
    commit([]);
  }
});

hintButton.addEventListener('click', () => {
  if (!playable() || state.hint) {
    return;
  }
  state.hint = findHint(state.puzzle, state.placed);
  if (state.hint) {
    state.hints += 1;
  }
  render();
  save();
});

newButton.addEventListener('click', () => {
  newPuzzle(state.level);
});

for (const input of levelInputs) {
  input.addEventListener('change', () => newPuzzle(input.value));
}

wonDialog.addEventListener('close', () => {
  if (wonDialog.returnValue === 'new') {
    newPuzzle(state.level);
  }
  wonDialog.returnValue = '';
});

document.addEventListener('visibilitychange', () => {
  if (document.hidden) {
    stopTimer();
    save();
  } else {
    startTimer();
  }
});

window.addEventListener('pagehide', save);
window.addEventListener('popstate', showPuzzleFromUrl);
setInterval(renderTimer, 500);
showPuzzleFromUrl();

if ('serviceWorker' in navigator) {
  navigator.serviceWorker.register('sw.js').catch(() => {});
}
