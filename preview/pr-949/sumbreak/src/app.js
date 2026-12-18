import {
  applyMove,
  countTiles,
  formatSeed,
  formatTile,
  parseLevel,
  parseSeed,
} from './sumbreak.js';
import {
  canMergeAt,
  findHint,
  isSolved,
  isStuck,
  mergePreview,
  replayMoves,
} from './game.js';

const DEFAULT_LEVEL = 'easy';
const STORAGE_KEY = 'sumbreak:v1';
const LEVEL_NAMES = {easy: 'Easy', medium: 'Medium', hard: 'Hard'};
const WIN_DIALOG_DELAY_MS = 850;
const DRAG_THRESHOLD_PX = 8;

const boardEl = document.querySelector('#board');
const cellsEl = document.querySelector('#cells');
const hintsSvg = document.querySelector('#hints');
const hintArrow = document.querySelector('#hint-arrow');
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
  board: [],
  moves: [],
  hint: null,
  hints: 0,
  elapsed: 0,
  startedAt: null,
  solved: false,
  selected: -1,
  cursor: 0,
  lastMerged: -1,
};
let cells = [];
let loadToken = 0;
let drag = null;
let prefetched = null;

// Puzzles by key, as promises. The foreground worker builds the puzzle on
// screen and the background worker builds the next one.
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
    moves: state.moves,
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

function tileColor(tile) {
  if (tile.type === 'add') {
    return 'var(--wild-add)';
  }
  if (tile.type === 'mul') {
    return 'var(--wild-mul)';
  }
  const bucket = Math.min(7, Math.max(0, Math.floor(Math.log2(tile.value))));
  return `var(--t${bucket})`;
}

function tileScale(tile) {
  if (tile.type !== 'num') {
    return '78%';
  }
  const step = Math.min(7, Math.max(0, Math.floor(Math.log2(tile.value))));
  return `${74 + step * 2.5}%`;
}

function buildBoard() {
  const {size} = state.puzzle;
  boardEl.style.setProperty('--n', String(size));
  boardEl.classList.remove('won', 'stuck');
  hintsSvg.setAttribute('viewBox', `0 0 ${size} ${size}`);
  cells = [];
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
      row.append(cell);
      cells.push(cell);
    }
    rows.push(row);
  }
  cellsEl.replaceChildren(...rows);
}

function statusText(preview, stuck) {
  const {board, moves} = state;
  if (state.solved) {
    const finalTile = board.find((t) => t !== null);
    return `Solved on ${formatTile(finalTile)} in ${formatTime(elapsedMs())}.`;
  }
  if (preview) {
    return preview.text;
  }
  if (stuck) {
    return 'No more merges. Use Undo or Clear to try another order.';
  }
  const left = countTiles(board);
  if (moves.length === 0) {
    return `${left} tiles. Drag matching neighbors together.`;
  }
  return `${left} ${left === 1 ? 'tile' : 'tiles'} left.`;
}

function render() {
  const {puzzle, board, hint, selected} = state;
  const {size} = puzzle;
  const stuck = isStuck(size, board);
  const activeSource = drag?.moved ? drag.from : selected;
  const hoverTarget = drag?.moved ? drag.over : -1;
  const preview = activeSource >= 0 && hoverTarget >= 0 &&
      hoverTarget !== activeSource ?
      mergePreview(size, board, activeSource, hoverTarget) : null;

  boardEl.classList.toggle('stuck', stuck);

  for (let i = 0; i < cells.length; i += 1) {
    const cell = cells[i];
    const tile = board[i];
    const r = Math.floor(i / size);
    const c = i % size;

    cell.classList.toggle('empty', !tile);
    cell.classList.toggle('selected', !drag?.moved && i === selected);
    cell.classList.toggle('dragging', Boolean(drag?.moved && i === drag.from));
    cell.classList.toggle('valid-target',
        activeSource >= 0 && i !== activeSource &&
        canMergeAt(size, board, activeSource, i));
    cell.classList.toggle('hover-valid',
        Boolean(preview?.valid && i === hoverTarget));
    cell.classList.toggle('hover-invalid',
        Boolean(preview && !preview.valid && i === hoverTarget));
    cell.classList.toggle('hint-from', hint?.rule === 'move' && hint.from === i);
    cell.classList.toggle('hint-to', hint?.rule === 'move' && hint.to === i);
    cell.classList.toggle('focused', i === state.cursor);
    cell.classList.toggle('just-merged', i === state.lastMerged);

    if (tile) {
      let tileEl = cell.firstElementChild;
      if (!tileEl) {
        tileEl = document.createElement('div');
        cell.append(tileEl);
      }
      const label = formatTile(tile);
      tileEl.className = 'tile';
      if (tile.type !== 'num') {
        tileEl.classList.add('wild');
      }
      if (label.length >= 3) {
        tileEl.classList.add('digits-3');
      }
      tileEl.textContent = label;
      tileEl.style.setProperty('--tile-bg', tileColor(tile));
      tileEl.style.setProperty('--tile-scale', tileScale(tile));
      if (drag?.moved && i === drag.from) {
        tileEl.style.setProperty('--dx', `${drag.dx}px`);
        tileEl.style.setProperty('--dy', `${drag.dy}px`);
      } else {
        tileEl.style.removeProperty('--dx');
        tileEl.style.removeProperty('--dy');
      }
    } else if (cell.firstElementChild) {
      cell.replaceChildren();
    }

    const parts = [`Row ${r + 1}`, `column ${c + 1}`];
    parts.push(tile ? formatTile(tile) : 'empty');
    cell.setAttribute('aria-label', parts.join(', '));
  }

  if (hint?.rule === 'move') {
    const x1 = (hint.from % size) + 0.5;
    const y1 = Math.floor(hint.from / size) + 0.5;
    const x2 = (hint.to % size) + 0.5;
    const y2 = Math.floor(hint.to / size) + 0.5;
    const dx = x2 - x1;
    const dy = y2 - y1;
    hintArrow.setAttribute('x1', String(x1 + dx * 0.16));
    hintArrow.setAttribute('y1', String(y1 + dy * 0.16));
    hintArrow.setAttribute('x2', String(x2 - dx * 0.22));
    hintArrow.setAttribute('y2', String(y2 - dy * 0.22));
    hintArrow.setAttribute('visibility', 'visible');
  } else {
    hintArrow.setAttribute('visibility', 'hidden');
  }

  boardEl.setAttribute('aria-activedescendant', `cell-${state.cursor}`);
  const showHint = !preview && Boolean(hint);
  messageEl.textContent = showHint ? hint.text : statusText(preview, stuck);
  messageEl.classList.toggle('hint', showHint);
  messageEl.classList.toggle('stuck', !showHint && !preview && stuck);
  undoButton.disabled = state.solved || state.moves.length === 0;
  undoButton.classList.toggle('attention',
      !state.solved && (stuck || hint?.rule === 'undo'));
  clearButton.disabled = state.solved || state.moves.length === 0;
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
      Array.isArray(saved.moves);
  const replayed = resume ? replayMoves(puzzle, saved.moves) :
      {board: puzzle.board.slice(), moves: []};
  Object.assign(state, {
    puzzle,
    board: replayed.board,
    moves: replayed.moves,
    hint: null,
    hints: resume ? saved.hints ?? 0 : 0,
    elapsed: resume ? saved.elapsed ?? 0 : 0,
    startedAt: null,
    solved: isSolved(replayed.board),
    selected: -1,
    cursor: 0,
    lastMerged: -1,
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
  const finalTile = state.board.find((t) => t !== null);
  wonText.textContent = `${LEVEL_NAMES[state.level]} (${formatTile(finalTile)}). ` +
      `Solved in ${formatTime(elapsedMs())} with ${used}.`;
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

function commitMove(from, to) {
  const next = applyMove(state.puzzle.size, state.board, from, to);
  if (!next) {
    return false;
  }
  state.board = next;
  state.moves = [...state.moves, [from, to]];
  state.hint = null;
  state.selected = -1;
  state.cursor = to;
  state.lastMerged = to;
  if (isSolved(next)) {
    state.solved = true;
    celebrate();
  }
  render();
  save();
  return true;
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
  if (cell < 0 || !state.board[cell]) {
    state.selected = -1;
    render();
    return;
  }
  boardEl.setPointerCapture(event.pointerId);
  state.cursor = cell;
  state.lastMerged = -1;
  drag = {
    pointerId: event.pointerId,
    from: cell,
    over: cell,
    startX: event.clientX,
    startY: event.clientY,
    dx: 0,
    dy: 0,
    moved: false,
  };
});

boardEl.addEventListener('pointermove', (event) => {
  if (!drag || event.pointerId !== drag.pointerId) {
    return;
  }
  const dx = event.clientX - drag.startX;
  const dy = event.clientY - drag.startY;
  if (!drag.moved && Math.hypot(dx, dy) < DRAG_THRESHOLD_PX) {
    return;
  }
  drag.moved = true;
  drag.dx = dx;
  drag.dy = dy;
  const cell = cellAt(event.clientX, event.clientY);
  drag.over = cell;
  if (cell >= 0) {
    state.cursor = cell;
  }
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
  if (finished.moved) {
    if (finished.over >= 0 && finished.over !== finished.from) {
      if (commitMove(finished.from, finished.over)) {
        return;
      }
    }
    render();
    return;
  }
  // Tap behavior: select a tile, or merge into a valid neighbor of the
  // currently selected tile.
  const cell = finished.from;
  if (state.selected === cell) {
    state.selected = -1;
    render();
  } else if (state.selected >= 0 &&
      canMergeAt(state.puzzle.size, state.board, state.selected, cell)) {
    commitMove(state.selected, cell);
  } else {
    state.selected = cell;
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
  if (event.key === 'Escape' && state.selected >= 0) {
    state.selected = -1;
    event.preventDefault();
    render();
    return;
  }
  if (event.key === 'Backspace' || event.key === 'Delete') {
    event.preventDefault();
    undoMove();
    return;
  }
  if (event.key === 'Enter' || event.key === ' ') {
    event.preventDefault();
    const cell = state.cursor;
    if (!state.board[cell]) {
      state.selected = -1;
      render();
      return;
    }
    if (state.selected === cell) {
      state.selected = -1;
      render();
    } else if (state.selected >= 0 &&
        canMergeAt(size, state.board, state.selected, cell)) {
      commitMove(state.selected, cell);
    } else {
      state.selected = cell;
      render();
    }
  }
});

function undoMove() {
  if (!playable() || state.moves.length === 0) {
    return;
  }
  const nextMoves = state.moves.slice(0, -1);
  const replayed = replayMoves(state.puzzle, nextMoves);
  state.board = replayed.board;
  state.moves = replayed.moves;
  state.hint = null;
  state.selected = -1;
  state.lastMerged = -1;
  render();
  save();
}

undoButton.addEventListener('click', undoMove);

clearButton.addEventListener('click', () => {
  if (!playable() || state.moves.length === 0) {
    return;
  }
  state.board = state.puzzle.board.slice();
  state.moves = [];
  state.hint = null;
  state.selected = -1;
  state.lastMerged = -1;
  render();
  save();
});

hintButton.addEventListener('click', () => {
  if (!playable() || state.hint) {
    return;
  }
  state.hint = findHint(state.puzzle, state.board, state.moves);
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
