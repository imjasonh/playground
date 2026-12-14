// Sumbreak puzzles. No DOM, so Node can test it.
//
// A Sumbreak board is an n×n grid of tiles. Each cell holds a positive number,
// a wildcard (+k or ×k), or null (empty). The player drags a tile onto an
// orthogonally adjacent neighbor:
//   - Two identical numbers merge into their sum (n + n = 2n).
//   - A number and a wildcard merge into a plain number (n + k or n * k).
//   - Two different numbers or two wildcards cannot merge.
// The source cell becomes empty and nothing slides. The puzzle is solved when
// exactly one number tile remains on the board.

export const LEVELS = {
  easy: {
    size: 3,
    minTiles: 8,
    maxTiles: 9,
    minWildcards: 0,
    maxWildcards: 1,
    allowMul3: false,
    minTraps: 1,
    targets: [16, 24, 32, 48, 64, 96, 128],
  },
  medium: {
    size: 4,
    minTiles: 11,
    maxTiles: 13,
    minWildcards: 2,
    maxWildcards: 3,
    allowMul3: false,
    minTraps: 2,
    targets: [24, 32, 48, 64, 96, 128, 192],
  },
  hard: {
    size: 4,
    minTiles: 14,
    maxTiles: 16,
    minWildcards: 3,
    maxWildcards: 4,
    allowMul3: true,
    minTraps: 3,
    targets: [32, 48, 64, 96, 128, 192, 256],
  },
};

export const LEVEL_NAMES = Object.keys(LEVELS);

const SEARCH_NODES = 12000;

export function makeRandom(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

export function gridNeighbors(size, cell) {
  const row = Math.floor(cell / size);
  const col = cell % size;
  const result = [];
  if (row > 0) {
    result.push(cell - size);
  }
  if (col < size - 1) {
    result.push(cell + 1);
  }
  if (row < size - 1) {
    result.push(cell + size);
  }
  if (col > 0) {
    result.push(cell - 1);
  }
  return result;
}

export function areNeighbors(size, a, b) {
  if (a < 0 || b < 0 || a >= size * size || b >= size * size) {
    return false;
  }
  const dr = Math.abs(Math.floor(a / size) - Math.floor(b / size));
  const dc = Math.abs((a % size) - (b % size));
  return dr + dc === 1;
}

export function formatTile(tile) {
  if (!tile) {
    return '';
  }
  if (tile.type === 'add') {
    return `+${tile.value}`;
  }
  if (tile.type === 'mul') {
    return `×${tile.value}`;
  }
  return String(tile.value);
}

// Returns the resulting number tile when merging a and b, or null if illegal.
export function mergeTiles(a, b) {
  if (!a || !b) {
    return null;
  }
  if (a.type === 'num' && b.type === 'num') {
    return a.value === b.value ? {type: 'num', value: a.value * 2} : null;
  }
  if (a.type === 'num' && b.type === 'add') {
    return {type: 'num', value: a.value + b.value};
  }
  if (a.type === 'add' && b.type === 'num') {
    return {type: 'num', value: b.value + a.value};
  }
  if (a.type === 'num' && b.type === 'mul') {
    return {type: 'num', value: a.value * b.value};
  }
  if (a.type === 'mul' && b.type === 'num') {
    return {type: 'num', value: b.value * a.value};
  }
  return null;
}

export function applyMove(size, board, from, to) {
  if (!areNeighbors(size, from, to)) {
    return null;
  }
  const merged = mergeTiles(board[from], board[to]);
  if (!merged) {
    return null;
  }
  const next = board.slice();
  next[from] = null;
  next[to] = merged;
  return next;
}

export function legalMoves(size, board) {
  const moves = [];
  for (let from = 0; from < board.length; from += 1) {
    if (!board[from]) {
      continue;
    }
    for (const to of gridNeighbors(size, from)) {
      if (board[to] && mergeTiles(board[from], board[to])) {
        moves.push([from, to]);
      }
    }
  }
  return moves;
}

export function countTiles(board) {
  let count = 0;
  for (const tile of board) {
    if (tile) {
      count += 1;
    }
  }
  return count;
}

function oddPart(n) {
  let x = n;
  while (x > 0 && (x & 1) === 0) {
    x >>= 1;
  }
  return x;
}

// Fast necessary checks for solvability:
// 1. All remaining tiles must form one orthogonally connected component.
// 2. When no wildcards remain, every number must share the same odd part and
//    (sum / oddPart) must be a power of two.
function isViable(size, board) {
  const cells = size * size;
  let total = 0;
  let first = -1;
  let hasWildcard = false;
  let commonOdd = 0;
  let sum = 0;

  for (let i = 0; i < cells; i += 1) {
    const tile = board[i];
    if (!tile) {
      continue;
    }
    total += 1;
    if (first < 0) {
      first = i;
    }
    if (tile.type === 'num') {
      sum += tile.value;
      if (!hasWildcard) {
        const odd = oddPart(tile.value);
        if (commonOdd === 0) {
          commonOdd = odd;
        } else if (commonOdd !== odd) {
          commonOdd = -1;
        }
      }
    } else {
      hasWildcard = true;
    }
  }
  if (total <= 1) {
    return total === 1 && !hasWildcard;
  }
  if (!hasWildcard) {
    if (commonOdd <= 0) {
      return false;
    }
    const q = sum / commonOdd;
    if (!Number.isInteger(q) || q <= 0 || (q & (q - 1)) !== 0) {
      return false;
    }
  }

  // BFS connectivity over occupied cells.
  const seen = new Uint8Array(cells);
  const queue = [first];
  seen[first] = 1;
  let head = 0;
  while (head < queue.length) {
    const cur = queue[head];
    head += 1;
    for (const n of gridNeighbors(size, cur)) {
      if (board[n] && !seen[n]) {
        seen[n] = 1;
        queue.push(n);
      }
    }
  }
  return queue.length === total;
}

function boardKey(board) {
  return board.map((tile) => {
    if (!tile) {
      return '.';
    }
    if (tile.type === 'add') {
      return `+${tile.value}`;
    }
    if (tile.type === 'mul') {
      return `*${tile.value}`;
    }
    return String(tile.value);
  }).join(',');
}

// Searches for a sequence of merges that reduces board to a single number tile.
// Returns {solved: true, moves}, {solved: false, exhausted: false}, or
// {solved: false, exhausted: true} if the node budget is reached.
export function solveBoard(size, board, maxNodes = SEARCH_NODES) {
  const initialCount = countTiles(board);
  if (initialCount === 1) {
    const lone = board.find((t) => t !== null);
    return lone?.type === 'num' ?
        {solved: true, moves: []} :
        {solved: false, exhausted: false};
  }
  if (!isViable(size, board)) {
    return {solved: false, exhausted: false};
  }

  const dead = new Set();
  const path = [];
  let nodes = 0;

  const dfs = (current, remaining) => {
    nodes += 1;
    if (nodes > maxNodes) {
      return false;
    }
    if (remaining === 1) {
      return true;
    }
    const key = boardKey(current);
    if (dead.has(key)) {
      return false;
    }
    const moves = legalMoves(size, current);
    for (const [from, to] of moves) {
      const next = applyMove(size, current, from, to);
      if (!isViable(size, next)) {
        continue;
      }
      path.push([from, to]);
      if (dfs(next, remaining - 1)) {
        return true;
      }
      path.pop();
      if (nodes > maxNodes) {
        return false;
      }
    }
    dead.add(key);
    return false;
  };

  if (dfs(board, initialCount)) {
    return {solved: true, moves: path};
  }
  return {solved: false, exhausted: nodes > maxNodes};
}

// Generates a board by starting from a single final number and repeatedly
// splitting a number tile into two adjacent tiles (reverse merges).
function buildReverse(config, random) {
  const {size, minTiles, maxTiles, maxWildcards, allowMul3, targets} = config;
  const cells = size * size;
  const targetTiles = minTiles +
      Math.floor(random() * (maxTiles - minTiles + 1));
  const finalValue = targets[Math.floor(random() * targets.length)];
  const board = new Array(cells).fill(null);
  const startCell = Math.floor(random() * cells);
  board[startCell] = {type: 'num', value: finalValue};

  const reverseMoves = [];
  let tiles = 1;
  let wildcards = 0;

  while (tiles < targetTiles) {
    const options = [];
    for (let dst = 0; dst < cells; dst += 1) {
      const tile = board[dst];
      if (!tile || tile.type !== 'num') {
        continue;
      }
      const empties = gridNeighbors(size, dst).filter((n) => board[n] === null);
      if (empties.length === 0) {
        continue;
      }
      const v = tile.value;
      for (const src of empties) {
        // Equal-number split: v/2 + v/2 -> v.
        if (v >= 2 && v % 2 === 0) {
          options.push({
            weight: 4,
            src,
            dst,
            srcTile: {type: 'num', value: v / 2},
            dstTile: {type: 'num', value: v / 2},
            usesWildcard: false,
          });
        }
        if (wildcards < maxWildcards) {
          // ×2 or ×3 wildcard split.
          const mults = allowMul3 ? [2, 3] : [2];
          for (const k of mults) {
            if (v % k === 0 && v / k >= 1 && v / k <= 64) {
              const numTile = {type: 'num', value: v / k};
              const wildTile = {type: 'mul', value: k};
              const swap = random() < 0.5;
              options.push({
                weight: 1.5,
                src,
                dst,
                srcTile: swap ? numTile : wildTile,
                dstTile: swap ? wildTile : numTile,
                usesWildcard: true,
              });
            }
          }
          // +k wildcard split (k in 1..5).
          for (let k = 1; k <= 5; k += 1) {
            if (v - k >= 1 && v - k <= 64) {
              const numTile = {type: 'num', value: v - k};
              const wildTile = {type: 'add', value: k};
              const swap = random() < 0.5;
              options.push({
                weight: 1,
                src,
                dst,
                srcTile: swap ? numTile : wildTile,
                dstTile: swap ? wildTile : numTile,
                usesWildcard: true,
              });
            }
          }
        }
      }
    }
    if (options.length === 0) {
      return null;
    }
    let totalWeight = 0;
    for (const opt of options) {
      totalWeight += opt.weight;
    }
    let pick = random() * totalWeight;
    let chosen = options[options.length - 1];
    for (const opt of options) {
      pick -= opt.weight;
      if (pick <= 0) {
        chosen = opt;
        break;
      }
    }
    board[chosen.src] = chosen.srcTile;
    board[chosen.dst] = chosen.dstTile;
    if (chosen.usesWildcard) {
      wildcards += 1;
    }
    // In forward play, dragging src onto dst restores v on dst.
    reverseMoves.push([chosen.src, chosen.dst]);
    tiles += 1;
  }

  return {
    board,
    wildcards,
    solution: reverseMoves.reverse(),
  };
}

// Counts how many legal first moves lead to an unsolvable board.
function countFirstMoveTraps(size, board) {
  const moves = legalMoves(size, board);
  let traps = 0;
  for (const [from, to] of moves) {
    const next = applyMove(size, board, from, to);
    const result = solveBoard(size, next, 3000);
    if (!result.solved && !result.exhausted) {
      traps += 1;
    }
  }
  return traps;
}

// Builds the puzzle for level and seed. The same arguments always build the
// same puzzle, and it is guaranteed solvable.
export function generatePuzzle(level, seed) {
  const config = LEVELS[level];
  const random = makeRandom(seed);

  for (let attempt = 0; attempt < 400; attempt += 1) {
    const built = buildReverse(config, random);
    if (!built) {
      continue;
    }
    if (built.wildcards < config.minWildcards ||
        built.wildcards > config.maxWildcards) {
      continue;
    }
    // Keep starting numbers clean and readable.
    if (built.board.some((t) => t?.type === 'num' && t.value > 128)) {
      continue;
    }
    const traps = countFirstMoveTraps(config.size, built.board);
    if (traps < config.minTraps && attempt < 200) {
      continue;
    }
    return {
      level,
      seed: seed >>> 0,
      size: config.size,
      board: built.board,
      solution: built.solution,
    };
  }
  // Fallback without trap filter if a seed was unusually unlucky.
  for (;;) {
    const built = buildReverse(config, random);
    if (built && built.wildcards >= config.minWildcards &&
        built.wildcards <= config.maxWildcards) {
      return {
        level,
        seed: seed >>> 0,
        size: config.size,
        board: built.board,
        solution: built.solution,
      };
    }
  }
}

export function parseLevel(value) {
  return Object.hasOwn(LEVELS, value) ? value : null;
}

export function formatSeed(seed) {
  return (seed >>> 0).toString(16).padStart(8, '0');
}

export function parseSeed(value) {
  if (typeof value !== 'string' || !/^[0-9a-f]{1,8}$/i.test(value)) {
    return null;
  }
  return Number.parseInt(value, 16) >>> 0;
}
