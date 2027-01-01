// Patches puzzles. No DOM, so Node can test it.
//
// A Patches board is an n×n grid with clue cells. The player divides the
// whole grid into non-overlapping rectangles ("patches") so that each patch
// holds exactly one clue and matches what that clue specifies:
//   - shape: 'square' (w === h), 'wide' (w > h), 'tall' (h > w), or 'any'
//   - area: exact cell count (w * h), or 0 when no number is shown.
//
// Every generated puzzle has a unique solution.

export const LEVELS = {
  easy: {
    size: 6,
    minPatches: 7,
    maxPatches: 10,
    maxArea: 9,
    relaxShape: 0,
    relaxArea: 0,
    relaxBoth: false,
  },
  medium: {
    size: 7,
    minPatches: 9,
    maxPatches: 13,
    maxArea: 10,
    relaxShape: 3,
    relaxArea: 2,
    relaxBoth: false,
  },
  hard: {
    size: 8,
    minPatches: 11,
    maxPatches: 16,
    maxArea: 12,
    relaxShape: 5,
    relaxArea: 4,
    relaxBoth: true,
  },
};

export const LEVEL_NAMES = Object.keys(LEVELS);

export const PALETTE_SIZE = 10;

// The solver gives up after this many search nodes and reports the puzzle as
// not proven unique, so a clue relaxation that would need a longer search is
// skipped.
const SEARCH_NODES = 50000;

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

function shuffle(items, random) {
  for (let i = items.length - 1; i > 0; i -= 1) {
    const j = Math.floor(random() * (i + 1));
    [items[i], items[j]] = [items[j], items[i]];
  }
  return items;
}

export function shapeOf(w, h) {
  if (w === h) {
    return 'square';
  }
  return w > h ? 'wide' : 'tall';
}

export function matchesShape(shape, w, h) {
  if (shape === 'any') {
    return true;
  }
  if (shape === 'square') {
    return w === h;
  }
  if (shape === 'wide') {
    return w > h;
  }
  if (shape === 'tall') {
    return h > w;
  }
  return false;
}

export function matchesClue(clue, rect) {
  if (clue.area > 0 && rect.w * rect.h !== clue.area) {
    return false;
  }
  return matchesShape(clue.shape, rect.w, rect.h);
}

// Lists every valid candidate rectangle for clueIndex on a size×size grid.
// Each candidate includes a 64-bit cell mask split into two 32-bit ints
// (lo for cells 0..31, hi for cells 32..63), which covers boards up to 8×8.
export function candidatesForClue(size, clues, clueIndex, clueAt = null) {
  const map = clueAt ?? buildClueMap(size, clues);
  const clue = clues[clueIndex];
  const result = [];
  for (let r = 0; r <= clue.row; r += 1) {
    for (let h = clue.row - r + 1; r + h <= size; h += 1) {
      for (let c = 0; c <= clue.col; c += 1) {
        for (let w = clue.col - c + 1; c + w <= size; w += 1) {
          if (clue.area > 0 && w * h !== clue.area) {
            continue;
          }
          if (!matchesShape(clue.shape, w, h)) {
            continue;
          }
          let lo = 0;
          let hi = 0;
          let ok = true;
          for (let rr = r; rr < r + h && ok; rr += 1) {
            for (let cc = c; cc < c + w; cc += 1) {
              const cell = rr * size + cc;
              const other = map[cell];
              if (other !== -1 && other !== clueIndex) {
                ok = false;
                break;
              }
              if (cell < 32) {
                lo |= 1 << cell;
              } else {
                hi |= 1 << (cell - 32);
              }
            }
          }
          if (ok) {
            result.push({r, c, w, h, lo, hi, clueIndex});
          }
        }
      }
    }
  }
  return result;
}

function buildClueMap(size, clues) {
  const map = new Int16Array(size * size).fill(-1);
  for (let i = 0; i < clues.length; i += 1) {
    map[clues[i].row * size + clues[i].col] = i;
  }
  return map;
}

// Finds up to limit exact rectangular tilings for a board. Each solution is
// an array of {r, c, w, h} rectangles indexed by clue order. Returns null if
// the search exceeds SEARCH_NODES before proving the count.
export function findSolutions(size, clues, limit = 2) {
  const cells = size * size;
  const clueCount = clues.length;
  const clueMap = buildClueMap(size, clues);
  const byClue = new Array(clueCount);
  const byCell = Array.from({length: cells}, () => []);

  for (let i = 0; i < clueCount; i += 1) {
    const list = candidatesForClue(size, clues, i, clueMap);
    if (list.length === 0) {
      return [];
    }
    byClue[i] = list;
    for (const cand of list) {
      for (let rr = cand.r; rr < cand.r + cand.h; rr += 1) {
        for (let cc = cand.c; cc < cand.c + cand.w; cc += 1) {
          byCell[rr * size + cc].push(cand);
        }
      }
    }
  }
  for (let cell = 0; cell < cells; cell += 1) {
    if (byCell[cell].length === 0) {
      return [];
    }
  }

  const placed = new Uint8Array(clueCount);
  const chosen = new Array(clueCount);
  const found = [];
  let nodes = 0;

  const search = (placedCount, usedLo, usedHi) => {
    nodes += 1;
    if (nodes > SEARCH_NODES) {
      return;
    }
    if (placedCount === clueCount) {
      found.push(chosen.map(({r, c, w, h}) => ({r, c, w, h})));
      return;
    }

    // MRV across both unplaced clues and uncovered cells.
    let bestClue = -1;
    let bestClueCount = Infinity;
    for (let i = 0; i < clueCount; i += 1) {
      if (placed[i]) {
        continue;
      }
      let count = 0;
      const list = byClue[i];
      for (let k = 0; k < list.length; k += 1) {
        const cand = list[k];
        if ((cand.lo & usedLo) === 0 && (cand.hi & usedHi) === 0) {
          count += 1;
          if (count >= bestClueCount) {
            break;
          }
        }
      }
      if (count === 0) {
        return;
      }
      if (count < bestClueCount) {
        bestClueCount = count;
        bestClue = i;
        if (count === 1) {
          break;
        }
      }
    }

    let bestCell = -1;
    let bestCellCount = bestClueCount;
    if (bestClueCount > 1) {
      for (let cell = 0; cell < cells; cell += 1) {
        const covered = cell < 32 ?
            (usedLo & (1 << cell)) !== 0 :
            (usedHi & (1 << (cell - 32))) !== 0;
        if (covered) {
          continue;
        }
        let count = 0;
        const list = byCell[cell];
        for (let k = 0; k < list.length; k += 1) {
          const cand = list[k];
          if (!placed[cand.clueIndex] &&
              (cand.lo & usedLo) === 0 && (cand.hi & usedHi) === 0) {
            count += 1;
            if (count >= bestCellCount) {
              break;
            }
          }
        }
        if (count === 0) {
          return;
        }
        if (count < bestCellCount) {
          bestCellCount = count;
          bestCell = cell;
          if (count === 1) {
            break;
          }
        }
      }
    }

    const branch = bestCell !== -1 ? byCell[bestCell] : byClue[bestClue];
    for (let k = 0; k < branch.length; k += 1) {
      const cand = branch[k];
      if (placed[cand.clueIndex] ||
          (cand.lo & usedLo) !== 0 || (cand.hi & usedHi) !== 0) {
        continue;
      }
      placed[cand.clueIndex] = 1;
      chosen[cand.clueIndex] = cand;
      search(placedCount + 1, usedLo | cand.lo, usedHi | cand.hi);
      placed[cand.clueIndex] = 0;
      if (found.length >= limit || nodes > SEARCH_NODES) {
        return;
      }
    }
  };

  search(0, 0, 0);
  return nodes > SEARCH_NODES ? null : found;
}

function isUnique(size, clues) {
  return findSolutions(size, clues, 2)?.length === 1;
}

function findMerges(rects, maxArea) {
  const merges = [];
  for (let i = 0; i < rects.length; i += 1) {
    const a = rects[i];
    for (let j = i + 1; j < rects.length; j += 1) {
      const b = rects[j];
      const area = a.w * a.h + b.w * b.h;
      if (area > maxArea) {
        continue;
      }
      if (a.r === b.r && a.h === b.h &&
          (a.c + a.w === b.c || b.c + b.w === a.c)) {
        merges.push({
          i,
          j,
          area,
          hasUnit: (a.w === 1 && a.h === 1) || (b.w === 1 && b.h === 1),
          merged: {r: a.r, c: Math.min(a.c, b.c), w: a.w + b.w, h: a.h},
        });
      } else if (a.c === b.c && a.w === b.w &&
          (a.r + a.h === b.r || b.r + b.h === a.r)) {
        merges.push({
          i,
          j,
          area,
          hasUnit: (a.w === 1 && a.h === 1) || (b.w === 1 && b.h === 1),
          merged: {r: Math.min(a.r, b.r), c: a.c, w: a.w, h: a.h + b.h},
        });
      }
    }
  }
  return merges;
}

// Builds a random rectangular partition of a size×size grid by merging
// edge-aligned rectangles bottom-up from 1×1 cells. This produces both
// guillotine and non-guillotine (pinwheel) tilings.
export function randomTiling(size, minPatches, maxPatches, maxArea, random) {
  const rects = [];
  for (let r = 0; r < size; r += 1) {
    for (let c = 0; c < size; c += 1) {
      rects.push({r, c, w: 1, h: 1});
    }
  }
  const target = minPatches +
      Math.floor(random() * (maxPatches - minPatches + 1));

  while (rects.length > target) {
    const merges = findMerges(rects, maxArea);
    if (merges.length === 0) {
      break;
    }
    const unitMerges = merges.filter((m) => m.hasUnit);
    const pool = unitMerges.length > 0 ? unitMerges : merges;
    // Prefer merging smaller rectangles so patch sizes stay balanced.
    let totalWeight = 0;
    for (const m of pool) {
      totalWeight += 1 / m.area;
    }
    let pick = random() * totalWeight;
    let chosen = pool[pool.length - 1];
    for (const m of pool) {
      pick -= 1 / m.area;
      if (pick <= 0) {
        chosen = m;
        break;
      }
    }
    rects[chosen.i] = chosen.merged;
    rects.splice(chosen.j, 1);
  }

  // Reject tilings that still have 1×1 scraps or too many patches.
  if (rects.length > maxPatches || rects.some((r) => r.w === 1 && r.h === 1)) {
    return null;
  }
  return rects;
}

// Assigns a palette color to each patch so no two edge-adjacent patches share
// a color.
function assignColors(size, rects, random) {
  const owner = new Int16Array(size * size).fill(-1);
  rects.forEach((rect, i) => {
    for (let rr = rect.r; rr < rect.r + rect.h; rr += 1) {
      for (let cc = rect.c; cc < rect.c + rect.w; cc += 1) {
        owner[rr * size + cc] = i;
      }
    }
  });
  const adj = Array.from({length: rects.length}, () => new Set());
  for (let r = 0; r < size; r += 1) {
    for (let c = 0; c < size; c += 1) {
      const a = owner[r * size + c];
      if (c + 1 < size) {
        const b = owner[r * size + c + 1];
        if (a !== b) {
          adj[a].add(b);
          adj[b].add(a);
        }
      }
      if (r + 1 < size) {
        const b = owner[(r + 1) * size + c];
        if (a !== b) {
          adj[a].add(b);
          adj[b].add(a);
        }
      }
    }
  }
  const palette = shuffle(
      Array.from({length: PALETTE_SIZE}, (_, i) => i), random);
  const colors = new Int16Array(rects.length).fill(-1);
  const order = Array.from({length: rects.length}, (_, i) => i)
      .sort((a, b) => adj[b].size - adj[a].size);
  for (const i of order) {
    const used = new Set();
    for (const n of adj[i]) {
      if (colors[n] >= 0) {
        used.add(colors[n]);
      }
    }
    const available = palette.find((c) => !used.has(c));
    colors[i] = available ?? palette[i % PALETTE_SIZE];
  }
  return [...colors];
}

// Builds the puzzle for level and seed. The same arguments always build the
// same puzzle, and it has exactly one solution.
export function generatePuzzle(level, seed) {
  const config = LEVELS[level];
  const {size, minPatches, maxPatches, maxArea} = config;
  const random = makeRandom(seed);

  for (;;) {
    const rects = randomTiling(size, minPatches, maxPatches, maxArea, random);
    if (!rects) {
      continue;
    }
    // Sort patches in reading order so clue IDs are tidy and stable.
    rects.sort((a, b) => a.r - b.r || a.c - b.c);

    // Pick a clue cell inside each patch.
    const clues = rects.map((rect, id) => ({
      id,
      row: rect.r + Math.floor(random() * rect.h),
      col: rect.c + Math.floor(random() * rect.w),
      shape: shapeOf(rect.w, rect.h),
      area: rect.w * rect.h,
      color: 0,
    }));

    if (!isUnique(size, clues)) {
      continue;
    }

    // Relax shapes and numbers for harder levels while preserving uniqueness.
    let shapesDropped = 0;
    let areasDropped = 0;
    const indices = shuffle(
        Array.from({length: clues.length}, (_, i) => i), random);
    for (const i of indices) {
      if (shapesDropped < config.relaxShape) {
        const prev = clues[i].shape;
        clues[i].shape = 'any';
        if (isUnique(size, clues)) {
          shapesDropped += 1;
        } else {
          clues[i].shape = prev;
        }
      }
    }
    for (const i of shuffle([...indices], random)) {
      if (areasDropped < config.relaxArea) {
        if (!config.relaxBoth && clues[i].shape === 'any') {
          continue;
        }
        const prev = clues[i].area;
        clues[i].area = 0;
        if (isUnique(size, clues)) {
          areasDropped += 1;
        } else {
          clues[i].area = prev;
        }
      }
    }

    const colors = assignColors(size, rects, random);
    clues.forEach((clue, i) => {
      clue.color = colors[i];
    });

    return {
      level,
      seed: seed >>> 0,
      size,
      clues,
      solution: rects.map(({r, c, w, h}) => ({r, c, w, h})),
    };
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
