// The player's side of a Patches puzzle: drawing and removing patches,
// validation, the win check, and hints. No DOM, so Node can test it.
//
// Placed patches are an array of {clueId, r, c, w, h} objects, one per placed
// clue. Every placed patch is validated to cover exactly one clue, match that
// clue's shape and area, and not overlap any other placed patch.

import {candidatesForClue, matchesShape} from './patches.js';

export function rectFromCells(size, a, b) {
  const r1 = Math.floor(a / size);
  const c1 = a % size;
  const r2 = Math.floor(b / size);
  const c2 = b % size;
  const r = Math.min(r1, r2);
  const c = Math.min(c1, c2);
  return {
    r,
    c,
    w: Math.abs(c1 - c2) + 1,
    h: Math.abs(r1 - r2) + 1,
  };
}

export function rectContainsCell(rect, row, col) {
  return row >= rect.r && row < rect.r + rect.h &&
      col >= rect.c && col < rect.c + rect.w;
}

export function rectsOverlap(a, b) {
  return a.r < b.r + b.h && b.r < a.r + a.h &&
      a.c < b.c + b.w && b.c < a.c + a.w;
}

export function rectsEqual(a, b) {
  return a.r === b.r && a.c === b.c && a.w === b.w && a.h === b.h;
}

export function patchAt(placed, row, col) {
  return placed.find((p) => rectContainsCell(p, row, col)) ?? null;
}

export function coveredCells(placed) {
  let total = 0;
  for (const p of placed) {
    total += p.w * p.h;
  }
  return total;
}

// Evaluates a candidate rectangle against the puzzle clues and already-placed
// patches. Redrawing a clue's own patch replaces it without colliding with
// itself.
export function evaluateRect(puzzle, placed, rect) {
  const {size, clues} = puzzle;
  if (rect.r < 0 || rect.c < 0 || rect.w < 1 || rect.h < 1 ||
      rect.r + rect.h > size || rect.c + rect.w > size) {
    return {valid: false, reason: 'bounds', clue: null};
  }
  const inside = clues.filter((clue) =>
    rectContainsCell(rect, clue.row, clue.col));
  if (inside.length === 0) {
    return {valid: false, reason: 'no-clue', clue: null};
  }
  if (inside.length > 1) {
    return {valid: false, reason: 'multi-clue', clue: null};
  }
  const clue = inside[0];
  const overlapping = placed.some((p) =>
    p.clueId !== clue.id && rectsOverlap(p, rect));
  if (overlapping) {
    return {valid: false, reason: 'overlap', clue};
  }
  if (clue.area > 0 && rect.w * rect.h !== clue.area) {
    return {valid: false, reason: 'wrong-area', clue};
  }
  if (!matchesShape(clue.shape, rect.w, rect.h)) {
    return {valid: false, reason: 'wrong-shape', clue};
  }
  return {valid: true, reason: 'ok', clue};
}

// Places rect onto the board, replacing any previous patch for the same clue.
// Returns the new placed array, or null if rect isn't valid.
export function placePatch(puzzle, placed, rect) {
  const result = evaluateRect(puzzle, placed, rect);
  if (!result.valid) {
    return null;
  }
  const clueId = result.clue.id;
  const next = placed.filter((p) => p.clueId !== clueId);
  next.push({clueId, r: rect.r, c: rect.c, w: rect.w, h: rect.h});
  next.sort((a, b) => a.clueId - b.clueId);
  return next;
}

export function removePatch(placed, clueId) {
  const next = placed.filter((p) => p.clueId !== clueId);
  return next.length === placed.length ? null : next;
}

export function isSolved(puzzle, placed) {
  return placed.length === puzzle.clues.length &&
      coveredCells(placed) === puzzle.size * puzzle.size;
}

// Replays saved patches through the placement rules, so a damaged save can't
// put overlapping or invalid patches on the board.
export function replayPatches(puzzle, rawPatches) {
  if (!Array.isArray(rawPatches)) {
    return [];
  }
  let placed = [];
  for (const item of rawPatches) {
    if (!item || !Number.isInteger(item.r) || !Number.isInteger(item.c) ||
        !Number.isInteger(item.w) || !Number.isInteger(item.h)) {
      continue;
    }
    const next = placePatch(puzzle, placed, item);
    if (next) {
      placed = next;
    }
  }
  return placed;
}

function shapeLabel(shape) {
  if (shape === 'square') {
    return 'square';
  }
  if (shape === 'wide') {
    return 'wide';
  }
  if (shape === 'tall') {
    return 'tall';
  }
  return '';
}

function describePatch(clue, rect) {
  const dims = `${rect.w}×${rect.h}`;
  const kind = shapeLabel(clue.shape);
  return kind ? `${dims} ${kind} patch` : `${dims} patch`;
}

function describeForcedClue(clue, rect) {
  const patchDesc = describePatch(clue, rect);
  if (clue.area > 0) {
    return `Only one ${patchDesc} fits this ${clue.area} clue.`;
  }
  return `Only one ${patchDesc} fits this clue.`;
}

function describeForcedCell(clue, rect, row, col) {
  const patchDesc = describePatch(clue, rect);
  return `Only this ${patchDesc} can cover row ${row + 1}, column ${col + 1}.`;
}

// Finds a hint from the current board without looking at any hidden solution.
// Checks for local contradictions (a clue with no valid placement or an
// uncovered cell no remaining clue can reach), then logically forced moves
// (a clue with one valid placement or an uncovered cell covered by one valid
// candidate), and otherwise points to the most constrained clue or cell.
export function findHint(puzzle, placed) {
  if (isSolved(puzzle, placed)) {
    return null;
  }
  const {size, clues} = puzzle;
  const cells = size * size;
  const placedIds = new Set(placed.map((p) => p.clueId));
  const used = new Uint8Array(cells);
  for (const patch of placed) {
    for (let r = patch.r; r < patch.r + patch.h; r += 1) {
      for (let c = patch.c; c < patch.c + patch.w; c += 1) {
        used[r * size + c] = 1;
      }
    }
  }

  const byClue = new Map();
  const byCell = Array.from({length: cells}, () => []);
  for (const clue of clues) {
    if (placedIds.has(clue.id)) {
      continue;
    }
    const valid = candidatesForClue(size, clues, clue.id)
        .filter((cand) => !placed.some((p) => rectsOverlap(p, cand)));
    if (valid.length === 0) {
      return {
        rule: 'blocked',
        clueId: clue.id,
        rect: {r: clue.row, c: clue.col, w: 1, h: 1},
        text: 'No valid patch fits this clue. ' +
            'Remove a nearby patch to make room.',
      };
    }
    byClue.set(clue.id, valid);
    for (const cand of valid) {
      for (let r = cand.r; r < cand.r + cand.h; r += 1) {
        for (let c = cand.c; c < cand.c + cand.w; c += 1) {
          byCell[r * size + c].push(cand);
        }
      }
    }
  }

  for (let i = 0; i < cells; i += 1) {
    if (used[i]) {
      continue;
    }
    if (byCell[i].length === 0) {
      return {
        rule: 'blocked',
        clueId: -1,
        rect: {r: Math.floor(i / size), c: i % size, w: 1, h: 1},
        text: 'No remaining clue can cover this cell. ' +
            'Remove a nearby patch to make room.',
      };
    }
  }

  let bestClue = null;
  let bestClueCount = Infinity;
  for (const clue of clues) {
    const valid = byClue.get(clue.id);
    if (!valid) {
      continue;
    }
    if (valid.length === 1) {
      const cand = valid[0];
      const rect = {r: cand.r, c: cand.c, w: cand.w, h: cand.h};
      return {
        rule: 'place',
        clueId: clue.id,
        rect,
        text: describeForcedClue(clue, rect),
      };
    }
    if (valid.length < bestClueCount) {
      bestClueCount = valid.length;
      bestClue = clue;
    }
  }

  let bestCell = -1;
  let bestCellCount = Infinity;
  for (let i = 0; i < cells; i += 1) {
    if (used[i]) {
      continue;
    }
    const list = byCell[i];
    if (list.length === 1) {
      const cand = list[0];
      const clue = clues[cand.clueIndex];
      const rect = {r: cand.r, c: cand.c, w: cand.w, h: cand.h};
      const r = Math.floor(i / size);
      const c = i % size;
      return {
        rule: 'place',
        clueId: clue.id,
        rect,
        text: describeForcedCell(clue, rect, r, c),
      };
    }
    if (list.length < bestCellCount) {
      bestCellCount = list.length;
      bestCell = i;
    }
  }

  if (bestCell !== -1 && bestCellCount < bestClueCount) {
    const count = `${bestCellCount} valid patches`;
    return {
      rule: 'focus',
      clueId: -1,
      rect: {r: Math.floor(bestCell / size), c: bestCell % size, w: 1, h: 1},
      text: `No patch is forced. Only ${count} can cover this cell.`,
    };
  }
  if (!bestClue) {
    return null;
  }
  const placements = `${bestClueCount} valid placements`;
  return {
    rule: 'focus',
    clueId: bestClue.id,
    rect: {r: bestClue.row, c: bestClue.col, w: 1, h: 1},
    text: `No patch is directly forced. This clue has only ${placements}.`,
  };
}
