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

function describeHint(clue, rect) {
  const dims = `${rect.w}×${rect.h}`;
  const kind = shapeLabel(clue.shape);
  const patchDesc = kind ? `${dims} ${kind} patch` : `${dims} patch`;
  if (clue.area > 0) {
    return `Draw a ${patchDesc} for this ${clue.area} clue.`;
  }
  return `Draw a ${patchDesc} for this clue.`;
}

// Finds a hint for placed. If any placed patch disagrees with the solution,
// points it out first. Otherwise picks the most constrained unplaced clue and
// highlights its solution rectangle.
export function findHint(puzzle, placed) {
  if (isSolved(puzzle, placed)) {
    return null;
  }
  for (const patch of placed) {
    const target = puzzle.solution[patch.clueId];
    if (!rectsEqual(patch, target)) {
      return {
        rule: 'wrong',
        clueId: patch.clueId,
        rect: {r: patch.r, c: patch.c, w: patch.w, h: patch.h},
        text: 'This patch doesn\'t fit the solution. Tap it to remove it.',
      };
    }
  }

  const placedIds = new Set(placed.map((p) => p.clueId));
  let bestClue = null;
  let bestCount = Infinity;
  for (const clue of puzzle.clues) {
    if (placedIds.has(clue.id)) {
      continue;
    }
    const valid = candidatesForClue(puzzle.size, puzzle.clues, clue.id)
        .filter((cand) => !placed.some((p) => rectsOverlap(p, cand)));
    if (valid.length < bestCount) {
      bestCount = valid.length;
      bestClue = clue;
      if (bestCount <= 1) {
        break;
      }
    }
  }
  if (!bestClue) {
    return null;
  }
  const rect = puzzle.solution[bestClue.id];
  return {
    rule: 'place',
    clueId: bestClue.id,
    rect: {r: rect.r, c: rect.c, w: rect.w, h: rect.h},
    text: describeHint(bestClue, rect),
  };
}
