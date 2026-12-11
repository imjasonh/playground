import assert from 'node:assert/strict';
import {describe, test} from 'node:test';
import {generatePuzzle} from '../src/patches.js';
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
} from '../src/game.js';

const SAMPLE = {
  level: 'easy',
  seed: 1,
  size: 3,
  clues: [
    {id: 0, row: 0, col: 0, shape: 'wide', area: 3, color: 0},
    {id: 1, row: 1, col: 0, shape: 'square', area: 4, color: 1},
    {id: 2, row: 2, col: 2, shape: 'tall', area: 2, color: 2},
  ],
  solution: [
    {r: 0, c: 0, w: 3, h: 1},
    {r: 1, c: 0, w: 2, h: 2},
    {r: 1, c: 2, w: 1, h: 2},
  ],
};

describe('rectFromCells', () => {
  test('builds normalized rectangle regardless of drag direction', () => {
    assert.deepEqual(rectFromCells(4, 0, 5), {r: 0, c: 0, w: 2, h: 2});
    assert.deepEqual(rectFromCells(4, 5, 0), {r: 0, c: 0, w: 2, h: 2});
    assert.deepEqual(rectFromCells(4, 3, 8), {r: 0, c: 0, w: 4, h: 3});
  });
});

describe('evaluateRect and placement', () => {
  test('reports each validation failure reason', () => {
    assert.equal(
        evaluateRect(SAMPLE, [], {r: 0, c: 0, w: 4, h: 1}).reason, 'bounds');
    assert.equal(
        evaluateRect(SAMPLE, [], {r: 0, c: 1, w: 2, h: 1}).reason, 'no-clue');
    assert.equal(
        evaluateRect(SAMPLE, [], {r: 0, c: 0, w: 1, h: 2}).reason,
        'multi-clue');
    assert.equal(
        evaluateRect(SAMPLE, [], {r: 0, c: 0, w: 2, h: 1}).reason,
        'wrong-area');
    assert.equal(
        evaluateRect(SAMPLE, [], {r: 2, c: 1, w: 2, h: 1}).reason,
        'wrong-shape');
  });

  test('detects overlap with another placed patch', () => {
    const placed = placePatch(SAMPLE, [], {r: 0, c: 0, w: 3, h: 1});
    assert.ok(placed);
    const evalOverlap = evaluateRect(SAMPLE, placed, {r: 0, c: 2, w: 1, h: 3});
    assert.equal(evalOverlap.valid, false);
    assert.equal(evalOverlap.reason, 'overlap');
  });

  test('places, queries, removes, and solves a board', () => {
    let placed = [];
    for (const rect of SAMPLE.solution) {
      placed = placePatch(SAMPLE, placed, rect);
      assert.ok(placed);
    }
    assert.equal(coveredCells(placed), 9);
    assert.equal(isSolved(SAMPLE, placed), true);
    assert.equal(patchAt(placed, 1, 1).clueId, 1);

    const afterRemove = removePatch(placed, 1);
    assert.equal(afterRemove.length, 2);
    assert.equal(isSolved(SAMPLE, afterRemove), false);
    assert.equal(removePatch(afterRemove, 99), null);
  });

  test('replayPatches keeps only valid non-overlapping patches', () => {
    const replayed = replayPatches(SAMPLE, [
      {r: 0, c: 0, w: 3, h: 1},
      {r: 0, c: 0, w: 1, h: 3},
      {r: 'bad', c: 0, w: 1, h: 1},
      {r: 1, c: 0, w: 2, h: 2},
    ]);
    assert.equal(replayed.length, 2);
    assert.equal(coveredCells(replayed), 7);
  });
});

describe('findHint', () => {
  test('never checks puzzle.solution or flags a valid patch as wrong', () => {
    // 2x2 with two any-2 clues on opposite corners: two valid tilings exist,
    // and placing a patch that disagrees with puzzle.solution is not flagged.
    const puzzle = {
      level: 'easy',
      seed: 1,
      size: 2,
      clues: [
        {id: 0, row: 0, col: 0, shape: 'any', area: 2, color: 0},
        {id: 1, row: 1, col: 1, shape: 'any', area: 2, color: 1},
      ],
      solution: [
        {r: 0, c: 0, w: 2, h: 1},
        {r: 1, c: 0, w: 2, h: 1},
      ],
    };
    // Place clue 0 vertically instead of horizontally (disagrees with solution
    // but is valid for the clue and leaves clue 1 with one valid placement).
    const placed = placePatch(puzzle, [], {r: 0, c: 0, w: 1, h: 2});
    assert.ok(placed);
    const hint = findHint(puzzle, placed);
    assert.equal(hint.rule, 'place');
    assert.equal(hint.clueId, 1);
    assert.deepEqual(hint.rect, {r: 0, c: 1, w: 1, h: 2});
  });

  test('flags a blocked clue with no valid placement left', () => {
    const puzzle = {
      size: 3,
      clues: [
        {id: 0, row: 0, col: 0, shape: 'any', area: 3, color: 0},
        {id: 1, row: 1, col: 0, shape: 'square', area: 4, color: 1},
        {id: 2, row: 2, col: 2, shape: 'any', area: 2, color: 2},
      ],
    };
    // Placing clue 2 horizontally at row 2 blocks clue 1's only 2x2 square.
    const placed = placePatch(puzzle, [], {r: 2, c: 1, w: 2, h: 1});
    assert.ok(placed);
    const hint = findHint(puzzle, placed);
    assert.equal(hint.rule, 'blocked');
    assert.equal(hint.clueId, 1);
    assert.deepEqual(hint.rect, {r: 1, c: 0, w: 1, h: 1});
  });

  test('flags an uncovered cell that no remaining clue can cover', () => {
    const puzzle = {
      size: 3,
      clues: [
        {id: 0, row: 0, col: 0, shape: 'wide', area: 2, color: 0},
        {id: 1, row: 1, col: 0, shape: 'square', area: 4, color: 1},
        {id: 2, row: 2, col: 2, shape: 'tall', area: 2, color: 2},
      ],
    };
    // Placing clue 0 as 2x1 leaves (0,2) unreachable because clue 2 is tall 1x2
    // anchored at (2,2) and clue 1 is a 2x2 square anchored at (1,0).
    const placed = placePatch(puzzle, [], {r: 0, c: 0, w: 2, h: 1});
    assert.ok(placed);
    const hint = findHint(puzzle, placed);
    assert.equal(hint.rule, 'blocked');
    assert.equal(hint.clueId, -1);
    assert.deepEqual(hint.rect, {r: 0, c: 2, w: 1, h: 1});
  });

  test('highlights a forced cell (hidden single) when no clue is forced', () => {
    const grid = {
      size: 4,
      clues: [
        {id: 0, row: 0, col: 0, shape: 'any', area: 2, color: 0},
        {id: 1, row: 1, col: 2, shape: 'wide', area: 0, color: 1},
        {id: 2, row: 3, col: 0, shape: 'wide', area: 8, color: 2},
      ],
    };
    // Cover the bottom two rows with clue 2. Clue 0 has 2 options (2x1, 1x2)
    // and clue 1 has multiple wide options, but only 3x2 at (0,1)-(1,3) can
    // cover cell (0,3) without colliding with clue 0 or becoming a 2x2 square.
    const placed = placePatch(grid, [], {r: 2, c: 0, w: 4, h: 2});
    assert.ok(placed);
    const hint = findHint(grid, placed);
    assert.equal(hint.rule, 'place');
    assert.equal(hint.clueId, 1);
    assert.deepEqual(hint.rect, {r: 0, c: 1, w: 3, h: 2});
  });

  test('focuses on most constrained clue when no move is forced', () => {
    const puzzle = {
      size: 2,
      clues: [
        {id: 0, row: 0, col: 0, shape: 'any', area: 2, color: 0},
        {id: 1, row: 1, col: 1, shape: 'any', area: 2, color: 1},
      ],
    };
    const hint = findHint(puzzle, []);
    assert.equal(hint.rule, 'focus');
    assert.equal(hint.clueId, 0);
    assert.deepEqual(hint.rect, {r: 0, c: 0, w: 1, h: 1});
  });

  test('solves an easy board by deduction without puzzle.solution', () => {
    const {solution: _solution, ...puzzle} = generatePuzzle('easy', 99);
    let placed = [];
    while (!isSolved(puzzle, placed)) {
      const hint = findHint(puzzle, placed);
      assert.equal(hint.rule, 'place');
      const next = placePatch(puzzle, placed, hint.rect);
      assert.ok(next);
      placed = next;
    }
    assert.equal(findHint(puzzle, placed), null);
  });
});
