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
  test('flags a wrong placed patch before suggesting a new one', () => {
    const puzzle = {
      ...SAMPLE,
      clues: [
        {id: 0, row: 0, col: 0, shape: 'any', area: 3, color: 0},
        {id: 1, row: 1, col: 0, shape: 'square', area: 4, color: 1},
        {id: 2, row: 2, col: 2, shape: 'any', area: 2, color: 2},
      ],
    };
    const wrongPlaced = placePatch(puzzle, [], {r: 2, c: 1, w: 2, h: 1});
    assert.ok(wrongPlaced);
    const hint = findHint(puzzle, wrongPlaced);
    assert.equal(hint.rule, 'wrong');
    assert.equal(hint.clueId, 2);
  });

  test('suggests a valid solution rectangle when board is consistent', () => {
    const puzzle = generatePuzzle('easy', 99);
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
