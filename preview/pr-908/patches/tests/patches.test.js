import assert from 'node:assert/strict';
import {describe, test} from 'node:test';
import {
  LEVEL_NAMES,
  findSolutions,
  formatSeed,
  generatePuzzle,
  makeRandom,
  matchesClue,
  matchesShape,
  parseLevel,
  parseSeed,
  randomTiling,
  shapeOf,
} from '../src/patches.js';

describe('shape helpers', () => {
  test('shapeOf classifies squares, wide, and tall rectangles', () => {
    assert.equal(shapeOf(2, 2), 'square');
    assert.equal(shapeOf(3, 1), 'wide');
    assert.equal(shapeOf(2, 4), 'tall');
  });

  test('matchesShape enforces strict inequalities for wide and tall', () => {
    assert.equal(matchesShape('square', 3, 3), true);
    assert.equal(matchesShape('square', 3, 2), false);
    assert.equal(matchesShape('wide', 3, 2), true);
    assert.equal(matchesShape('wide', 2, 2), false);
    assert.equal(matchesShape('wide', 2, 3), false);
    assert.equal(matchesShape('tall', 2, 3), true);
    assert.equal(matchesShape('tall', 2, 2), false);
    assert.equal(matchesShape('tall', 3, 2), false);
    assert.equal(matchesShape('any', 2, 2), true);
    assert.equal(matchesShape('any', 4, 1), true);
    assert.equal(matchesShape('any', 1, 4), true);
  });

  test('matchesClue checks area when specified and ignores it when 0', () => {
    assert.equal(matchesClue({shape: 'wide', area: 6}, {w: 3, h: 2}), true);
    assert.equal(matchesClue({shape: 'wide', area: 6}, {w: 2, h: 3}), false);
    assert.equal(matchesClue({shape: 'wide', area: 6}, {w: 4, h: 1}), false);
    assert.equal(matchesClue({shape: 'wide', area: 0}, {w: 4, h: 1}), true);
    assert.equal(matchesClue({shape: 'any', area: 0}, {w: 2, h: 2}), true);
  });
});

describe('randomTiling', () => {
  test('covers every cell exactly once with no 1x1 scraps', () => {
    const random = makeRandom(42);
    let tiling = null;
    while (!tiling) {
      tiling = randomTiling(6, 7, 10, 9, random);
    }
    const covered = new Uint8Array(36);
    for (const rect of tiling) {
      assert.ok(rect.w * rect.h >= 2);
      for (let r = rect.r; r < rect.r + rect.h; r += 1) {
        for (let c = rect.c; c < rect.c + rect.w; c += 1) {
          const i = r * 6 + c;
          assert.equal(covered[i], 0);
          covered[i] = 1;
        }
      }
    }
    assert.ok(covered.every((v) => v === 1));
  });
});

describe('findSolutions', () => {
  test('finds the unique solution of a small board', () => {
    // 2x2 split into two 2x1 wide patches.
    const clues = [
      {id: 0, row: 0, col: 0, shape: 'wide', area: 2},
      {id: 1, row: 1, col: 1, shape: 'wide', area: 2},
    ];
    const solutions = findSolutions(2, clues, 2);
    assert.equal(solutions.length, 1);
    assert.deepEqual(solutions[0], [
      {r: 0, c: 0, w: 2, h: 1},
      {r: 1, c: 0, w: 2, h: 1},
    ]);
  });

  test('detects multiple solutions when clues are ambiguous', () => {
    // 2x2 with two any-2 clues on opposite corners: can split H or V.
    const clues = [
      {id: 0, row: 0, col: 0, shape: 'any', area: 2},
      {id: 1, row: 1, col: 1, shape: 'any', area: 2},
    ];
    const solutions = findSolutions(2, clues, 2);
    assert.equal(solutions.length, 2);
  });

  test('returns empty array for an impossible board', () => {
    const clues = [
      {id: 0, row: 0, col: 0, shape: 'square', area: 3},
    ];
    assert.deepEqual(findSolutions(2, clues, 2), []);
  });
});

describe('generatePuzzle', () => {
  for (const level of LEVEL_NAMES) {
    test(`${level} builds deterministic, uniquely solvable boards`, () => {
      const a = generatePuzzle(level, 0x12345678);
      const b = generatePuzzle(level, 0x12345678);
      assert.deepEqual(a, b);

      const {size, clues, solution} = a;
      assert.equal(clues.length, solution.length);

      // Verify solution covers the grid exactly once and satisfies each clue.
      const owner = new Int16Array(size * size).fill(-1);
      clues.forEach((clue, i) => {
        const rect = solution[i];
        assert.ok(clue.row >= rect.r && clue.row < rect.r + rect.h);
        assert.ok(clue.col >= rect.c && clue.col < rect.c + rect.w);
        assert.equal(matchesClue(clue, rect), true);
        for (let r = rect.r; r < rect.r + rect.h; r += 1) {
          for (let c = rect.c; c < rect.c + rect.w; c += 1) {
            const cell = r * size + c;
            assert.equal(owner[cell], -1);
            owner[cell] = i;
          }
        }
      });
      assert.ok(owner.every((id) => id >= 0));

      // Adjacent patches never share a color.
      for (let r = 0; r < size; r += 1) {
        for (let c = 0; c < size; c += 1) {
          const id = owner[r * size + c];
          if (c + 1 < size) {
            const right = owner[r * size + c + 1];
            if (right !== id) {
              assert.notEqual(clues[id].color, clues[right].color);
            }
          }
          if (r + 1 < size) {
            const down = owner[(r + 1) * size + c];
            if (down !== id) {
              assert.notEqual(clues[id].color, clues[down].color);
            }
          }
        }
      }

      // Uniqueness check.
      const solutions = findSolutions(size, clues, 2);
      assert.equal(solutions.length, 1);
      assert.deepEqual(solutions[0], solution);
    });
  }

  test('easy keeps every clue shape and number', () => {
    const puzzle = generatePuzzle('easy', 7);
    for (const clue of puzzle.clues) {
      assert.notEqual(clue.shape, 'any');
      assert.ok(clue.area > 0);
    }
  });
});

describe('url helpers', () => {
  test('parseLevel accepts valid levels only', () => {
    assert.equal(parseLevel('easy'), 'easy');
    assert.equal(parseLevel('medium'), 'medium');
    assert.equal(parseLevel('hard'), 'hard');
    assert.equal(parseLevel('expert'), null);
    assert.equal(parseLevel(null), null);
  });

  test('formatSeed and parseSeed round-trip', () => {
    assert.equal(formatSeed(0xabc), '00000abc');
    assert.equal(parseSeed('00000abc'), 0xabc);
    assert.equal(parseSeed('deadbeef'), 0xdeadbeef);
    assert.equal(parseSeed('not-hex'), null);
    assert.equal(parseSeed('123456789'), null);
  });
});
