import assert from 'node:assert/strict';
import {describe, test} from 'node:test';
import {
  LEVEL_NAMES,
  applyMove,
  areNeighbors,
  countTiles,
  formatSeed,
  formatTile,
  generatePuzzle,
  mergeTiles,
  parseLevel,
  parseSeed,
  solveBoard,
} from '../src/sumbreak.js';

const n = (value) => ({type: 'num', value});
const add = (value) => ({type: 'add', value});
const mul = (value) => ({type: 'mul', value});

describe('merge rules', () => {
  test('merges equal numbers and rejects unequal numbers', () => {
    assert.deepEqual(mergeTiles(n(4), n(4)), n(8));
    assert.equal(mergeTiles(n(4), n(8)), null);
  });

  test('merges wildcards with numbers in either direction, never each other',
    () => {
      assert.deepEqual(mergeTiles(n(5), add(3)), n(8));
      assert.deepEqual(mergeTiles(add(3), n(5)), n(8));
      assert.deepEqual(mergeTiles(n(6), mul(2)), n(12));
      assert.deepEqual(mergeTiles(mul(2), n(6)), n(12));
      assert.equal(mergeTiles(add(2), mul(2)), null);
      assert.equal(mergeTiles(add(1), add(1)), null);
    });

  test('areNeighbors allows only orthogonal adjacency', () => {
    assert.equal(areNeighbors(3, 0, 1), true);
    assert.equal(areNeighbors(3, 0, 3), true);
    assert.equal(areNeighbors(3, 0, 4), false);
    assert.equal(areNeighbors(3, 2, 3), false);
  });

  test('formatTile renders numbers and wildcards', () => {
    assert.equal(formatTile(n(16)), '16');
    assert.equal(formatTile(add(3)), '+3');
    assert.equal(formatTile(mul(2)), '×2');
    assert.equal(formatTile(null), '');
  });
});

describe('solveBoard', () => {
  test('solves LinkedIn Sumbreak #1 to 128', () => {
    const board = [
      n(1), n(1), n(64),
      n(4), n(2), n(32),
      n(4), n(4), n(16),
    ];
    const result = solveBoard(3, board);
    assert.equal(result.solved, true);
    assert.equal(result.moves.length, 8);
    let cur = board;
    for (const [from, to] of result.moves) {
      cur = applyMove(3, cur, from, to);
      assert.ok(cur);
    }
    assert.equal(countTiles(cur), 1);
    assert.deepEqual(cur.find((t) => t !== null), n(128));
  });

  test('rejects disconnected or impossible boards', () => {
    const diagonal = [
      n(8), null, null,
      null, n(8), null,
      null, null, null,
    ];
    assert.deepEqual(solveBoard(3, diagonal),
        {solved: false, exhausted: false});

    const oddMismatch = [
      n(3), n(4), null,
      null, null, null,
      null, null, null,
    ];
    assert.deepEqual(solveBoard(3, oddMismatch),
        {solved: false, exhausted: false});
  });
});

describe('generatePuzzle', () => {
  for (const level of LEVEL_NAMES) {
    test(`${level} builds deterministic, solvable boards`, () => {
      const a = generatePuzzle(level, 0x12345678);
      const b = generatePuzzle(level, 0x12345678);
      assert.deepEqual(a, b);

      let cur = a.board.slice();
      assert.equal(a.solution.length, countTiles(cur) - 1);
      for (const [from, to] of a.solution) {
        cur = applyMove(a.size, cur, from, to);
        assert.ok(cur, `move ${from}->${to} must be legal`);
      }
      assert.equal(countTiles(cur), 1);
      const lone = cur.find((t) => t !== null);
      assert.equal(lone.type, 'num');
    });
  }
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
