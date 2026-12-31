import assert from 'node:assert/strict';
import {describe, test} from 'node:test';
import {applyMove, generatePuzzle} from '../src/sumbreak.js';
import {
  canMergeAt,
  findHint,
  isSolved,
  isStuck,
  mergePreview,
  replayMoves,
} from '../src/game.js';

const n = (value) => ({type: 'num', value});
const add = (value) => ({type: 'add', value});
const mul = (value) => ({type: 'mul', value});

const PUZZLE_1 = {
  level: 'easy',
  seed: 1,
  size: 3,
  board: [
    n(1), n(1), n(64),
    n(4), n(2), n(32),
    n(4), n(4), n(16),
  ],
  solution: [
    [0, 1], [1, 4], [3, 4], [6, 7], [4, 7], [7, 8], [8, 5], [5, 2],
  ],
};

describe('mergePreview and canMergeAt', () => {
  test('previews valid sums, wildcards, and mismatches', () => {
    const board = [n(4), n(4), add(3), mul(2)];
    assert.equal(canMergeAt(2, board, 0, 1), true);
    assert.equal(canMergeAt(2, board, 0, 3), false);
    assert.equal(mergePreview(2, board, 0, 1).text, '4 + 4 = 8');
    assert.equal(mergePreview(2, board, 0, 2).text, '4 + 3 = 7');
    assert.equal(mergePreview(2, board, 1, 3).text, '4 × 2 = 8');
    assert.equal(mergePreview(2, board, 2, 3).valid, false);
    assert.equal(mergePreview(2, [n(2), n(4), null, null], 0, 1).text,
        'Numbers must match.');
  });
});

describe('replayMoves and stuck detection', () => {
  test('replays valid moves and stops before invalid entries', () => {
    const res = replayMoves(PUZZLE_1, [[0, 1], [1, 4], [0, 8]]);
    assert.equal(res.moves.length, 2);
    assert.deepEqual(res.board[4], n(4));
  });

  test('detects a dead-end board and recommends undoing', () => {
    // Follow PUZZLE_1 up to move 3, then merge bottom 4s to the left (7 -> 6),
    // stranding the two 8s on a diagonal.
    const moves = [[0, 1], [1, 4], [3, 4], [7, 6]];
    const {board} = replayMoves(PUZZLE_1, moves);
    assert.equal(isStuck(3, board), true);
    const hint = findHint(PUZZLE_1, board, moves);
    assert.equal(hint.rule, 'undo');
    assert.equal(hint.undoCount, 1);
  });
});

describe('findHint', () => {
  test('guides a generated puzzle all the way to solved', () => {
    const puzzle = generatePuzzle('easy', 42);
    let board = puzzle.board.slice();
    const moves = [];
    while (!isSolved(board)) {
      const hint = findHint(puzzle, board, moves);
      assert.equal(hint.rule, 'move');
      board = applyMove(puzzle.size, board, hint.from, hint.to);
      assert.ok(board);
      moves.push([hint.from, hint.to]);
    }
    assert.equal(findHint(puzzle, board, moves), null);
  });
});
