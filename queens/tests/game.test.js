import assert from 'node:assert/strict';
import {describe, test} from 'node:test';

import {
  conflicts,
  cycleMark,
  describeStep,
  dots,
  findHint,
  isWon,
  shapeOf,
} from '../src/game.js';
import {
  EMPTY,
  GAMES,
  LEVELS,
  STAR,
  UNKNOWN,
  generatePuzzle,
} from '../src/puzzle.js';

function solvedMarks(puzzle) {
  return Uint8Array.from(puzzle.solution, (star) => (star ? STAR : EMPTY));
}

describe('marks', () => {
  test('a tap cycles blank, ×, star', () => {
    assert.equal(cycleMark(UNKNOWN), EMPTY);
    assert.equal(cycleMark(EMPTY), STAR);
    assert.equal(cycleMark(STAR), UNKNOWN);
  });

  const puzzle = generatePuzzle('queens', 'easy', 7);
  const shape = shapeOf(puzzle);
  const size = puzzle.size;

  test('touching stars and crowded units conflict', () => {
    const marks = new Uint8Array(size * size);
    marks[0] = STAR;
    marks[size + 1] = STAR;
    assert.deepEqual([...conflicts(shape, marks)].sort(), [0, size + 1]);
    const row = new Uint8Array(size * size);
    row[0] = STAR;
    row[3] = STAR;
    assert.deepEqual([...conflicts(shape, row)].sort(), [0, 3]);
    assert.equal(conflicts(shape, solvedMarks(puzzle)).size, 0);
  });

  test('the solution wins and a missing star does not', () => {
    const marks = solvedMarks(puzzle);
    assert.ok(isWon(shape, marks));
    marks[marks.indexOf(STAR)] = UNKNOWN;
    assert.ok(!isWon(shape, marks));
  });

  test('dots fill the cells a star rules out', () => {
    const marks = new Uint8Array(size * size);
    const star = puzzle.solution.indexOf(1);
    marks[star] = STAR;
    const ruledOut = dots(shape, marks);
    for (const cell of shape.neighbors[star]) {
      assert.ok(ruledOut.has(cell));
    }
    const row = Math.floor(star / size);
    for (let col = 0; col < size; col += 1) {
      const cell = row * size + col;
      assert.equal(ruledOut.has(cell), cell !== star);
    }
    assert.ok(!ruledOut.has(star));
  });
});

describe('hints', () => {
  for (const game of Object.keys(GAMES)) {
    for (const level of LEVELS) {
      test(`following hints solves ${game} ${level}`, () => {
        const puzzle = generatePuzzle(game, level, 99);
        const shape = shapeOf(puzzle);
        const marks = new Uint8Array(puzzle.size * puzzle.size);
        const rules = new Set();
        for (let i = 0; i < marks.length && !isWon(shape, marks); i += 1) {
          const hint = findHint(puzzle, marks);
          assert.ok(hint, 'no hint before the puzzle is solved');
          assert.notEqual(hint.rule, 'reveal');
          assert.notEqual(hint.rule, 'mistake');
          assert.doesNotMatch(hint.text, /undefined|NaN/);
          assert.doesNotMatch(hint.text, /the basic rules would soon/);
          assert.ok(hint.cells.length > 0);
          rules.add(hint.rule);
          hint.place.forEach((cell) => {
            marks[cell] = STAR;
          });
          hint.clear.forEach((cell) => {
            marks[cell] = EMPTY;
          });
        }
        assert.ok(isWon(shape, marks));
        assert.equal(findHint(puzzle, solvedMarks(puzzle)), null);
      });
    }
  }

  const puzzle = generatePuzzle('queens', 'medium', 5);

  test('a wrong star comes first', () => {
    const marks = new Uint8Array(puzzle.size * puzzle.size);
    const wrong = puzzle.solution.indexOf(0);
    marks[wrong] = STAR;
    const hint = findHint(puzzle, marks);
    assert.equal(hint.rule, 'mistake');
    assert.deepEqual(hint.cells, [wrong]);
    assert.equal(hint.text, "This queen isn't part of the solution.");
  });

  test('a × on a star is a mistake', () => {
    const marks = new Uint8Array(puzzle.size * puzzle.size);
    const star = puzzle.solution.indexOf(1);
    marks[star] = EMPTY;
    const hint = findHint(puzzle, marks);
    assert.equal(hint.rule, 'mistake');
    assert.deepEqual(hint.place, [star]);
    assert.equal(hint.text, 'This cell is marked ×, but it holds a queen.');
  });
});

describe('describeStep', () => {
  // Rows 0-2 of a 5×5 Queens board with region 0 in row 0 and region 1 in
  // rows 1 and 2.
  const queens = {
    size: 5,
    stars: 1,
    regions: [
      0, 0, 2, 2, 2,
      1, 1, 2, 2, 2,
      1, 1, 3, 3, 3,
      4, 4, 4, 4, 4,
      4, 4, 4, 4, 4,
    ],
  };
  const stars = {...queens, stars: 2};

  test('forced', () => {
    assert.equal(
        describeStep(queens, {rule: 'forced', place: [1], units: [10]}),
        'The purple region has one open cell left, so its queen goes there.');
    assert.equal(
        describeStep(stars, {rule: 'forced', place: [0, 2], units: [0]}),
        'Row 1 has 2 open cells left and needs 2 stars, so each one holds ' +
        'a star.');
  });

  test('touch', () => {
    assert.equal(
        describeStep(queens, {rule: 'touch', units: [6]}),
        'A queen here would leave column 2 without room for its queen. ' +
        'Mark it ×.');
    assert.equal(
        describeStep(stars, {rule: 'touch', units: [11]}),
        'A star here would leave the orange region without room for its ' +
        'stars. Mark it ×.');
  });

  test('essential', () => {
    assert.equal(
        describeStep(stars, {rule: 'essential', place: [4], units: [12]}),
        'The blue region needs 2 stars, and its other open cells all touch ' +
        'each other, so this cell must hold a star.');
  });

  test('group', () => {
    assert.equal(
        describeStep(queens, {rule: 'group', count: 1, units: [10, 0]}),
        'The purple region can only hold its queen in row 1. That uses up ' +
        "row 1's queen, so mark the rest of row 1 ×.");
    assert.equal(
        describeStep(queens,
            {rule: 'group', count: 2, units: [1, 2, 11, 13]}),
        'Rows 2 and 3 can only hold their queens in the orange and green ' +
        'regions. That uses up all the queens in those regions, so mark ' +
        'their other cells ×.');
    assert.equal(
        describeStep(stars,
            {rule: 'group', count: 3, units: [10, 11, 12, 0, 1, 2]}),
        'The purple, orange, and blue regions can only hold their stars in ' +
        'rows 1, 2, and 3. That uses up all the stars in those rows, so ' +
        'mark their other cells ×.');
  });

  test('blocks', () => {
    assert.equal(
        describeStep(stars,
            {rule: 'blocks', place: [2], clear: [], units: [0, 1], need: 3}),
        'Rows 1 and 2 need 3 stars and fit in 3 2×2 blocks, so each block ' +
        'holds one star. This block has only one open cell, so a star goes ' +
        'there.');
    assert.equal(
        describeStep(stars,
            {rule: 'blocks', place: [], clear: [10], units: [5, 6], need: 4}),
        'Columns 1 and 2 need 4 stars and fit in 4 2×2 blocks, so each ' +
        'block holds one star. A star here would rule out a block, so mark ' +
        'it ×.');
  });

  test('counting', () => {
    assert.equal(
        describeStep(stars, {
          rule: 'counting',
          kind: 'overcount-clear',
          place: [],
          clear: [2],
          units: [10, 11, 0, 1],
          count: 2,
          need: 4,
        }),
        'The purple and orange regions must put at least 4 stars in rows 1 ' +
        'and 2, using up all the stars in rows 1 and 2. Mark the other ' +
        'cells in rows 1 and 2 ×.');
    assert.equal(
        describeStep(stars, {
          rule: 'counting',
          kind: 'overcount-touch',
          place: [],
          clear: [5, 6],
          units: [10, 5],
          count: 1,
          need: 1,
          targetUnit: 10,
        }),
        'The purple region must put at least 1 star in column 1, using up ' +
        'the last star in column 1 and ruling out these cells. Mark them ×.');
    assert.equal(
        describeStep(stars, {
          rule: 'counting',
          kind: 'undercount-clear',
          place: [],
          clear: [7],
          units: [10, 11, 0],
          count: 2,
          need: 2,
          targetUnit: 11,
        }),
        'Row 1 needs 2 stars, and the purple and orange regions can put at ' +
        'most 2 stars there, so the orange region must put all its stars ' +
        'inside row 1. Mark its other cells ×.');
  });

  test('forcing', () => {
    assert.equal(
        describeStep(queens, {rule: 'forcing'}),
        'If this cell held a queen, the basic rules would soon leave a ' +
        'row, column, or region without room for its queen. Mark it ×.');
    assert.equal(
        describeStep(stars, {
          rule: 'forcing',
          chain: [{unit: 12, place: [8]}],
          broken: {kind: 'starved', unit: 6},
        }),
        'If this cell held a star, the blue region would force a star at ' +
        'row 2, column 4, leaving column 2 without room for its stars. ' +
        'Mark it ×.');
    assert.equal(
        describeStep(stars, {
          rule: 'forcing',
          chain: [{unit: 1, place: [6, 9]}, {unit: 10, place: [0]}],
          broken: {kind: 'starved', unit: 2},
        }),
        'If this cell held a star, row 2 would force stars in columns 2 ' +
        'and 5, then the purple region would force a star at row 1, ' +
        'column 1, leaving row 3 without room for its stars. Mark it ×.');
    assert.equal(
        describeStep(queens, {
          rule: 'forcing',
          chain: [{unit: 0, place: [1]}, {unit: 1, place: [8]},
            {unit: 2, place: [10]}],
          broken: {kind: 'starved', unit: 13},
        }),
        'If this cell held a queen, forced queens in row 1, row 2, and ' +
        'row 3 would leave the green region without room for its queen. ' +
        'Mark it ×.');
  });
});
