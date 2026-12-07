// The player's side of a puzzle: marks, conflicts, the win check, and
// hints. No DOM, so Node can test it.
//
// Marks use the solver's cell states: UNKNOWN for a blank cell, STAR for a
// queen or star, and EMPTY for a cell marked ×.

import {
  EMPTY,
  STAR,
  UNKNOWN,
  implied,
  makeShape,
  nextStep,
} from './puzzle.js';

export const REGION_NAMES = [
  'purple',
  'orange',
  'blue',
  'green',
  'gray',
  'red',
  'yellow',
  'teal',
  'pink',
  'brown',
];

export function shapeOf(puzzle) {
  return makeShape(puzzle.size, puzzle.stars, puzzle.regions);
}

// A tap moves a cell from blank to ×, from × to a star, and back to blank.
export function cycleMark(mark) {
  if (mark === UNKNOWN) {
    return EMPTY;
  }
  return mark === EMPTY ? STAR : UNKNOWN;
}

// Returns the star cells that break a rule: they touch another star, or
// share a row, column, or region with too many stars.
export function conflicts(shape, marks) {
  const bad = new Set();
  for (let cell = 0; cell < marks.length; cell += 1) {
    if (marks[cell] !== STAR) {
      continue;
    }
    for (const other of shape.neighbors[cell]) {
      if (marks[other] === STAR) {
        bad.add(cell);
      }
    }
  }
  for (const unit of shape.units) {
    const stars = unit.filter((cell) => marks[cell] === STAR);
    if (stars.length > shape.stars) {
      stars.forEach((cell) => bad.add(cell));
    }
  }
  return bad;
}

export function isWon(shape, marks) {
  return shape.units.every((unit) =>
    unit.filter((cell) => marks[cell] === STAR).length === shape.stars) &&
      conflicts(shape, marks).size === 0;
}

// Returns the blank cells that the stars rule out: the cells around each
// star, and the rest of each row, column, or region that has all its stars.
export function dots(shape, marks) {
  if (conflicts(shape, marks).size > 0) {
    return new Set();
  }
  const stars = marks.map((mark) => (mark === STAR ? STAR : UNKNOWN));
  const known = implied(shape, stars);
  const result = new Set();
  for (let cell = 0; cell < marks.length; cell += 1) {
    if (marks[cell] === UNKNOWN && known[cell] === EMPTY) {
      result.add(cell);
    }
  }
  return result;
}

function capitalize(text) {
  return text.charAt(0).toUpperCase() + text.slice(1);
}

function joinList(items) {
  if (items.length <= 2) {
    return items.join(' and ');
  }
  return `${items.slice(0, -1).join(', ')}, and ${items.at(-1)}`;
}

function unitKind(shape, u) {
  const {size} = shape;
  if (u < size) {
    return {kind: 'row', index: u};
  }
  if (u < 2 * size) {
    return {kind: 'column', index: u - size};
  }
  return {kind: 'region', index: u - 2 * size};
}

// Names units of one kind, such as "row 3", "columns 2 and 5", or "the
// purple and blue regions".
function nameUnits(shape, units) {
  const parts = units.map((u) => unitKind(shape, u));
  const {kind} = parts[0];
  if (kind === 'region') {
    const colors = parts.map((p) => REGION_NAMES[p.index]);
    const noun = parts.length === 1 ? 'region' : 'regions';
    return `the ${joinList(colors)} ${noun}`;
  }
  const numbers = parts.map((p) => String(p.index + 1));
  const noun = parts.length === 1 ? kind : `${kind}s`;
  return `${noun} ${joinList(numbers)}`;
}

function nouns(game) {
  return game.stars === 1 ?
      {one: 'queen', many: 'queens'} :
      {one: 'star', many: 'stars'};
}

function nameCell(size, cell) {
  return `row ${Math.floor(cell / size) + 1}, column ${(cell % size) + 1}`;
}

function describeForcedLink(shape, link, one, many) {
  const unitName = nameUnits(shape, [link.unit]);
  const {kind} = unitKind(shape, link.unit);
  if (link.place.length === 1) {
    const cell = link.place[0];
    if (kind === 'row') {
      return `${unitName} would force a ${one} in column ` +
          `${(cell % shape.size) + 1}`;
    }
    if (kind === 'column') {
      return `${unitName} would force a ${one} in row ` +
          `${Math.floor(cell / shape.size) + 1}`;
    }
    return `${unitName} would force a ${one} at ${nameCell(shape.size, cell)}`;
  }
  if (kind === 'row') {
    const cols = link.place.map((c) => String((c % shape.size) + 1));
    return `${unitName} would force ${many} in columns ${joinList(cols)}`;
  }
  if (kind === 'column') {
    const rows = link.place.map((c) => String(Math.floor(c / shape.size) + 1));
    return `${unitName} would force ${many} in rows ${joinList(rows)}`;
  }
  const cells = link.place.map((c) => nameCell(shape.size, c));
  return `${unitName} would force ${many} at ${joinList(cells)}`;
}

function describeBroken(shape, broken, one, many, stars) {
  const pieces = stars === 1 ? one : many;
  if (broken.kind === 'starved') {
    const unit = nameUnits(shape, [broken.unit]);
    return {
      participle: `leaving ${unit} without room for its ${pieces}`,
      verb: `leave ${unit} without room for its ${pieces}`,
    };
  }
  if (broken.kind === 'crowded') {
    const unit = nameUnits(shape, [broken.unit]);
    return {
      participle: `putting too many ${many} in ${unit}`,
      verb: `put too many ${many} in ${unit}`,
    };
  }
  return {
    participle: `forcing two ${many} to touch`,
    verb: `force two ${many} to touch`,
  };
}

// Explains step in a sentence or two, for the hint line.
export function describeStep(puzzle, step) {
  const shape = shapeOf(puzzle);
  const {one, many} = nouns(puzzle);
  const piece = (count) => (count === 1 ? one : many);
  switch (step.rule) {
    case 'forced': {
      const unit = nameUnits(shape, step.units);
      const count = step.place.length;
      if (count === 1) {
        return `${capitalize(unit)} has one open cell left, so its ` +
            `${one} goes there.`;
      }
      return `${capitalize(unit)} has ${count} open cells left and needs ` +
          `${count} ${many}, so each one holds a ${one}.`;
    }
    case 'touch': {
      const unit = nameUnits(shape, step.units);
      return `A ${one} here would leave ${unit} without room for its ` +
          `${piece(puzzle.stars)}. Mark it ×.`;
    }
    case 'essential': {
      const unit = nameUnits(shape, step.units);
      if (step.place.length === 1) {
        return `${capitalize(unit)} needs 2 ${many}, and its other open ` +
            `cells all touch each other, so this cell must hold a ${one}.`;
      }
      return `${capitalize(unit)} needs 2 ${many}, and without these cells ` +
          `the rest can't fit 2 ${many}, so both must hold a ${one}.`;
    }
    case 'group': {
      const {count} = step;
      const from = nameUnits(shape, step.units.slice(0, count));
      const into = step.units.slice(count);
      const intoName = nameUnits(shape, into);
      const pieces = piece(count * puzzle.stars);
      if (count === 1) {
        return `${capitalize(from)} can only hold its ${pieces} in ` +
            `${intoName}. That uses up ${intoName}'s ${pieces}, so mark ` +
            `the rest of ${intoName} ×.`;
      }
      const {kind} = unitKind(shape, into[0]);
      return `${capitalize(from)} can only hold their ${pieces} in ` +
          `${intoName}. That uses up all the ${pieces} in those ` +
          `${kind}s, so mark their other cells ×.`;
    }
    case 'blocks': {
      const lines = nameUnits(shape, step.units);
      const count = step.need;
      const intro = `${capitalize(lines)} need ${count} ${many} and fit ` +
          `in ${count} 2×2 blocks, so each block holds one ${one}.`;
      if (step.place.length > 0) {
        return `${intro} This block has only one open cell, so a ${one} ` +
            'goes there.';
      }
      if (step.clear.length === 1) {
        return `${intro} A ${one} here would rule out a block, so mark it ×.`;
      }
      return `${intro} A ${one} in any of these cells would rule out a ` +
          'block, so mark them ×.';
    }
    case 'counting': {
      const {count, need} = step;
      const from = nameUnits(shape, step.units.slice(0, count));
      const lineUnits = step.units.slice(count);
      const lines = nameUnits(shape, lineUnits);
      const pieces = piece(need);
      const needsVerb = lineUnits.length === 1 ? 'needs' : 'need';
      const target = step.targetUnit === undefined ?
          '' : nameUnits(shape, [step.targetUnit]);
      const single = step.clear?.length === 1;
      const them = single ? 'it' : 'them';
      const these = single ? 'this cell' : 'these cells';
      const usedUp = need === 1 ? `the last ${one}` : `all the ${many}`;
      switch (step.kind) {
        case 'overcount-clear':
          return `${capitalize(from)} must put at least ${need} ${pieces} ` +
              `in ${lines}, using up ${usedUp} in ${lines}. Mark ` +
              `the other cells in ${lines} ×.`;
        case 'overcount-place':
          return `${capitalize(from)} must put at least ${need} ${pieces} ` +
              `in ${lines}, using up ${usedUp} in ${lines} and ` +
              `forcing ${target} to place a ${one} here.`;
        case 'overcount-touch':
          return `${capitalize(from)} must put at least ${need} ${pieces} ` +
              `in ${lines}, using up ${usedUp} in ${lines} and ` +
              `ruling out ${these}. Mark ${them} ×.`;
        case 'undercount-clear':
          return `${capitalize(lines)} ${needsVerb} ${need} ${pieces}, and ` +
              `${from} can put at most ${need} ${pieces} there, so ` +
              `${target} must put all its ${many} inside ${lines}. Mark ` +
              'its other cells ×.';
        case 'undercount-place':
          return `${capitalize(lines)} ${needsVerb} ${need} ${pieces}, and ` +
              `${from} can put at most ${need} ${pieces} there, forcing ` +
              `${target} to place a ${one} here.`;
        case 'undercount-touch':
          return `${capitalize(lines)} ${needsVerb} ${need} ${pieces}, and ` +
              `${from} can put at most ${need} ${pieces} there, which ` +
              `forces a ${one} in ${target} and rules out ${these}. Mark ` +
              `${them} ×.`;
        default:
          throw new Error(`unknown counting kind ${step.kind}`);
      }
    }
    case 'forcing': {
      if (!step.broken) {
        return `If this cell held a ${one}, the basic rules would soon ` +
            'leave a row, column, or region without room for its ' +
            `${piece(puzzle.stars)}. Mark it ×.`;
      }
      const chain = step.chain ?? [];
      const broken = describeBroken(shape, step.broken, one, many,
          puzzle.stars);
      if (chain.length === 0) {
        return `If this cell held a ${one}, it would ${broken.verb}. ` +
            'Mark it ×.';
      }
      if (chain.length === 1) {
        const first = describeForcedLink(shape, chain[0], one, many);
        return `If this cell held a ${one}, ${first}, ${broken.participle}. ` +
            'Mark it ×.';
      }
      if (chain.length === 2) {
        const first = describeForcedLink(shape, chain[0], one, many);
        const second = describeForcedLink(shape, chain[1], one, many);
        return `If this cell held a ${one}, ${first}, then ${second}, ` +
            `${broken.participle}. Mark it ×.`;
      }
      const shown = chain.slice(0, 3).map((link) =>
        nameUnits(shape, [link.unit]));
      const prefix = chain.length === 3 ? 'in' : 'starting in';
      return `If this cell held a ${one}, forced ${many} ${prefix} ` +
          `${joinList(shown)} would ${broken.verb}. Mark it ×.`;
    }
    case 'reveal':
      return `This cell holds a ${one}.`;
    default:
      throw new Error(`unknown rule ${step.rule}`);
  }
}

// Finds a hint for marks. A mark that disagrees with the solution comes
// first. Otherwise the hint is the easiest step the rules find, or, if
// they find none, a star from the solution.
//
// Returns {rule, cells, place, clear, reason, text}: the rule behind the
// hint ('mistake' for a wrong mark), the cells to change, which of them
// hold stars and which are empty, the cells that explain why, and the
// explanation.
export function findHint(puzzle, marks) {
  const {one, many} = nouns(puzzle);
  const wrongStars = [];
  const wrongMarks = [];
  for (let cell = 0; cell < marks.length; cell += 1) {
    if (marks[cell] === STAR && !puzzle.solution[cell]) {
      wrongStars.push(cell);
    } else if (marks[cell] === EMPTY && puzzle.solution[cell]) {
      wrongMarks.push(cell);
    }
  }
  if (wrongStars.length > 0) {
    const text = wrongStars.length === 1 ?
        `This ${one} isn't part of the solution.` :
        `These ${many} aren't part of the solution.`;
    return {rule: 'mistake', cells: wrongStars, place: [], clear: wrongStars,
      reason: [], text};
  }
  if (wrongMarks.length > 0) {
    const text = wrongMarks.length === 1 ?
        `This cell is marked ×, but it holds a ${one}.` :
        `These cells are marked ×, but they hold ${many}.`;
    return {rule: 'mistake', cells: wrongMarks, place: wrongMarks, clear: [],
      reason: [], text};
  }
  const shape = shapeOf(puzzle);
  let step = nextStep(shape, marks);
  if (!step) {
    const known = implied(shape, marks);
    const cell = puzzle.solution.findIndex(
        (star, i) => star && known[i] !== STAR);
    if (cell < 0) {
      return null;
    }
    step = {rule: 'reveal', place: [cell], clear: [], reason: [], units: []};
  }
  return {
    rule: step.rule,
    cells: [...step.place, ...step.clear],
    place: step.place,
    clear: step.clear,
    reason: step.reason,
    text: describeStep(puzzle, step),
  };
}
