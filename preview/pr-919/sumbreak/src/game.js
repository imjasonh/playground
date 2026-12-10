// The player's side of a Sumbreak puzzle: moves, replay, win/stuck checks,
// and hints. No DOM, so Node can test it.

import {
  applyMove,
  areNeighbors,
  countTiles,
  formatTile,
  legalMoves,
  mergeTiles,
  solveBoard,
} from './sumbreak.js';

export function isSolved(board) {
  if (countTiles(board) !== 1) {
    return false;
  }
  const lone = board.find((t) => t !== null);
  return lone?.type === 'num';
}

export function isStuck(size, board) {
  return !isSolved(board) && legalMoves(size, board).length === 0;
}

export function canMergeAt(size, board, from, to) {
  return areNeighbors(size, from, to) &&
      mergeTiles(board[from], board[to]) !== null;
}

export function mergePreview(size, board, from, to) {
  if (!areNeighbors(size, from, to) || !board[from] || !board[to]) {
    return null;
  }
  const merged = mergeTiles(board[from], board[to]);
  if (!merged) {
    const a = board[from];
    const b = board[to];
    if (a.type !== 'num' && b.type !== 'num') {
      return {valid: false, text: 'Two wildcards can\'t merge.'};
    }
    return {valid: false, text: 'Numbers must match.'};
  }
  const a = board[from];
  const b = board[to];
  if (a.type === 'num' && b.type === 'num') {
    return {
      valid: true,
      result: merged,
      text: `${a.value} + ${b.value} = ${merged.value}`,
    };
  }
  const num = a.type === 'num' ? a : b;
  const wild = a.type === 'num' ? b : a;
  const op = wild.type === 'mul' ? '×' : '+';
  return {
    valid: true,
    result: merged,
    text: `${num.value} ${op} ${wild.value} = ${merged.value}`,
  };
}

// Replays a list of [from, to] moves from the puzzle's starting board,
// returning {board, moves} up to the first invalid entry.
export function replayMoves(puzzle, rawMoves) {
  let board = puzzle.board.slice();
  const moves = [];
  if (!Array.isArray(rawMoves)) {
    return {board, moves};
  }
  for (const move of rawMoves) {
    if (!Array.isArray(move) || move.length !== 2 ||
        !Number.isInteger(move[0]) || !Number.isInteger(move[1])) {
      break;
    }
    const next = applyMove(puzzle.size, board, move[0], move[1]);
    if (!next) {
      break;
    }
    board = next;
    moves.push([move[0], move[1]]);
  }
  return {board, moves};
}

// Finds a hint for the current board. If the board is still solvable, returns
// the next merge to make. Otherwise walks back through moves to find the last
// solvable state and tells the player how many moves to undo.
export function findHint(puzzle, board, moves) {
  if (isSolved(board)) {
    return null;
  }
  if (moves.length === 0 && puzzle.solution.length > 0) {
    const [from, to] = puzzle.solution[0];
    const merged = mergeTiles(board[from], board[to]);
    return {
      rule: 'move',
      from,
      to,
      text: `Drag ${formatTile(board[from])} onto ${formatTile(board[to])} ` +
          `to make ${merged.value}.`,
    };
  }
  const result = solveBoard(puzzle.size, board);
  if (result.solved && result.moves.length > 0) {
    const [from, to] = result.moves[0];
    const merged = mergeTiles(board[from], board[to]);
    return {
      rule: 'move',
      from,
      to,
      text: `Drag ${formatTile(board[from])} onto ${formatTile(board[to])} ` +
          `to make ${merged.value}.`,
    };
  }
  // Walk back through move history to find the last solvable board.
  let undoCount = moves.length;
  for (let keep = moves.length - 1; keep >= 0; keep -= 1) {
    const replayed = replayMoves(puzzle, moves.slice(0, keep));
    if (keep === 0 || solveBoard(puzzle.size, replayed.board).solved) {
      undoCount = moves.length - keep;
      break;
    }
  }
  return {
    rule: 'undo',
    undoCount,
    text: undoCount === 1 ?
        'No path to one tile from here. Undo 1 move to get back on track.' :
        `No path to one tile from here. Undo ${undoCount} moves to get back ` +
        'on track.',
  };
}
