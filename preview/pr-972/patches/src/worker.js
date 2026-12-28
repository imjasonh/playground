// Builds puzzles off the main thread so switching levels or starting a new
// board never blocks input.

import {generatePuzzle} from './patches.js';

self.addEventListener('message', (event) => {
  const {key, level, seed} = event.data;
  const {solution: _solution, ...puzzle} = generatePuzzle(level, seed);
  self.postMessage({key, puzzle});
});
