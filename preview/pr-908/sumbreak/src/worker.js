// Builds puzzles off the main thread so switching levels or starting a new
// board never blocks input.

import {generatePuzzle} from './sumbreak.js';

self.addEventListener('message', (event) => {
  const {key, level, seed} = event.data;
  self.postMessage({key, puzzle: generatePuzzle(level, seed)});
});
