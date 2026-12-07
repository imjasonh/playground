# Patches

Generates and plays Patches puzzles, like the LinkedIn game. It's built for
phones first.

Divide the whole grid into non-overlapping rectangles so that each patch holds
exactly one clue and matches what that clue specifies:

- **Square chip**: width equals height.
- **Wide chip**: wider than tall.
- **Tall chip**: taller than wide.
- **Dashed chip**: any rectangle, including a square.
- **Number**: exact cell count; a blank chip can be any size.

Drag across the grid to draw a patch, and tap a placed patch to remove it. On a
keyboard, move with the arrow keys, press Enter or Space to start or finish a
patch, press Escape to cancel, and press Backspace to remove a patch. **Hint**
deduces a move from the current board without checking the solution: it points
out a blocked clue or unreachable cell, highlights a logically forced patch, or
points to the most constrained spot.

The URL holds the level and an eight-digit hex seed. The same URL always builds
the same puzzle, so a link shares a puzzle. The page saves your patches and
time, so a reload picks up where you left off.

After you load the page once, Patches works offline. A service worker (`sw.js`)
caches the app, and a visit with a connection refreshes the cache for the next
load. When you add or rename a file in `src/`, add it to the `SHELL` list in
`sw.js`.

## Levels

Every puzzle has exactly one solution.

| Level | Board | Clues |
| --- | --- | --- |
| Easy | 6×6 | every clue shows its shape and number |
| Medium | 7×7 | some clues omit their shape or number |
| Hard | 8×8 | more clues omit their shape, number, or both |

## Run locally

```bash
cd patches
npm start
```

Open http://localhost:3000. Tests:

```bash
npm test
```

## How puzzles are built

`src/patches.js` partitions the grid by merging edge-aligned rectangles
bottom-up from 1×1 cells, which produces both guillotine and pinwheel tilings.
It picks a clue cell inside each patch and checks uniqueness with an exact-cover
solver that branches on the most constrained clue or uncovered cell.

On Medium and Hard, it then drops shapes and numbers in random order, keeping
only changes that leave the solution unique. Adjacent patches in the solution
are graph-colored so touching patches never share a color.

A worker builds puzzles off the main thread, and a second worker prefetches the
next puzzle at the current level while you play.
