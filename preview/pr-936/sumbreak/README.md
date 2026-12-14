# Sumbreak

Generates and plays Sumbreak puzzles, like the LinkedIn game. It's built for
phones first.

Drag a number onto an identical neighbor above, below, left, or right to merge
them into their sum. The result lands on the second tile, the first cell stays
empty, and nothing slides. Wildcards (`+` and `×`) merge with any adjacent
number in either direction to produce a plain number; two wildcards can't merge,
and diagonals don't count. Keep merging until one tile remains.

You can also tap a tile and then tap a highlighted neighbor to merge. On a
keyboard, move with the arrow keys, press Enter or Space to select or merge,
press Escape to cancel, and press Backspace to undo. **Hint** shows the next
merge when the board is still solvable, or tells you how many moves to undo when
a move left no path to one tile.

The URL holds the level and an eight-digit hex seed. The same URL always builds
the same puzzle, so a link shares a puzzle. The page saves your moves and time,
so a reload picks up where you left off.

After you load the page once, Sumbreak works offline. A service worker
(`sw.js`) caches the app, and a visit with a connection refreshes the cache for
the next load. When you add or rename a file in `src/`, add it to the `SHELL`
list in `sw.js`.

## Levels

Every puzzle is verified solvable.

| Level | Board | Tiles | Wildcards |
| --- | --- | --- | --- |
| Easy | 3×3 | 8–9 | 0–1 (`+`, `×2`) |
| Medium | 4×4 | 11–13 | 2–3 (`+`, `×2`) |
| Hard | 4×4 | 14–16 | 3–4 (`+`, `×2`, `×3`) |

## Run locally

```bash
cd sumbreak
npm start
```

Open http://localhost:3000. Tests:

```bash
npm test
```

## How puzzles are built

`src/sumbreak.js` starts from a single target number on a random cell and
repeatedly splits a number tile into two orthogonally adjacent tiles: equal
halves (`n/2 + n/2`), a multiplier wildcard (`n/k` and `×k`), or an additive
wildcard (`n-k` and `+k`). Reversing those steps gives a guaranteed solution.

To make sure order matters, a forward solver checks how many legal first moves
lead to a dead end, pruning disconnected boards and wildcard-free boards whose
numbers can't combine into a single power-of-two multiple of a shared odd
factor.

A worker builds puzzles off the main thread, and a second worker prefetches the
next puzzle at the current level while you play.
