// Record a GIF of a .nes ROM running in jsnes.
//
// Usage:
//     node record_gif.mjs <rom-name> [frames] [stride] [output.gif] [warmup]
//
// Examples:
//     node record_gif.mjs platformer 360 2 docs/platformer.gif
//     node record_gif.mjs war 360 2 docs/war.gif 4
//     node record_gif.mjs pong 360 2 docs/pong.gif 4
//     node record_gif.mjs subway 360 2 docs/subway.gif 30
//     node record_gif.mjs rampart 720 2 docs/rampart.gif 16
//     node record_gif.mjs dvd_screensaver 720 2 docs/dvd_screensaver.gif 6402
//
// The recorder runs jsnes in-process, collects one framebuffer every
// `stride` NES frames for `frames` total, and encodes the sequence
// as a paletted GIF via the `gifenc` library.
// At stride=2 we end up with a 30 fps GIF that maps 1:1 to every
// other NES frame (NES runs at ~60 fps), which is the right
// tradeoff between smoothness and file size for a README demo.
//
// `warmup` is the number of NES frames to advance before the first
// captured frame. The default of 30 skips past the reset stall and
// the platformer's auto-Title→Play handoff at frame 20. War and
// pong pass 4 so the title menu is the thumbnail. Rampart passes
// 16 so the thumbnail is the painted title rather than the blank
// frames while its text queue fills in, and it records 720 frames
// so the clip reaches the CPU demo that starts after the title idle.
// The DVD screensaver passes 6402 so the clip ends with the logo's
// first corner hit, at frame 7062.
//
// IMPORTANT: `docs/platformer.gif`, `docs/war.gif`, `docs/pong.gif`,
// `docs/subway.gif`, `docs/rampart.gif`, and `docs/dvd_screensaver.gif`
// are committed and
// embedded in the README. Any change to the compiler, the runtime,
// the harness, or the underlying `.ne` source that alters the
// gameplay you see in one of those clips must be followed by
//
//     node tests/emulator/record_gif.mjs platformer 360 2 docs/platformer.gif
//     node tests/emulator/record_gif.mjs war        360 2 docs/war.gif        4
//     node tests/emulator/record_gif.mjs pong       360 2 docs/pong.gif       4
//     node tests/emulator/record_gif.mjs subway     360 2 docs/subway.gif     30
//     node tests/emulator/record_gif.mjs rampart    720 2 docs/rampart.gif    16
//     node tests/emulator/record_gif.mjs dvd_screensaver 720 2 docs/dvd_screensaver.gif 6402
//
// committed alongside the source change. The CI `emulator` job
// regenerates the gifs and fails if the committed copies are stale.
// gifenc + jsnes are deterministic, so the freshly rendered bytes
// match a valid commit. See `.github/workflows/nescript.yml`.

import { promises as fs } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import gifenc from "gifenc";
import { createEmulator } from "./emu.mjs";
const { GIFEncoder, quantize, applyPalette } = gifenc;

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(__dirname, "..", "..");

const WIDTH = 256;
const HEIGHT = 240;

const romName = process.argv[2] ?? "platformer";
const totalFrames = parseInt(process.argv[3] ?? "360", 10);
const stride = parseInt(process.argv[4] ?? "2", 10); // captured every Nth NES frame
const outputPath = path.resolve(repoRoot, process.argv[5] ?? `docs/${romName}.gif`);

const romPath = path.join(repoRoot, "examples", `${romName}.nes`);
const romBytes = await fs.readFile(romPath);
const emu = createEmulator();
emu.loadRom(romBytes);

// Warm-up: skip past the reset stall and (optionally) any title
// screen so the first captured frame shows what we want as the
// gif's thumbnail. 30 frames at 60 fps covers ~0.5 s which is
// enough for the platformer example's Title → Playing auto-
// transition at frame 20. The war recording overrides this with
// `4` (positional arg below) so the title menu is the first frame.
// Positional arg wins; `WARMUP=…` env var is honoured for ad-hoc
// experimentation.
const warmupFrames = parseInt(
  process.argv[6] ?? process.env.WARMUP ?? "30",
  10,
);
emu.runFrames(warmupFrames);

console.log(
  `recording ${romName}.nes: ${totalFrames} frames, stride ${stride}, ` +
    `~${Math.round((totalFrames / 60) * 100) / 100}s of gameplay`,
);

const frames = [];
for (let i = 0; i < totalFrames; i += stride) {
  emu.runFrames(stride);
  const rgba = emu.pixels();
  // gifenc wants a Uint8Array or Uint8ClampedArray of RGBA pixels.
  frames.push(new Uint8Array(rgba));
  if (i % 20 === 0) { process.stdout.write("."); }
}
process.stdout.write("\n");

// Encode. We quantize a handful of frames spread across the whole
// recording to build one shared palette — this avoids the
// dithering / palette-drift artifacts you get with per-frame
// palettes and keeps the file size down. The NES only renders out
// of a fixed master palette anyway, so a single shared palette is
// the right answer. A single sampled frame isn't: a color that's
// only on screen briefly (a powerup icon, a blinking menu cursor)
// is invisible in any one frame picked by chance, so quantize()
// never sees it and nearest-neighbor matching folds it into
// whatever's closest once that color actually shows up. Sampling
// several frames across the timeline makes that failure far less
// likely without quantizing every frame (slow, and pointless once
// the palette has converged).
console.log(`encoding ${frames.length} frames as GIF → ${path.relative(repoRoot, outputPath)}`);
const PALETTE_SAMPLE_COUNT = Math.min(12, frames.length);
const sampleIndices = new Set();
for (let s = 0; s < PALETTE_SAMPLE_COUNT; s++) {
  const t = PALETTE_SAMPLE_COUNT === 1 ? 0 : s / (PALETTE_SAMPLE_COUNT - 1);
  sampleIndices.add(Math.round(t * (frames.length - 1)));
}
const paletteSource = new Uint8Array(sampleIndices.size * frames[0].length);
let sampleOffset = 0;
for (const idx of sampleIndices) {
  paletteSource.set(frames[idx], sampleOffset);
  sampleOffset += frames[idx].length;
}
const palette = quantize(paletteSource, 256, { format: "rgba4444" });

const gif = GIFEncoder();
for (let i = 0; i < frames.length; i++) {
  const indexed = applyPalette(frames[i], palette, "rgba4444");
  // delay is in milliseconds. stride NES frames at ~60 fps =
  // stride * 16.67 ms per captured frame.
  gif.writeFrame(indexed, WIDTH, HEIGHT, {
    palette,
    delay: Math.round((stride * 1000) / 60),
    transparent: false,
  });
}
gif.finish();

await fs.mkdir(path.dirname(outputPath), { recursive: true });
await fs.writeFile(outputPath, Buffer.from(gif.bytes()));
console.log(`wrote ${outputPath} (${(gif.bytes().length / 1024).toFixed(1)} KB)`);
