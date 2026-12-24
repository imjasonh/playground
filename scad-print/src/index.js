import { createApp } from './app.js';
import { OPENSCAD_VERSION, factory, fonts, wasmModule } from './openscad.js';
import { renderScad } from './render.js';

const handle = createApp({
  openscadVersion: OPENSCAD_VERSION,
  render: ({ files, main }) => renderScad({ files, main, factory, wasmModule, fonts }),
});

export default { // pasta:ignore js_no_default_export — Workers take their handlers from the default export
  fetch: (request, env) => handle(request, env),
  scheduled: (controller, env, ctx) => ctx.waitUntil(handle.scheduled(env)),
};
