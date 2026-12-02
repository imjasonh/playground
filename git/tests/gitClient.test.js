import { GitRepoSource, normalizeRegistry } from '../src/gitClient.js';

const enc = (s) => new TextEncoder().encode(s);
const dec = new TextDecoder();

/**
 * A tiny fake of the isomorphic-git surface GitRepoSource uses. It models a
 * clone where the local refs/heads/* deliberately lag behind the
 * refs/remotes/origin/* tips (exactly the situation a read-only clone is in
 * after `fetch`), so we can pin down which ref the adapter resolves.
 */
function makeFakeGit(model) {
  model.fetchCalls = [];
  model.resolveCounts = {};
  return {
    async currentBranch() {
      return model.current;
    },
    async listBranches({ remote }) {
      return remote
        ? Object.keys(model.remoteHeads)
        : Object.keys(model.localHeads);
    },
    async resolveRef({ ref }) {
      model.resolveCounts[ref] = (model.resolveCounts[ref] || 0) + 1;
      if (ref === 'HEAD') {
        const oid = model.localHeads[model.current];
        if (oid) { return oid; }
        throw new Error('no HEAD');
      }
      let m = /^refs\/remotes\/origin\/(.+)$/.exec(ref);
      if (m) {
        if (model.remoteHeads[m[1]]) { return model.remoteHeads[m[1]]; }
        throw new Error(`no remote ref ${ref}`);
      }
      m = /^refs\/heads\/(.+)$/.exec(ref);
      if (m) {
        if (model.localHeads[m[1]]) { return model.localHeads[m[1]]; }
        throw new Error(`no local ref ${ref}`);
      }
      m = /^refs\/tags\/(.+)$/.exec(ref);
      if (m) {
        if (model.tags && model.tags[m[1]]) { return model.tags[m[1]]; }
        throw new Error(`no tag ref ${ref}`);
      }
      // A bare name resolves to a local branch, like real isomorphic-git.
      if (model.localHeads[ref]) { return model.localHeads[ref]; }
      throw new Error(`cannot resolve ${ref}`);
    },
    async listTags() {
      return Object.keys(model.tags || {});
    },
    async expandOid({ oid }) {
      // Map a known short oid to its full form; otherwise echo it back.
      const full = (model.oids || []).find((o) => o.startsWith(oid));
      return full || oid;
    },
    async listFiles({ ref }) {
      return (model.trees[ref] || []).map((e) => (typeof e === 'string' ? e : e.path));
    },
    // A minimal walk over a single tree: entries in model.trees[ref] are either
    // a plain path string (a normal blob) or { path, type, mode, oid } so a test
    // can model symlinks (mode 0o120000) and submodules (type 'commit').
    TREE: ({ ref }) => ({ __ref: ref }),
    async walk({ trees, map, reduce }) {
      const list = model.trees[trees[0].__ref] || [];
      const mapped = [];
      for (const e of list) {
        const norm = typeof e === 'string' ? { path: e } : e;
        const entry = {
          type: async () => norm.type || 'blob',
          mode: async () => (norm.mode != null ? norm.mode : 0o100644),
          oid: async () => norm.oid || null,
        };
        const r = await map(norm.path, trees.map(() => entry));
        if (r !== undefined) { mapped.push(r); }
      }
      return reduce ? reduce(undefined, mapped) : mapped;
    },
    async readBlob({ oid, filepath }) {
      const blob = model.blobs[oid] && model.blobs[oid][filepath];
      if (!blob) { throw new Error(`not found: ${filepath}`); }
      return { blob, oid };
    },
    async log({ ref, depth, filepath }) {
      let entries = model.logs[ref] || [];
      if (filepath) {
        entries = entries.filter(
          (e) => e.changed && e.changed.includes(filepath)
        );
      }
      return entries.slice(0, depth);
    },
    async fetch(opts) {
      model.fetchCalls.push(opts);
      if (model.onFetch) { model.onFetch(); }
    },
    // ls-remote: the server's current refs. `serverHeads` models the *remote*
    // state (what a peek would see), distinct from `remoteHeads` which models
    // the local remote-tracking refs (what we last fetched). Falls back to
    // remoteHeads so a model that doesn't move the server reads as up to date.
    async listServerRefs({ prefix } = {}) {
      model.listServerRefsCalls = (model.listServerRefsCalls || 0) + 1;
      model.lastPrefix = prefix;
      if (model.onListServerRefs) { model.onListServerRefs(); }
      const heads = model.serverHeads || model.remoteHeads;
      let refs = Object.keys(heads).map((name) => ({
        ref: `refs/heads/${name}`,
        oid: heads[name],
      }));
      if (prefix) { refs = refs.filter((r) => r.ref.startsWith(prefix)); }
      return refs;
    },
  };
}

function baseModel() {
  return {
    current: 'main',
    // Local heads lag behind origin (stale, as in a fetched-but-not-merged clone).
    localHeads: { main: 'oid_local_main' },
    remoteHeads: { main: 'oid_origin_main', dev: 'oid_origin_dev' },
    tags: { 'v1.0': 'oid_origin_dev' },
    oids: ['oid_origin_main', 'oid_origin_dev'],
    trees: {
      oid_local_main: ['stale-only.txt'],
      oid_origin_main: ['README.md', 'src/index.js'],
      oid_origin_dev: ['README.md', 'src/dev.js'],
    },
    blobs: {
      oid_origin_main: { 'README.md': enc('# main') },
      oid_origin_dev: { 'README.md': enc('# dev') },
    },
    logs: {
      oid_origin_main: [
        {
          oid: 'oid_origin_main',
          commit: { message: 'main tip\n\nbody', author: { name: 'Ann', email: 'a@x', timestamp: 100 } },
          changed: ['README.md'],
        },
      ],
      oid_origin_dev: [
        {
          oid: 'oid_origin_dev',
          commit: { message: 'dev tip', author: { name: 'Dee', email: 'd@x', timestamp: 200 } },
        },
      ],
    },
  };
}

async function makeSource(model, opts = {}) {
  const source = new GitRepoSource({
    fs: {},
    http: {},
    git: makeFakeGit(model),
    dir: '/repo',
    url: 'https://example.com/acme/widget',
    fullName: 'acme/widget',
    ...opts,
  });
  await source.init();
  return source;
}

describe('GitRepoSource ref resolution', () => {
  test('init adopts the checked-out branch and stays read-only', async () => {
    const source = await makeSource(baseModel());
    expect(source.getCurrentBranch()).toBe('main');
    expect(source.readOnly).toBe(true);
    expect(source.fullName).toBe('acme/widget');
  });

  test('advertises fetch capability but not write/push', async () => {
    const source = await makeSource(baseModel());
    expect(source.capabilities).toEqual({
      read: true,
      fetch: true,
      write: false,
      push: false,
    });
  });

  test('resolves the remote-tracking ref, not the stale local head', async () => {
    // This is the Pull/Update regression guard: a read-only clone never moves
    // refs/heads/*, so reading must follow refs/remotes/origin/*.
    const source = await makeSource(baseModel());
    const files = await source.listFiles();
    expect(files.sort()).toEqual(['README.md', 'src/index.js']);
    expect(files).not.toContain('stale-only.txt');
    expect(dec.decode(await source.readFile('README.md'))).toBe('# main');
  });

  test('falls back to the local head when there is no remote ref', async () => {
    const model = baseModel();
    delete model.remoteHeads.main; // e.g. a local-only branch
    const source = await makeSource(model);
    expect((await source.listFiles()).sort()).toEqual(['stale-only.txt']);
  });

  test('caches a resolved oid until the cache is cleared', async () => {
    const model = baseModel();
    const source = await makeSource(model);
    await source.listFiles();
    await source.readFile('README.md');
    await source.log(1);
    // All three reads share one resolve of refs/remotes/origin/main.
    expect(model.resolveCounts['refs/remotes/origin/main']).toBe(1);
  });

  test('headCommit and log map raw entries to the Commit shape', async () => {
    const source = await makeSource(baseModel());
    const head = await source.headCommit();
    expect(head).toEqual({
      oid: 'oid_origin_main',
      message: 'main tip\n\nbody',
      author: { name: 'Ann', email: 'a@x' },
      timestamp: 100,
      parent: [],
    });
    const log = await source.log(5);
    expect(log).toHaveLength(1);
    expect(log[0].oid).toBe('oid_origin_main');
  });
});

describe('GitRepoSource branches', () => {
  test('merges local + remote branches, dedupes, sorts, flags current', async () => {
    const source = await makeSource(baseModel());
    expect(await source.listBranches()).toEqual([
      { name: 'dev', current: false },
      { name: 'main', current: true },
    ]);
  });

  test('switching branches reads the new branch tip and clears the cache', async () => {
    const source = await makeSource(baseModel());
    await source.setBranch('dev');
    expect(source.getCurrentBranch()).toBe('dev');
    expect((await source.listFiles()).sort()).toEqual(['README.md', 'src/dev.js']);
    expect(dec.decode(await source.readFile('README.md'))).toBe('# dev');
  });
});

describe('GitRepoSource generalized refs', () => {
  test('getCurrentRef reports a branch after init', async () => {
    const source = await makeSource(baseModel());
    expect(source.getCurrentRef()).toEqual({ type: 'branch', name: 'main' });
  });

  test('lists tags from the engine', async () => {
    const source = await makeSource(baseModel());
    expect(await source.listTags()).toEqual(['v1.0']);
  });

  test('setRef to a tag reads that tag\'s tree', async () => {
    const source = await makeSource(baseModel());
    await source.setRef({ type: 'tag', name: 'v1.0' });
    expect(source.getCurrentRef()).toEqual({ type: 'tag', name: 'v1.0' });
    expect((await source.listFiles()).sort()).toEqual(['README.md', 'src/dev.js']);
  });

  test('setRef to a commit resolves the oid (expanding a short oid)', async () => {
    const source = await makeSource(baseModel());
    await source.setRef({ type: 'commit', name: 'oid_origin_d' });
    expect(source.getCurrentRef()).toEqual({ type: 'commit', name: 'oid_origin_d' });
    expect((await source.listFiles()).sort()).toEqual(['README.md', 'src/dev.js']);
  });

  test('a string ref stays branch-centric for back-compat', async () => {
    const source = await makeSource(baseModel());
    // listFiles('dev') resolves the dev branch tip via the remote-tracking ref.
    expect((await source.listFiles('dev')).sort()).toEqual(['README.md', 'src/dev.js']);
  });

  test('fileLog filters the log by filepath', async () => {
    const source = await makeSource(baseModel());
    const touched = await source.fileLog('README.md');
    expect(touched.map((c) => c.oid)).toEqual(['oid_origin_main']);
    expect(await source.fileLog('does/not/exist.txt')).toEqual([]);
  });
});

describe('GitRepoSource special entries', () => {
  // A tree with a normal file, a symlink (blob, mode 0o120000), and a submodule
  // (gitlink, type 'commit'), plus a .gitmodules blob describing the submodule.
  function specialModel() {
    const model = baseModel();
    model.trees.oid_origin_main = [
      'README.md',
      { path: 'docs/latest', type: 'blob', mode: 0o120000 },
      { path: 'vendor/widget', type: 'commit', oid: 'sub_commit_oid' },
      '.gitmodules',
    ];
    model.blobs.oid_origin_main = {
      'README.md': enc('# main'),
      'docs/latest': enc('../README.md'),
      '.gitmodules':
        enc('[submodule "widget"]\n\tpath = vendor/widget\n\turl = https://github.com/acme/widget.git\n'),
    };
    return model;
  }

  test('listFiles includes symlinks and submodules', async () => {
    const source = await makeSource(specialModel());
    expect((await source.listFiles()).sort()).toEqual([
      '.gitmodules',
      'README.md',
      'docs/latest',
      'vendor/widget',
    ]);
  });

  test('entryMeta classifies a normal file, a symlink, and a submodule', async () => {
    const source = await makeSource(specialModel());

    expect(await source.entryMeta('README.md')).toEqual({ kind: 'file' });

    expect(await source.entryMeta('docs/latest')).toEqual({
      kind: 'symlink',
      target: '../README.md',
    });

    expect(await source.entryMeta('vendor/widget')).toEqual({
      kind: 'submodule',
      url: 'https://github.com/acme/widget.git',
      name: 'widget',
      oid: 'sub_commit_oid',
    });
  });
});

describe('GitRepoSource blame', () => {
  // A file's filtered history plus its blob at each of those commits — exactly
  // what blame() reads (fileLog → readBlob per commit → the pure algorithm).
  function blameModel() {
    const model = baseModel();
    model.logs.oid_origin_main = [
      { oid: 'c3', commit: { message: 'add import', author: { name: 'A', email: 'a@x', timestamp: 3 } }, changed: ['app.js'] },
      { oid: 'c2', commit: { message: 'use a', author: { name: 'B', email: 'b@x', timestamp: 2 } }, changed: ['app.js'] },
      { oid: 'c1', commit: { message: 'init', author: { name: 'C', email: 'c@x', timestamp: 1 } }, changed: ['app.js'] },
    ];
    model.blobs.c3 = { 'app.js': enc('import x;\nconst a = 1;\nuse(a);\n') };
    model.blobs.c2 = { 'app.js': enc('const a = 1;\nuse(a);\n') };
    model.blobs.c1 = { 'app.js': enc('const a = 1;\n') };
    return model;
  }

  test('attributes each line to the commit that last changed it', async () => {
    const source = await makeSource(blameModel());
    const rows = await source.blame('app.js');
    expect(rows.map((r) => r.line)).toEqual(['import x;', 'const a = 1;', 'use(a);']);
    // c3 added the import, c1 first declared `a`, c2 added the use().
    expect(rows.map((r) => r.commit.oid)).toEqual(['c3', 'c1', 'c2']);
    expect(rows[0].commit).toMatchObject({ message: 'add import', author: { name: 'A' } });
  });

  test('returns [] for a file with no history', async () => {
    const source = await makeSource(baseModel());
    expect(await source.blame('does/not/exist.txt')).toEqual([]);
  });
});

describe('GitRepoSource update', () => {
  test('fetches with the cloned scope and reports a real change', async () => {
    const model = baseModel();
    model.onFetch = () => {
      model.remoteHeads.main = 'oid_origin_main_2';
      model.trees.oid_origin_main_2 = ['README.md', 'src/index.js', 'NEW.md'];
    };
    const source = await makeSource(model, { singleBranch: true, depth: 5 });

    const result = await source.update();
    expect(result).toMatchObject({
      updated: true,
      changed: true,
      oldOid: 'oid_origin_main',
      newOid: 'oid_origin_main_2',
    });

    expect(model.fetchCalls).toHaveLength(1);
    expect(model.fetchCalls[0]).toMatchObject({
      ref: 'main',
      singleBranch: true,
      depth: 5,
      prune: false,
    });

    // The freshly fetched tip is what we now read.
    expect(await source.listFiles()).toContain('NEW.md');
  });

  test('reports changed:false when the tip does not move', async () => {
    const source = await makeSource(baseModel(), { singleBranch: true });
    const result = await source.update();
    expect(result.updated).toBe(true);
    expect(result.changed).toBe(false);
  });

  test('a full clone fetches all branches without a depth and prunes', async () => {
    const model = baseModel();
    const source = await makeSource(model, { singleBranch: false, depth: 0 });
    await source.update();
    expect(model.fetchCalls[0]).toMatchObject({
      ref: undefined,
      singleBranch: false,
      depth: undefined,
      prune: true,
    });
  });
});

describe('GitRepoSource checkForUpdates', () => {
  test('reports updates when the server tip is ahead of the fetched tip', async () => {
    const model = baseModel();
    // The server's main moved past the tip we last fetched (remoteHeads.main).
    model.serverHeads = { main: 'oid_server_main_new', dev: 'oid_origin_dev' };
    const source = await makeSource(model, { singleBranch: true });

    const result = await source.checkForUpdates();
    expect(result).toEqual({
      supported: true,
      hasUpdates: true,
      localOid: 'oid_origin_main',
      remoteOid: 'oid_server_main_new',
    });
    // It's an ls-remote peek, narrowed to the current branch — never a fetch.
    expect(model.listServerRefsCalls).toBe(1);
    expect(model.lastPrefix).toBe('refs/heads/main');
    expect(model.fetchCalls).toHaveLength(0);
  });

  test('reports no updates when the server tip matches the fetched tip', async () => {
    const model = baseModel();
    model.serverHeads = { main: 'oid_origin_main' }; // same as remote-tracking
    const source = await makeSource(model, { singleBranch: true });

    const result = await source.checkForUpdates();
    expect(result.supported).toBe(true);
    expect(result.hasUpdates).toBe(false);
    expect(result.remoteOid).toBe('oid_origin_main');
  });

  test('is an unsupported no-op on a tag or detached commit (no ls-remote)', async () => {
    const model = baseModel();
    const source = await makeSource(model, { singleBranch: true });
    await source.setRef({ type: 'tag', name: 'v1.0' });

    const result = await source.checkForUpdates();
    expect(result).toEqual({
      supported: false,
      hasUpdates: false,
      localOid: null,
      remoteOid: null,
    });
    expect(model.listServerRefsCalls).toBeUndefined();
  });

  test('is an unsupported no-op without a known remote URL', async () => {
    const source = await makeSource(baseModel(), { singleBranch: true, url: null });
    const result = await source.checkForUpdates();
    expect(result.supported).toBe(false);
    expect(result.hasUpdates).toBe(false);
  });

  test('wraps a network failure so the poller can stay quiet', async () => {
    const model = baseModel();
    model.onListServerRefs = () => {
      throw new Error('network down');
    };
    const source = await makeSource(model, { singleBranch: true });
    await expect(source.checkForUpdates()).rejects.toThrow(/Could not check the remote/);
  });
});

describe('normalizeRegistry', () => {
  test('reads the versioned envelope', () => {
    const repos = [{ dir: '/a', fullName: 'a' }, { dir: '/b' }];
    expect(normalizeRegistry({ version: 1, repos })).toEqual(repos);
  });

  test('migrates a legacy bare array', () => {
    const repos = [{ dir: '/a' }];
    expect(normalizeRegistry(repos)).toEqual(repos);
  });

  test('drops entries without a usable dir', () => {
    const parsed = {
      version: 1,
      repos: [{ dir: '/keep' }, { fullName: 'no-dir' }, null, { dir: '' }, 42],
    };
    expect(normalizeRegistry(parsed)).toEqual([{ dir: '/keep' }]);
  });

  test('returns [] for junk', () => {
    expect(normalizeRegistry(null)).toEqual([]);
    expect(normalizeRegistry(undefined)).toEqual([]);
    expect(normalizeRegistry(42)).toEqual([]);
    expect(normalizeRegistry({})).toEqual([]);
    expect(normalizeRegistry({ repos: 'nope' })).toEqual([]);
  });
});
