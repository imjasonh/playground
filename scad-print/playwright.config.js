import { defineConfig, devices } from '@playwright/test';

const SLANT_PORT = 4598;
const WORKER_PORT = 8788;

export default defineConfig({
  testDir: './e2e',
  // One Worker with one R2 store: tests that share digests would race.
  workers: 1,
  forbidOnly: Boolean(process.env.CI),
  retries: process.env.CI ? 1 : 0,
  reporter: 'list',
  timeout: 60_000,
  use: {
    baseURL: `http://127.0.0.1:${WORKER_PORT}`,
    trace: 'on-first-retry',
    ...devices['Desktop Chrome'],
  },
  webServer: [
    {
      command: `node e2e/fake-slant-server.js ${SLANT_PORT}`,
      url: `http://127.0.0.1:${SLANT_PORT}/v2/api/platforms`,
      reuseExistingServer: false,
    },
    {
      // A fresh local R2 store each run, and Slant 3D pointed at the fake.
      command: [
        'rm -rf .wrangler/e2e-state &&',
        `npx wrangler dev --port ${WORKER_PORT} --ip 127.0.0.1 --persist-to .wrangler/e2e-state`,
        `--var SLANT_API_BASE:http://127.0.0.1:${SLANT_PORT}/v2/api`,
        '--var SLANT_API_KEY:sl-e2e --var ORDER_PASSCODE:e2e-passcode',
      ].join(' '),
      url: `http://127.0.0.1:${WORKER_PORT}/api/config`,
      reuseExistingServer: false,
      timeout: 120_000,
    },
  ],
});
