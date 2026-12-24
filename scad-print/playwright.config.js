import { defineConfig, devices } from '@playwright/test';

const FAKES_PORT = 4598;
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
      command: `node e2e/fake-services.js ${FAKES_PORT} http://127.0.0.1:${WORKER_PORT}`,
      url: `http://127.0.0.1:${FAKES_PORT}/v2/api/platforms`,
      reuseExistingServer: false,
    },
    {
      // A fresh local R2 store each run, and Slant 3D and Stripe pointed at
      // the fakes.
      command: [
        'rm -rf .wrangler/e2e-state &&',
        `npx wrangler dev --port ${WORKER_PORT} --ip 127.0.0.1 --persist-to .wrangler/e2e-state`,
        `--var SLANT_API_BASE:http://127.0.0.1:${FAKES_PORT}/v2/api --var SLANT_API_KEY:sl-e2e`,
        `--var STRIPE_API_BASE:http://127.0.0.1:${FAKES_PORT}/v1 --var STRIPE_SECRET_KEY:sk_test_e2e`,
        '--var STRIPE_WEBHOOK_SECRET:whsec_fake',
      ].join(' '),
      url: `http://127.0.0.1:${WORKER_PORT}/api/config`,
      reuseExistingServer: false,
      timeout: 120_000,
    },
  ],
});
