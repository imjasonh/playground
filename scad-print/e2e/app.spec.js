import { expect, test } from '@playwright/test';

import { makeZip } from '../test/helpers.js';

const results = (page) => page.locator('#results > li');

async function fillShipping(page) {
  const form = page.locator('#ship-form');
  await form.getByLabel('Name', { exact: true }).fill('Ada Lovelace');
  await form.getByLabel('Email').fill('ada@example.com');
  await form.getByLabel('Street address').fill('1 Analytical Way');
  await form.getByLabel('City').fill('Brooklyn');
  await form.getByLabel('State or region').fill('NY');
  await form.getByLabel('ZIP or postal code').fill('11201');
}

test('the editor sample renders on load, downloads, and then comes from the cache', async ({ page }) => {
  await page.goto('/');
  await expect(page.locator('#meta')).toContainText('OpenSCAD 2026.07.26');

  const row = results(page).first();
  await expect(row.locator('.result-meta')).toContainText('rendered in', { timeout: 30_000 });
  await expect(row).toContainText('model.scad');
  await expect(row.locator('.result-meta')).toContainText('mm');
  await expect(page.locator('#viewer canvas')).toBeVisible();
  await expect(page.locator('#viewer-empty')).toBeHidden();

  const [download] = await Promise.all([page.waitForEvent('download'), row.getByRole('link', { name: 'Download model.stl' }).click()]);
  expect(download.suggestedFilename()).toBe('model.stl');

  await page.locator('#render-editor').click();
  await expect(row.locator('.result-meta')).toContainText('from cache');
});

test('a syntax error shows the OpenSCAD log', async ({ page }) => {
  await page.goto('/');
  await expect(results(page).first().locator('.result-meta')).toBeVisible({ timeout: 30_000 });
  await page.locator('#editor').fill('cube(;');
  await page.locator('#editor').press('Control+Enter');
  const row = results(page).first();
  await expect(row.locator('.state')).toHaveText('Failed');
  await expect(row.locator('pre')).toContainText('Parser error');
});

test('a model that uses something missing is marked incomplete, even from the cache', async ({ page }) => {
  await page.goto('/');
  await expect(results(page).first().locator('.result-meta')).toBeVisible({ timeout: 30_000 });
  await page.locator('#editor').fill('cube(5); fancy();');
  const row = results(page).first();
  for (const source of ['rendered in', 'from cache']) {
    await page.locator('#editor').press('Control+Enter');
    await expect(row.locator('.result-meta')).toContainText(source);
    await expect(row.locator('.state')).toHaveText('Incomplete');
    await expect(row.locator('.result-meta')).toContainText('a part is missing');
    await expect(row.locator('pre')).toContainText("Ignoring unknown module 'fancy'");
  }
});

test('the source tabs follow the arrow keys', async ({ page }) => {
  await page.goto('/');
  await page.getByRole('tab', { name: 'Editor' }).focus();
  await page.keyboard.press('ArrowRight');
  await expect(page.getByRole('tab', { name: 'Files' })).toHaveAttribute('aria-selected', 'true');
  await expect(page.getByRole('button', { name: 'Choose files' })).toBeVisible();
  await page.keyboard.press('ArrowRight');
  await expect(page.getByRole('tab', { name: 'GitHub' })).toBeFocused();
  await expect(page.locator('#gh-repo')).toBeVisible();
});

test('a zip renders every top-level model and skips libraries and docs', async ({ page }) => {
  await page.goto('/');
  await page.getByRole('tab', { name: 'Files' }).click();
  const zip = makeZip([
    { path: 'parts/lib/shapes.scad', text: 'module peg(h){ cylinder(h=h, r=3, $fn=32); }' },
    { path: 'parts/short.scad', text: 'use <lib/shapes.scad>\npeg(5);' },
    { path: 'parts/tall.scad', text: 'use <lib/shapes.scad>\npeg(20);' },
    { path: 'parts/README.md', text: '# Pegs' },
  ]);
  await page.locator('#file-input').setInputFiles({ name: 'pegs.zip', mimeType: 'application/zip', buffer: zip });

  await expect(page.locator('#project-hint')).toContainText('3 .scad files');
  await expect(page.locator('#project-hint')).toContainText('Skipped 1 non-.scad file');
  await expect(page.getByLabel('parts/lib/shapes.scad')).not.toBeChecked();
  await expect(page.getByLabel('parts/short.scad')).toBeChecked();

  await page.locator('#render-project').click();
  await expect(results(page)).toHaveCount(2);
  await expect(results(page).locator('.result-meta')).toContainText(['rendered in', 'rendered in'], { timeout: 30_000 });
  await page.locator('#show-all').click();
  await expect(page.locator('#viewer-label')).toContainText('All 2 models');
});

test('loading a project while the sample renders leaves the render buttons usable', async ({ page }) => {
  const { promise: release, resolve } = Promise.withResolvers();
  let held = false;
  await page.route('**/api/render', async (route) => {
    if (!held) {
      held = true;
      await release;
    }
    await route.continue();
  });
  await page.goto('/');
  await expect(results(page).first().locator('.state')).toHaveText('Rendering…');
  await expect(page.locator('#render-editor')).toBeDisabled();

  await page.getByRole('tab', { name: 'Files' }).click();
  const zip = makeZip([
    { path: 'a.scad', text: 'cube(3);' },
    { path: 'b.scad', text: 'sphere(3);' },
  ]);
  await page.locator('#file-input').setInputFiles({ name: 'two.zip', mimeType: 'application/zip', buffer: zip });
  await expect(page.locator('#project-hint')).toContainText('2 .scad files');
  resolve();
  await expect(page.locator('#render-project')).toBeEnabled();
  await expect(page.locator('#render-editor')).toBeEnabled();
});

test('a render over the rate limit waits out Retry-After and tries again', async ({ page }) => {
  let limited = false;
  await page.route('**/api/render', async (route) => {
    if (!limited) {
      limited = true;
      await route.fulfill({ status: 429, headers: { 'retry-after': '2' }, json: { error: 'too many renders from your address; wait a minute' } });
      return;
    }
    await route.continue();
  });
  await page.goto('/');
  const row = results(page).first();
  await expect(row.locator('.state')).toHaveText('Waiting');
  await expect(row.locator('.result-meta')).toHaveText(/too many renders this minute; trying again in [12] s/);
  await expect(row.locator('.result-meta')).toContainText('mm', { timeout: 30_000 });
  await expect(row.locator('.state')).toHaveCount(0);
});

test('loads .scad files from a GitHub repository', async ({ page }) => {
  await page.route('https://api.github.com/repos/octo/models/git/trees/main?recursive=1', (route) => route.fulfill({
    json: {
      tree: [
        { type: 'blob', path: 'boxes/box.scad', size: 20 },
        { type: 'blob', path: 'boxes/README.md', size: 5 },
        { type: 'blob', path: 'other/ball.scad', size: 20 },
      ],
    },
    headers: { 'access-control-allow-origin': '*' },
  }));
  await page.route('https://raw.githubusercontent.com/octo/models/main/boxes/box.scad', (route) => route.fulfill({
    body: 'cube([20, 10, 5]);',
    headers: { 'access-control-allow-origin': '*' },
  }));

  await page.goto('/');
  await page.getByRole('tab', { name: 'GitHub' }).click();
  await page.locator('#gh-repo').fill('https://github.com/octo/models');
  await page.locator('#gh-ref').fill('main');
  await page.locator('#gh-path').fill('boxes');
  await page.getByRole('button', { name: 'Load .scad files' }).click();

  await expect(page.locator('#project-title')).toContainText('octo/models');
  await expect(page.locator('#file-list li')).toHaveText(['boxes/box.scad']);
  await page.locator('#render-project').click();
  await expect(results(page)).toHaveCount(1);
  await expect(results(page).first().locator('.result-meta')).toContainText('20.0 × 10.0 × 5.0 mm', { timeout: 30_000 });
});

test('price, quote, and pay for a print through Stripe Checkout', async ({ page }) => {
  await page.goto('/');
  await page.locator('#editor-name').fill('coaster');
  await page.locator('#editor').fill('cylinder(h = 4, r = 45, $fn = 64);');
  await page.locator('#render-editor').click();
  await expect(results(page).first()).toContainText('coaster.scad');
  await expect(results(page).first().locator('.result-meta')).toContainText('mm', { timeout: 30_000 });

  await expect(page.locator('#print-card')).toBeVisible();
  const filament = page.getByLabel('Filament for coaster.scad');
  await expect(filament).toHaveValue('fil-black');
  await expect(filament.locator('option')).toHaveText(['PLA BLACK', 'PLA RED']);
  await filament.selectOption('fil-red');
  const quantity = page.getByLabel('Quantity of coaster.stl');
  await quantity.fill('2');
  await page.getByRole('button', { name: 'Get a price for coaster.stl' }).click();
  await expect(page.locator('.estimate')).toHaveText('$4.50 each · $9.00 for 2 · 13 g each');

  // Editing the model keeps the filament and quantity picked for it.
  await page.locator('#editor').fill('cylinder(h = 5, r = 45, $fn = 64);');
  await page.locator('#render-editor').click();
  await expect(results(page).first().locator('.result-meta')).toContainText('× 5.0 mm', { timeout: 30_000 });
  await expect(filament).toHaveValue('fil-red');
  await expect(quantity).toHaveValue('2');

  await fillShipping(page);
  await page.getByRole('button', { name: 'Get a quote with shipping' }).click();

  const receipt = page.locator('#order-box');
  await expect(page.locator('#receipt-heading')).toHaveText('Your quote');
  await expect(page.locator('#receipt-heading')).toBeFocused();
  await expect(page.locator('#order-id')).toHaveText('SLANT_123');
  await expect(receipt.locator('.receipt-items')).toContainText('coaster.stl');
  await expect(receipt.locator('.receipt-items')).toContainText('PLA RED');
  await expect(page.locator('#order-printing')).toHaveText('$9.00');
  await expect(page.locator('#order-fee')).toHaveText('$0.74');
  await expect(page.locator('#order-total')).toHaveText('$14.99');
  await expect(page.locator('#order-ship')).toContainText('1 Analytical Way');
  const pay = page.getByRole('button', { name: 'Pay $14.99 with Stripe' });
  await expect(pay).toBeEnabled();

  await quantity.fill('3');
  await quantity.dispatchEvent('change');
  await expect(page.locator('#receipt-status')).toHaveText('Your order changed. Update the quote to pay.');
  await expect(pay).toBeDisabled();
  await quantity.fill('2');
  await page.getByRole('button', { name: 'Update quote' }).click();
  await expect(page.locator('#order-id')).toHaveText('SLANT_124');
  await expect(pay).toBeEnabled();

  await pay.click();
  await expect(page).toHaveTitle('Fake Stripe Checkout');
  await page.getByRole('link', { name: 'Back to scad-print' }).click();
  await expect(page.locator('#print-heading')).toHaveText('Payment canceled');
  await expect(page.locator('#receipt-status')).toHaveText('Nothing was charged. Your quote is still open.');

  await page.getByRole('button', { name: 'Pay $14.99 with Stripe' }).click();
  await expect(page).toHaveTitle('Fake Stripe Checkout');
  await page.getByRole('button', { name: 'Pay $14.99' }).click();
  await expect(page).toHaveURL(/\?order=SLANT_124&session=cs_test_\d+$/);
  await expect(page.locator('#print-heading')).toHaveText('Thanks for your order');
  await expect(page.locator('#order-state')).toHaveText('Paid and placed. Slant 3D will start printing it soon.');
  await expect(page.locator('.workspace')).toBeHidden();
  await expect(page.locator('#pay-button')).toBeHidden();
  await expect(page.locator('#order-ref-label')).toHaveText('Order');
});

test('a quote that comes back after an address edit is stale and can’t be paid', async ({ page }) => {
  await page.goto('/');
  await page.locator('#editor-name').fill('washer');
  await page.locator('#editor').fill('difference() { cylinder(h = 2, r = 10, $fn = 48); cylinder(h = 5, r = 4, $fn = 48, center = true); }');
  await page.locator('#render-editor').click();
  await expect(results(page).first().locator('.result-meta')).toContainText('mm', { timeout: 30_000 });
  await expect(page.locator('#print-card')).toBeVisible();
  await fillShipping(page);

  const { promise: release, resolve } = Promise.withResolvers();
  await page.route('**/api/slant/orders', async (route) => {
    await release;
    await route.continue();
  });
  const sent = page.waitForRequest('**/api/slant/orders');
  await page.getByRole('button', { name: 'Get a quote with shipping' }).click();
  await sent;
  await page.locator('#ship-form').getByLabel('Street address').fill('2 Difference Engine Rd');
  resolve();

  await expect(page.locator('#order-ship')).toContainText('1 Analytical Way');
  await expect(page.locator('#order-box')).toHaveClass(/stale/);
  await expect(page.locator('#receipt-status')).toHaveText('Your order changed. Update the quote to pay.');
  await expect(page.locator('#pay-button')).toBeDisabled();

  await page.unroute('**/api/slant/orders');
  await page.getByRole('button', { name: 'Update quote' }).click();
  await expect(page.locator('#order-ship')).toContainText('2 Difference Engine Rd');
  await expect(page.locator('#order-box')).not.toHaveClass(/stale/);
  await expect(page.locator('#pay-button')).toBeEnabled();
});

// An order as GET /api/orders/:id returns it, for pages that mock that call.
const mockOrder = (status, extra = {}) => ({
  order: {
    id: 'SLANT_900',
    status,
    items: [{ name: 'cube.stl', quantity: 1, filamentId: 'fil-black' }],
    printingCost: 4.5,
    deliveryCost: 5.75,
    slantTotal: 10.25,
    total: 10.99,
    serviceFee: 0.74,
    shipTo: { name: 'Ada Lovelace', line1: '1 Analytical Way', city: 'Brooklyn', state: 'NY', zip: '11201', country: 'US', email: 'ada@example.com' },
    error: null,
    placedAt: null,
  },
  ...extra,
});

// Answers each status poll with the next reply; the last one repeats.
async function mockStatus(page, replies) {
  let n = 0;
  await page.route('**/api/orders/SLANT_900?session=cs_test_mock', (route) => {
    const reply = replies[Math.min(n++, replies.length - 1)];
    return reply.status ? route.fulfill({ status: reply.status, json: { error: reply.error } }) : route.fulfill({ json: reply });
  });
}

test('back from Stripe before the webhook, the paid quote waits without a Pay button', async ({ page }) => {
  await mockStatus(page, [
    { status: 500, error: 'boom' },
    mockOrder('quoted'),
    mockOrder('quoted'),
    mockOrder('placed', {
      shipping: {
        status: 'SHIPPED',
        arriveBy: null,
        tracking: { trackingNumber: '1Z999', trackingUrl: 'https://carrier.example/track/1Z999', carrier: 'UPS' },
      },
    }),
  ]);
  await page.goto('/?order=SLANT_900&session=cs_test_mock');
  await expect(page.locator('#print-heading')).toHaveText('Thanks for your order');
  await expect(page.locator('#print-status')).toHaveText('Couldn’t check on the order: boom. Trying again in 3 s.');

  await expect(page.locator('#order-state')).toHaveText('Payment received. Waiting for Stripe to confirm it…', { timeout: 10_000 });
  await expect(page.locator('#print-status')).toBeEmpty();
  await expect(page.locator('#pay-button')).toBeHidden();
  await expect(page.locator('#order-ref-label')).toHaveText('Order');

  await expect(page.locator('#order-state')).toHaveText('Shipped. Tracking number 1Z999 (UPS).', { timeout: 10_000 });
  await expect(page.locator('#order-state').getByRole('link', { name: 'Tracking number 1Z999' })).toHaveAttribute('href', 'https://carrier.example/track/1Z999');
  await expect(page.locator('#pay-button')).toBeHidden();
});

test('a paid order that is refunded shows even when the config fails to load', async ({ page }) => {
  await page.route('**/api/config', (route) => route.fulfill({ status: 500, json: { error: 'down' } }));
  const refunding = mockOrder('refunding');
  refunding.order.error = 'Slant 3D’s price went up from $10.25 to $12.00';
  await mockStatus(page, [refunding, { ...refunding, order: { ...refunding.order, status: 'refunded' } }]);
  await page.goto('/?order=SLANT_900&session=cs_test_mock');
  await expect(page.locator('#order-state')).toHaveText('The order couldn’t be placed, so your payment is being refunded. Slant 3D’s price went up from $10.25 to $12.00');
  await expect(page.locator('#order-state')).toHaveText('Refunded. The order couldn’t be placed. Slant 3D’s price went up from $10.25 to $12.00', { timeout: 10_000 });
  await expect(page.locator('#receipt-status')).toHaveText('Stripe is returning the payment to your card.');
  await expect(page.locator('#pay-button')).toBeHidden();
});
