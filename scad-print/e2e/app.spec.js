import { expect, test } from '@playwright/test';

import { makeZip } from '../test/helpers.js';

const results = (page) => page.locator('#results > li');

test('the editor sample renders, previews, downloads, and caches', async ({ page }) => {
  await page.goto('/');
  await expect(page.locator('#meta')).toContainText('OpenSCAD 2026.07.26');
  await page.locator('#render-editor').click();

  const row = results(page).first();
  await expect(row.locator('.chip')).toHaveText('rendered', { timeout: 30_000 });
  await expect(row).toContainText('model.scad');
  await expect(row.locator('.result-meta').first()).toContainText('mm');
  await expect(page.locator('#viewer canvas')).toBeVisible();
  await expect(page.locator('#viewer-label')).toContainText('model.scad');

  const [download] = await Promise.all([page.waitForEvent('download'), row.getByRole('link', { name: 'Download model.stl' }).click()]);
  expect(download.suggestedFilename()).toBe('model.stl');

  await page.locator('#render-editor').click();
  await expect(row.locator('.chip')).toHaveText('cached');
});

test('a syntax error shows the OpenSCAD log', async ({ page }) => {
  await page.goto('/');
  await page.locator('#editor').fill('cube(;');
  await page.locator('#editor').press('Control+Enter');
  const row = results(page).first();
  await expect(row.locator('.chip')).toHaveText('error');
  await row.locator('summary').click();
  await expect(row.locator('pre')).toContainText('Parser error');
});

test('a zip renders every top-level model and skips libraries and docs', async ({ page }) => {
  await page.goto('/');
  await page.getByRole('tab', { name: 'Files or .zip' }).click();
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
  await expect(results(page).locator('.chip')).toHaveText(['rendered', 'rendered'], { timeout: 30_000 });
  await page.locator('#show-all').click();
  await expect(page.locator('#viewer-label')).toHaveText('2 models');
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
  await expect(results(page).first().locator('.chip')).toHaveText('rendered', { timeout: 30_000 });
  await expect(results(page).first()).toContainText('20.0 × 10.0 × 5.0 mm');
});

test('estimate, quote, and pay for a print with Slant 3D', async ({ page }) => {
  await page.goto('/');
  await page.locator('#editor-name').fill('coaster');
  await page.locator('#editor').fill('cylinder(h = 4, r = 45, $fn = 64);');
  await page.locator('#render-editor').click();
  await expect(results(page).first().locator('.chip')).toHaveText(/rendered|cached/, { timeout: 30_000 });

  await expect(page.locator('#print-card')).toBeVisible();
  const filament = page.getByLabel('Filament for coaster.scad');
  await expect(filament).toHaveValue('fil-black');
  await expect(filament.locator('option')).toHaveText(['PLA BLACK', 'PLA RED']);
  await filament.selectOption('fil-red');
  await page.getByLabel('Quantity of coaster.stl').fill('2');
  await page.getByRole('button', { name: 'Estimate' }).click();
  await expect(page.locator('.estimate')).toHaveText('$4.50 each · $9.00 for 2 · 13 g');

  const form = page.locator('#ship-form');
  await form.getByLabel('Name').fill('Ada Lovelace');
  await form.getByLabel('Email').fill('ada@example.com');
  await form.getByLabel('Address').fill('1 Analytical Way');
  await form.getByLabel('City').fill('Brooklyn');
  await form.getByLabel('State / region').fill('NY');
  await form.getByLabel('ZIP / postal code').fill('11201');
  await page.locator('#quote-button').click();

  await expect(page.locator('#order-id')).toHaveText('SLANT_123');
  await expect(page.locator('#order-status')).toHaveText('DRAFT');
  await expect(page.locator('#order-total')).toHaveText('$14.25');
  await expect(page.locator('#print-status')).toHaveText('Quote ready. Nothing has been charged yet.');

  page.on('dialog', (dialog) => dialog.accept());
  await page.locator('#passcode').fill('wrong');
  await page.locator('#pay-button').click();
  await expect(page.locator('#print-status')).toContainText('passcode');
  await expect(page.locator('#order-status')).toHaveText('DRAFT');

  await page.locator('#passcode').fill('e2e-passcode');
  await page.locator('#pay-button').click();
  await expect(page.locator('#order-status')).toHaveText('PAID');
  await expect(page.locator('#pay-button')).toBeHidden();
  await expect(page.locator('#print-status')).toContainText('Order SLANT_123 placed: PAID');
});
