import assert from 'node:assert/strict';
import { test } from 'node:test';

import { chargeFor, formEncode, signWebhook, verifyWebhook } from '../src/stripe.js';

test('formEncode flattens nested objects the way Stripe reads them', () => {
  const form = formEncode({ mode: 'payment', line_items: [{ quantity: 1, price_data: { unit_amount: 1499 } }], skip: undefined });
  assert.equal(form.toString(), 'mode=payment&line_items%5B0%5D%5Bquantity%5D=1&line_items%5B0%5D%5Bprice_data%5D%5Bunit_amount%5D=1499');
});

test('the charge always covers the Slant 3D cost, markup, and Stripe fee', () => {
  for (const markupPercent of [0, 7.5, 25]) {
    for (let cents = 0; cents <= 50000; cents += 37) {
      const charge = chargeFor(cents, { markupPercent });
      const fee = Math.round(charge * 0.029) + 30;
      assert.ok(charge - fee >= cents * (1 + markupPercent / 100) - 0.5, `${cents}¢ at ${markupPercent}%: charge ${charge}, fee ${fee}`);
      assert.ok(chargeFor(cents + 1, { markupPercent }) >= charge, 'the charge never drops as the cost rises');
    }
  }
  assert.equal(chargeFor(1425), 1499);
  assert.throws(() => chargeFor(14.25), RangeError);
});

test('verifyWebhook accepts any matching v1 signature in the window', async () => {
  const payload = '{"type":"x"}';
  const good = await signWebhook(payload, 'whsec_a', 1000);
  const v1 = good.split('v1=')[1];
  assert.deepEqual(await verifyWebhook(payload, `t=1000,v1=${'0'.repeat(64)},v1=${v1}`, 'whsec_a', 1100), { type: 'x' });
  await assert.rejects(verifyWebhook(payload, good, 'whsec_a', 1301), /tolerance/);
  await assert.rejects(verifyWebhook(`${payload} `, good, 'whsec_a', 1000), /does not match/);
  await assert.rejects(verifyWebhook(payload, good, 'whsec_b', 1000), /does not match/);
});
