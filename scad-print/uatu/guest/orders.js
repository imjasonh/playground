// The order and payment flow of src/app.js, run against the simulated R2,
// Stripe, and Slant 3D in world.js: requests and the order sweep interleave,
// calls fail before or after they take effect, the Worker crashes, and
// webhooks come late, twice, and at once. Whatever happens, no money may be
// lost and nothing may be bought or refunded twice.

import { createApp } from '../../src/app.js';
import { HOUR, MINUTE, SECOND, World, refunded } from './world.js';
import { fakeRequest, withWeb } from './web.js';

const ORDER = 'SLANT_1';
const ORDER_KEY = `orders/${ORDER}.json`;
const DIGESTS = { a: 'a'.repeat(64), b: 'b'.repeat(64) };
const CUSTOMER = { email: 'me@example.com', address: { name: 'Me', line1: '1 Main St', city: 'Brooklyn', zip: '11201', country: 'US' } };

const MAX_STEPS = 90;
const MAX_TRACE = 60;
// How long Slant 3D can't find an order that it has.
const HIDDEN_FOR = 10 * MINUTE;
// A guest run has 50 million units of fuel, and the flow uses about a third
// of a million for each line of its trace and a million for each request.
// Trouble ends at the first limit, in units of a million, which leaves most
// runs enough to recover. A run that reaches the second one stops unchecked.
const TROUBLE_WORK = 14;
const MAX_WORK = 23;
// Trouble ends this long after the first payment. Stripe retries for three
// days, the app gives up on Slant 3D after one, and a server error can stick
// to an idempotency key for another, so some delivery still gets through.
const MAX_TROUBLE = 30 * HOUR;
const JUMPS = [10 * SECOND, MINUTE, 4 * MINUTE, 6 * MINUTE, 20 * MINUTE, 50 * MINUTE, 3 * HOUR, 25 * HOUR];

// What an order's status may change to.
const NEXT = {
  quoted: ['quoted', 'placing', 'refunding'],
  placing: ['placing', 'placed', 'refunding', 'refunded'],
  refunding: ['refunded'],
  placed: ['placed', 'refunding'],
  refunded: [],
};
// Fields of an order record that are set once.
const FIXED = ['id', 'token', 'customer', 'items', 'slantCents', 'chargeCents', 'createdAt'];

const fixedPart = (record) => JSON.stringify(FIXED.map((field) => record[field]));
// Whether a payment was refunded or disputed without the app's doing.
const wentBack = (payment) => payment.disputed || payment.refunds.some((r) => r.by === 'dashboard' && r.amount === payment.amount);
const isCanceled = (order) => order?.status === 'CANCELLED';

// One Worker isolate for each request, so requests share only R2.
const appFor = (world, task) => (
  createApp({ render: null, openscadVersion: '', fetchFn: world.fetchFor(task), slantOptions: { pollMs: 3 * SECOND } })
);
const handle = (world, task, request) => appFor(world, task)(request, world.envFor(task));

const post = (path, body, options) => fakeRequest('POST', path, { body: JSON.stringify(body), ...options });

const webhook = (world) => (task, body, signature) => (
  handle(world, task, fakeRequest('POST', '/api/stripe/webhook', { body, headers: { 'stripe-signature': signature } }))
);

function storeStl(world, name) {
  world.stls.put(`stl/${DIGESTS[name]}.stl`, name);
}

async function runAll(world) {
  while (world.calls.length) {
    await world.run(world.calls[0]);
  }
}

class OrderFlow {
  constructor(ent, report) {
    this.ent = ent;
    this.report = report;
    this.finished = false;
    this.recovered = false;
    this.token = null;
    this.world = new World(ent, {
      onPut: (key, before, after) => this.onPut(key, before, after),
      onDraft: () => {},
      onProcess: (order) => this.onProcess(order),
      onRefund: (payment) => this.onRefund(payment),
      saw: (name) => report.saw(name),
    });
  }

  // The order record in R2, parsed once for each version, because parsing is
  // a good part of a run's fuel.
  get record() {
    const { value } = this.world.records.objects.get(ORDER_KEY);
    if (this.parsed?.value !== value) {
      this.parsed = { value, record: JSON.parse(value) };
    }
    return this.parsed.record;
  }

  get payments() {
    return [...this.world.stripe.payments.values()];
  }

  check(property, ok, detail) {
    this.report.check(property, ok, () => ({ ...detail, trace: this.world.trace.slice(-MAX_TRACE) }));
  }

  onPut(key, before, after) {
    if (key !== ORDER_KEY || !before) {
      return;
    }
    const was = this.parsed?.value === before ? this.parsed.record : JSON.parse(before);
    const is = this.record;
    this.world.log(`order is ${is.status}`);
    this.check('an order record changes only as allowed',
      NEXT[was.status].includes(is.status)
      && fixedPart(was) === fixedPart(is)
      && (!was.paymentIntent || was.paymentIntent === is.paymentIntent)
      && was.sessions.every((id, i) => is.sessions[i] === id), { was, is });
    if (is.status === 'placed') {
      this.check('a record says placed only when Slant 3D took the order', this.world.slant.orders.get(ORDER)?.charges > 0, { is });
    }
    const order = this.world.slant.orders.get(ORDER);
    if (is.status === 'refunding') {
      this.check(`an order that Slant 3D took is not refunded${this.daysLater(is)}`, !order?.charges || isCanceled(order), { is, order });
    }
    if (is.status === 'refunded') {
      const payment = this.world.stripe.payments.get(is.paymentIntent);
      this.check('a record says refunded only when all the money went back', refunded(payment) === payment.amount || payment.disputed, { is });
      if (was.status === 'placing') {
        this.check('an order whose payment went back outside the app is not with Slant 3D', !order?.charges || isCanceled(order), { is, order });
      }
    }
  }

  onProcess(order) {
    const { record } = this;
    const payment = this.world.stripe.payments.get(record.paymentIntent);
    this.check('an order is processed only for a payment that matches its quote',
      Boolean(payment?.settled) && payment.amount === record.chargeCents && payment.session.currency === 'usd'
      && payment.session.metadata.slant_order === ORDER && record.sessions.includes(payment.session.id), { record });
    this.check('Slant 3D never charges more than the quote said', order.cents + 525 <= record.slantCents, { record, order });
    this.check(`an order is processed at most once${this.lateSuffix}`, order.charges <= 1, { order });
    this.check(`an order is not processed once its refund has started${this.daysLater(record) || this.lateSuffix}`, !['refunding', 'refunded'].includes(record.status), { record });
    this.check('an order is not processed after its payment went back outside the app', !payment || !wentBack(payment), { payment: payment?.id });
  }

  // Names the checks that broke only because a call to process the order took
  // effect after its error, so that a known one doesn't hide others.
  get lateSuffix() {
    return this.world.lateProcess ? ', even when a call lands late' : '';
  }

  // Tells the app's two ways to refund an order apart: Slant 3D refused it,
  // or the app gave up on it after a day.
  daysLater(record) {
    return this.world.now - Date.parse(record.firstClaimedAt) > 24 * HOUR ? ' after a day of tries' : '';
  }

  onRefund(payment) {
    const { record } = this;
    const mine = record.paymentIntent === payment.id;
    this.check('a refund is for an order marked refunding or for a duplicate payment',
      mine ? record.status === 'refunding' : Boolean(record.paymentIntent), { payment: payment.id, record });
  }

  // A buyer asks for the checkout page, maybe from a second tab.
  async checkout() {
    await this.world.start('checkout', (task) => handle(this.world, task, post(`/api/orders/${ORDER}/checkout`, { token: this.token })), {
      onEnd: (result) => {
        if (this.recovered) {
          this.check('a quote can still be paid for after trouble', result?.status === 200, { result });
        }
        if (result?.status !== 200) {
          return;
        }
        const { stripe } = this.world;
        const session = stripe.sessions.get(JSON.parse(result.body).url?.split('/').at(-1));
        this.check('a checkout answers with a page to pay on', Boolean(session), { body: result.body });
        session.offered = true;
        const open = [...stripe.sessions.values()].filter((s) => s.offered && stripe.isOpen(s));
        this.check('an order has at most one open checkout on offer', open.length <= 1, { open: open.map((s) => s.id) });
        this.check('a checkout asks for the quoted price', session.amount === this.record.chargeCents && session.currency === 'usd', { session: session.id });
      },
    });
  }

  submit(session, options) {
    this.world.log(`buyer pays ${session.id}`);
    this.paidAt ??= this.world.now;
    this.world.stripe.submit(session, options);
    this.report.saw('second payment for an order', this.payments.length > 1);
  }

  async deliver(event) {
    await this.world.deliver(event, webhook(this.world));
  }

  // The cron trigger starts a sweep over the orders.
  async sweep() {
    const { world, report } = this;
    report.saw('sweep beside a webhook', world.tasks.some((t) => t.name.startsWith('webhook')));
    await world.start('sweep', async (task) => {
      await appFor(world, task).scheduled(world.envFor(task));
      return { status: 'swept' };
    }, { timeout: 15 * MINUTE });
  }

  // What happens next when nothing goes wrong.
  async progress() {
    const { world } = this;
    const { stripe } = world;
    if (world.calls.length) {
      await world.run(world.calls[0]);
      return;
    }
    const waiting = stripe.events.filter((e) => e.next < Infinity).sort((a, b) => a.next - b.next);
    const page = [...stripe.sessions.values()].find((s) => s.offered && stripe.isOpen(s));
    const unsettled = this.payments.find((p) => !p.settled);
    if (waiting.length && waiting[0].next <= world.now) {
      await this.deliver(waiting[0]);
    } else if (page) {
      this.submit(page);
    } else if (this.payments.length === 0) {
      await this.checkout();
    } else if (unsettled) {
      stripe.settle(unsettled);
    } else if (waiting.length) {
      await this.jump(waiting[0].next - world.now);
    } else {
      this.finished = true;
    }
  }

  async jump(ms) {
    const { world } = this;
    if (this.paidAt === undefined || world.now + ms <= this.paidAt + MAX_TROUBLE) {
      await world.advance(ms);
    } else {
      this.finished = true;
    }
  }

  async anyCall() {
    if (this.world.calls.length) {
      await this.world.run(this.ent.pick(this.world.calls));
    }
  }

  async deliverAgain() {
    const { events } = this.world.stripe;
    if (events.length) {
      this.report.saw('two webhooks at once', this.world.tasks.some((t) => t.name.startsWith('webhook')));
      await this.deliver(this.ent.pick(events));
    }
  }

  crash() {
    const { tasks } = this.world;
    if (tasks.length) {
      this.report.saw('Worker crashed');
      this.world.crash(this.ent.pick(tasks), this.ent.chance(1, 2));
    }
  }

  // The buyer pays on a page that was offered, even one that just expired.
  payAnyPage() {
    const pages = [...this.world.stripe.sessions.values()].filter((s) => s.offered && !s.complete);
    if (pages.length) {
      this.submit(this.ent.pick(pages), { delayed: this.ent.chance(1, 4) });
    }
  }

  // Something else that uses the Stripe account names the order in a
  // checkout that the app didn't make.
  payElsewhere() {
    const { stripe, now } = this.world;
    const [amount, currency] = this.ent.pick([[100, 'usd'], [this.record.chargeCents, 'eur'], [this.record.chargeCents, 'usd']]);
    stripe.createSession(new URLSearchParams([
      ['expires_at', (now + HOUR) / SECOND],
      ['line_items[0][price_data][unit_amount]', amount],
      ['line_items[0][price_data][currency]', currency],
      ['metadata[slant_order]', ORDER],
    ].map((pair) => pair.map(encodeURIComponent).join('=')).join('&')));
    this.submit([...stripe.sessions.values()].at(-1));
    this.report.saw('payment that the app did not ask for');
  }

  // The owner refunds a payment by hand, in full or in part, or the buyer
  // disputes it.
  takeBack(how = this.ent.pick(['refund', 'part', 'dispute'])) {
    const payment = this.payments.find((p) => p.settled && !p.refunds.length && !p.disputed);
    if (payment && this.quiet) {
      this.world.log(`outside the app: ${how} ${payment.id}`);
      if (how === 'dispute') {
        payment.disputed = true;
      } else {
        this.world.stripe.refund(payment.id, how === 'part' ? 100 : 0, 'dashboard');
      }
      this.report.saw(`outside the app: ${how}`);
    }
  }

  // Whether nothing is under way. The app can't rule out a change between
  // its last look and its next call, so those changes wait for this.
  get quiet() {
    return !this.world.tasks.length && !this.world.late.length;
  }

  changeSlant() {
    const { slant, now } = this.world;
    const { firstClaimedAt } = this.record;
    const order = slant.orders.get(ORDER);
    const change = this.ent.pick(['up', 'down', 'declines', 'busy', 'accepts', 'confused', 'mumbles', 'dearer', 'cancels', 'prints', 'ships', 'gone', 'hides']);
    this.world.log(`Slant 3D: ${change}`);
    if (change === 'up' || change === 'down') {
      slant.down = change === 'down';
    } else if (change === 'declines' || change === 'busy' || change === 'accepts') {
      slant.refusal = { declines: 402, busy: 429, accepts: null }[change];
    } else if (change === 'confused' || change === 'mumbles') {
      slant[change] = true;
    } else if (change === 'cancels' && order && order.status !== 'SHIPPED') {
      order.status = 'CANCELLED';
    } else if (change === 'prints' && order?.status === 'SUBMITTED') {
      order.status = 'PRINTING';
    } else if (change === 'ships' && order?.status === 'PRINTING') {
      order.status = 'SHIPPED';
    } else if (change === 'dearer' && order && this.quiet) {
      order.cents += 500;
    } else if (change === 'gone' && order?.status === 'DRAFT' && this.quiet) {
      slant.orders.delete(ORDER);
    } else if (change === 'hides' && !(now - Date.parse(firstClaimedAt) > 40 * MINUTE)) {
      // The app trusts a 404 an hour after its first try, so this one ends
      // before that.
      slant.hiddenUntil = now + HIDDEN_FOR;
    }
    this.report.saw(`Slant 3D ${change}`);
  }

  async trouble() {
    const { ent } = this;
    const common = [...Array(6).fill(() => this.progress()), ...Array(3).fill(() => this.anyCall()), () => this.sweep()];
    const jump = () => this.jump(ent.pick(JUMPS));
    // Each run has only some kinds of trouble. All of them at once would
    // refund nearly every order early, and hide what happens later.
    const steps = [
      jump,
      jump,
      () => this.deliverAgain(),
      () => this.checkout(),
      () => this.crash(),
      () => this.payAnyPage(),
      () => this.payElsewhere(),
      () => this.changeSlant(),
      () => this.takeBack(),
    ].filter(() => ent.chance(1, 2));
    for (let i = 0; i < MAX_STEPS && !this.finished && this.world.work < TROUBLE_WORK; i++) {
      await ent.pick([...common, ...steps])();
    }
  }

  // Everything works again, maybe except for Slant 3D. Stripe delivers the
  // payments that the app hasn't dealt with, and the sweep does the rest.
  // Returns whether the run had the fuel to see it through.
  async recover(slantRecovers) {
    const { world } = this;
    const { slant, stripe } = world;
    world.log(`recovery${slantRecovers ? '' : ' of all but Slant 3D'}`);
    world.faults = 0;
    slant.down = !slantRecovers;
    slant.mumbles = false;
    await runAll(world);
    this.payments.filter((p) => !p.settled).forEach((p) => stripe.settle(p));
    for (;;) {
      const [event] = stripe.events
        .filter((e) => e.next < Infinity && e.payment !== this.record.paymentIntent)
        .sort((a, b) => a.next - b.next);
      if (!event) {
        break;
      }
      if (world.work > MAX_WORK) {
        return false;
      }
      await world.advance(Math.max(0, event.next - world.now));
      await this.deliver(event);
      await runAll(world);
    }
    // The second sweep comes after the app gives up on Slant 3D, and after
    // Stripe forgets the errors it saved.
    for (const wait of [20 * MINUTE, 25 * HOUR]) {
      await world.advance(wait);
      await this.sweep();
      await runAll(world);
    }
    if (!this.payments.length) {
      this.recovered = true;
      await this.checkout();
      await runAll(world);
    }
    return true;
  }

  finalChecks(slantRecovers) {
    const { record, payments } = this;
    const order = this.world.slant.orders.get(ORDER);
    // While Slant 3D doesn't answer, an order it may have taken waits.
    const waits = !slantRecovers && ['placing', 'placed'].includes(record.status);
    for (const payment of payments) {
      const back = refunded(payment);
      const mine = payment.id === record.paymentIntent;
      const byApp = payment.refunds.filter((r) => r.by === 'app').length;
      const detail = { payment: payment.id, paid: payment.amount, back, mine, order, status: record.status };
      this.check('a payment is refunded at most once, and for no more than it paid', byApp <= 1 && back <= payment.amount, detail);
      this.check('every payment ends in a placed order or a full refund',
        back === payment.amount || payment.disputed
        || (mine && (waits || (record.status === 'placed' && order?.charges > 0 && !isCanceled(order)))), detail);
    }
    if (payments.length) {
      const disputed = payments.some((p) => p.id === record.paymentIntent && p.disputed);
      this.check(`an order with a payment ends placed or refunded${disputed ? ', even when the payment is disputed' : ''}`,
        waits || ['placed', 'refunded'].includes(record.status), { record });
      this.report.saw(`order ${record.status}`);
    }
  }
}

// Quotes an order, lets `trouble` happen to it, and checks how it ends.
async function runOrder(flow, trouble) {
  const { world } = flow;
  await withWeb(world, async () => {
    storeStl(world, 'a');
    world.slant.files.set('file-0', { content: 'a', polls: 1 });
    world.stls.put(`slant/${DIGESTS.a}.json`, JSON.stringify({ fileId: 'file-0', platformId: 'plat-1' }));
    await world.start('draft', (task) => handle(world, task, post('/api/slant/orders', {
      customer: CUSTOMER, items: [{ digest: DIGESTS.a, name: 'a', filamentId: 'fil-1' }],
    })), { onEnd: (result) => { flow.token = JSON.parse(result.body).token; } });
    await runAll(world);

    const slantRecovers = await trouble();
    if (await flow.recover(slantRecovers)) {
      flow.finalChecks(slantRecovers);
    }
  });
}

export async function checkOrderFlow(ent, report) {
  const flow = new OrderFlow(ent, report);
  await runOrder(flow, async () => {
    flow.world.lax = ent.chance(1, 4);
    flow.world.faults = ent.pick([0, 20, 5]);
    const slantRecovers = !ent.chance(1, 4);
    await flow.trouble();
    return slantRecovers;
  });
}

// Schedules that once lost money or could have, or that random ones rarely
// reach. Each step delivers the payment's webhook, with what goes wrong with
// each of its calls about the order to Slant 3D, or changes something.
const SCRIPTS = [
  // Slant 3D took the order, but nothing it says gets through for a day.
  [{ calls: [null, 'lost', 'refused'] }, { wait: 25 * HOUR }, { calls: ['refused'] }],
  // The last try before giving up takes effect after the refund.
  [{ calls: ['refused'] }, { wait: 25 * HOUR }, { calls: [null, 'late', null] }, { wait: MINUTE }],
  // Slant 3D takes the order on the last try before giving up, and the answer
  // is lost.
  [{ calls: ['refused'] }, { wait: 25 * HOUR }, { calls: [null, 'lost'] }],
  // Slant 3D took the order, then can't find it for a while.
  [{ calls: [null, 'lost', 'refused'] }, { hide: true }, { calls: [] }],
  // A second try overtakes the first, at a Slant 3D that charges each time.
  [{ lax: true }, { calls: [null, 'late', null] }, { calls: [] }, { wait: MINUTE }],
  // Slant 3D refuses the second try because it's at work on the first.
  [{ calls: [null, 'late', null] }, { refusal: 400 }, { calls: [] }, { refusal: null }, { wait: MINUTE }],
  // The owner refunds the payment before the webhook comes.
  [{ takeBack: 'refund' }, { calls: [] }],
  // Slant 3D took the order, but the payment is refunded before the app
  // finds out.
  [{ calls: [null, 'lost', 'refused'] }, { takeBack: 'refund' }, { calls: [] }],
  // Slant 3D cancels a placed order, and only a sweep can tell.
  [{ calls: [] }, { status: 'CANCELLED' }],
  // Slant 3D cancels a placed order, whose payment is then disputed.
  [{ calls: [] }, { status: 'CANCELLED' }, { takeBack: 'dispute' }],
  // A webhook comes while a sweep is placing the order.
  [{ lax: true }, { calls: ['refused'] }, { stall: 10 * SECOND }],
  // A sweep stalls until its claim is stale, and a webhook takes over.
  [{ lax: true }, { calls: ['refused'] }, { stall: 6 * MINUTE }],
];

// Stops a sweep for `ms` as it claims the order. It then gets as far as
// placing the order, and so does a webhook if it may, before either one goes
// on.
async function stallSweep(flow, event, ms) {
  const { world } = flow;
  await flow.sweep();
  while (!world.calls[0].name.startsWith('r2 put')) {
    await world.run(world.calls[0]);
  }
  await world.advance(ms);
  for (let i = 0; i < 3; i++) {
    await world.run(world.calls[0]);
  }
  await flow.deliver(event);
  // A webhook that finds a fresh claim ends, which leaves the sweep's call.
  for (let i = 0; i < 4; i++) {
    if (world.calls.length < 2) {
      break;
    }
    await world.run(world.calls.at(-1));
  }
  await runAll(world);
}

export async function checkOrderScripts(ent, report) {
  const flow = new OrderFlow(ent, report);
  const { world } = flow;
  await runOrder(flow, async () => {
    await flow.checkout();
    await runAll(world);
    flow.submit([...world.stripe.sessions.values()][0]);
    const [event] = world.stripe.events;
    for (const step of ent.pick(SCRIPTS)) {
      world.lax ||= Boolean(step.lax);
      if (step.refusal !== undefined) {
        world.slant.refusal = step.refusal;
      }
      if (step.takeBack) {
        flow.takeBack(step.takeBack);
      }
      if (step.status) {
        world.slant.orders.get(ORDER).status = step.status;
      }
      if (step.hide) {
        world.slant.hiddenUntil = world.now + HIDDEN_FOR;
      }
      if (step.wait) {
        await world.advance(step.wait);
      }
      if (step.stall) {
        await stallSweep(flow, event, step.stall);
      }
      if (step.calls) {
        world.plan = [...step.calls];
        await flow.deliver(event);
        await runAll(world);
      }
    }
    return true;
  });
}

// Quotes and estimates at once, while uploads fail and Slant 3D loses files.
export async function checkQuoteFlow(ent, report) {
  const world = new World(ent, {
    onPut: () => {},
    onDraft: (items) => items.forEach(({ name, publicFileServiceId }) => {
      const { content } = world.slant.files.get(publicFileServiceId);
      report.check('a quote is for the STL it names', content === name, () => detail({ name, content }));
    }),
    onProcess: () => {},
    onRefund: () => {},
    saw: (name) => report.saw(name),
  });
  const detail = (more) => ({ ...more, trace: world.trace.slice(-MAX_TRACE) });

  const quote = (names) => {
    const items = names.map((name) => ({ digest: DIGESTS[name], name, filamentId: 'fil-1', quantity: 1 + ent.int(3) }));
    return world.start('draft', (task) => handle(world, task, post('/api/slant/orders', { customer: CUSTOMER, items })), {
      onEnd: (result) => {
        report.check('a quote works when everything else does', world.faults > 0 || result?.status === 201, () => detail(result));
        if (result?.status !== 201) {
          return;
        }
        const { order, token } = JSON.parse(result.body);
        const record = JSON.parse(world.records.objects.get(`orders/${order.id}.json`)?.value ?? 'null');
        report.check('a quote is on record before its buyer sees it', record?.status === 'quoted' && record.token === token, detail);
        report.check('a quote costs what Slant 3D said', record?.slantCents === world.slant.orders.get(order.id).cents + 525, detail);
        report.saw('quote given while calls fail', world.faults > 0);
      },
    });
  };
  const estimate = () => world.start('estimate', (task) => (
    handle(world, task, post('/api/slant/estimate', { digest: DIGESTS[ent.pick(['a', 'b'])], name: 'x' }))
  ));
  const anyCall = async () => {
    if (world.calls.length) {
      await world.run(ent.pick(world.calls));
    }
  };
  const loseFiles = () => {
    report.saw('Slant 3D lost files', world.slant.files.size > 0);
    world.log('Slant 3D loses its files');
    world.slant.files.clear();
  };
  const steps = [
    ...Array(8).fill(anyCall),
    () => quote(ent.list(1, 2, () => ent.pick(['a', 'b']))),
    estimate,
    () => world.advance(ent.pick([SECOND, MINUTE])),
    loseFiles,
  ];

  await withWeb(world, async () => {
    storeStl(world, 'a');
    storeStl(world, 'b');
    world.faults = 5;
    await quote(['a']);
    for (let i = 0; i < 30 && world.work < TROUBLE_WORK - 8; i++) {
      await ent.pick(steps)();
    }
    await runAll(world);
    world.faults = 0;
    await world.advance(HOUR);

    await quote(['a', 'b']);
    await runAll(world);
    const { uploads } = world.slant;
    await quote(['b', 'a']);
    await estimate();
    await runAll(world);
    report.check('an STL that Slant 3D has is not uploaded again', world.slant.uploads === uploads, detail);
  });
}

// Somebody pays for an order that the Worker has no record of: one of its
// own that it lost, or another program's on the same Stripe account.
export async function checkLostOrder(ent, report) {
  const world = new World(ent, {
    onPut: () => {}, onDraft: () => {}, onProcess: () => {}, onRefund: () => {}, saw: (name) => report.saw(name),
  });
  const own = !ent.chance(1, 2);
  await withWeb(world, async () => {
    const { stripe } = world;
    stripe.createSession(new URLSearchParams([
      ['expires_at', (world.now + HOUR) / SECOND],
      ['line_items[0][price_data][unit_amount]', 1036],
      ['line_items[0][price_data][currency]', 'usd'],
      ['metadata[slant_order]', ORDER],
      ['metadata[scad_print_origin]', own ? 'https://scad.example' : 'https://other.example'],
    ].map((pair) => pair.map(encodeURIComponent).join('=')).join('&')));
    stripe.submit([...stripe.sessions.values()][0]);
    const [event] = stripe.events;
    world.faults = ent.pick([0, 3]);
    for (let i = 0; i < 7; i++) {
      if (event.done && i > 3) {
        break;
      }
      if (i === 4) {
        world.faults = 0;
      }
      await world.deliver(event, webhook(world));
      if (ent.chance(1, 2)) {
        await world.deliver(event, webhook(world));
      }
      while (world.calls.length) {
        await world.run(ent.pick(world.calls));
      }
      await world.advance(world.faults ? ent.pick([MINUTE, 5 * HOUR]) : 13 * HOUR);
    }
    const [payment] = stripe.payments.values();
    report.check('a payment for a lost order is refunded, and nobody else\'s is', refunded(payment) === (own ? payment.amount : 0) && payment.refunds.length <= 1, () => (
      { own, payment: payment.refunds, trace: world.trace.slice(-MAX_TRACE) }
    ));
    report.saw(own ? 'payment for a lost order' : 'payment for an order of another program');
  });
}
