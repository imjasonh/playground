// A small world for the Worker to run in: its R2 buckets, Stripe, Slant 3D,
// a clock, and a scheduler that decides when each request's next call to one
// of them happens and how it goes wrong.
//
// A request stops at every external call until the scheduler runs that call,
// so requests interleave at exactly the points where they can in production,
// and a crash at any await is a request whose call never answers.

import { SLANT_API } from '../../src/slant.js';
import { STRIPE_API, signWebhook } from '../../src/stripe.js';

export const SECOND = 1000;
export const MINUTE = 60 * SECOND;
export const HOUR = 60 * MINUTE;

// Stripe hangs up on a webhook that takes longer than this, and Cloudflare
// then cancels the request.
const WEBHOOK_TIMEOUT = 30 * SECOND;
const CALL_MS = 100;
// The app gives up on a call to Stripe or Slant 3D after this long.
const CALL_TIMEOUT = 20 * SECOND;
// How long a service may go on with a call after its gateway gave up on it.
const LATE_MS = 40 * SECOND;
// Stripe forgets an idempotency key, and the answer it saved, after a day.
const KEY_TTL = 24 * HOUR;
// Stripe's waits between deliveries in live mode, and when it stops.
const RETRY_WAITS = [0, 5 * MINUTE, 30 * MINUTE, 2 * HOUR, 5 * HOUR, 10 * HOUR];
const LAST_WAIT = 12 * HOUR;
const RETRY_WINDOW = 72 * HOUR;

const WEBHOOK_SECRET = 'whsec_uatu';

// The services that the app fetches from, and where their URLs start.
const SERVICES = [['stripe', STRIPE_API], ['slant', SLANT_API], ['s3', '']];

// A call's outcomes. `refused` changes nothing, `lost` takes effect but
// answers with an error, and `late` answers with an error first and takes
// effect afterwards.
const OUTCOMES = ['refused', 'lost', 'late'];

const reply = (status, data) => ({ status, data });

// How much of a payment went back.
export const refunded = (payment) => payment.refunds.reduce((sum, r) => sum + r.amount, 0);

class Bucket {
  constructor(world) {
    this.world = world;
    this.objects = new Map();
    this.version = 0;
  }

  // The R2 binding that one request sees.
  bindingFor(task) {
    const call = (name, changes, run) => this.world.call(task, `r2 ${name}`, changes, run);
    return {
      get: (key) => call(`get ${key}`, false, () => this.read(key)),
      head: (key) => call(`head ${key}`, false, () => this.read(key)),
      list: ({ prefix, startAfter }) => call(`list ${prefix}`, false, () => this.list(prefix, startAfter)),
      put: (key, value, options = {}) => call(`put ${key}`, true, () => this.put(key, value, options.onlyIf, task)),
    };
  }

  read(key) {
    const object = this.objects.get(key);
    return object ? {
      etag: object.etag,
      json: async () => JSON.parse(object.value),
      arrayBuffer: async () => object.value,
    } : null;
  }

  list(prefix, startAfter = '') {
    const keys = [...this.objects.keys()].filter((key) => key.startsWith(prefix) && key > startAfter).sort();
    return { objects: keys.map((key) => ({ key })), truncated: false };
  }

  put(key, value, { etagMatches, etagDoesNotMatch } = {}, task = null) {
    const now = this.objects.get(key);
    if (etagMatches !== undefined && now?.etag !== etagMatches) {
      this.world.log(`${task?.name} lost the race to write ${key}`);
      this.world.saw('conditional write refused');
      return null;
    }
    if (etagDoesNotMatch !== undefined && now && (etagDoesNotMatch === '*' || now.etag === etagDoesNotMatch)) {
      return null;
    }
    const object = { value, etag: `v${++this.version}` };
    this.objects.set(key, object);
    this.world.onPut(key, now?.value, value);
    return { etag: object.etag };
  }
}

class FakeStripe {
  constructor(world) {
    this.world = world;
    this.sessions = new Map();
    this.payments = new Map();
    this.saved = new Map();
    this.events = [];
  }

  // Runs one API call. A POST with a key that was used in the last day gets
  // the first answer again, even if that was a server error.
  handle(method, path, { headers, body = '' }) {
    const key = headers['idempotency-key'];
    const seen = this.saved.get(key);
    if (key && seen && this.world.now - seen.at < KEY_TTL) {
      this.world.saw('Stripe answered from an idempotency key');
      return seen.body === body ? seen.answer : reply(400, { error: { message: 'key reused with other parameters' } });
    }
    const answer = this.run(method, path, new URLSearchParams(body));
    if (key) {
      this.saved.set(key, { body, answer, at: this.world.now });
    }
    return answer;
  }

  // Stripe fails a call after it saved the key, so retries fail too.
  failAndSave({ headers, body }) {
    const answer = reply(500, { error: { message: 'an error occurred' } });
    const key = headers['idempotency-key'];
    const seen = this.saved.get(key);
    if (key && !(seen && this.world.now - seen.at < KEY_TTL)) {
      this.saved.set(key, { body, answer, at: this.world.now });
      this.world.saw('Stripe saved a server error under a key');
    }
    return answer;
  }

  run(method, path, form) {
    if (path === '/checkout/sessions') {
      return this.createSession(form);
    }
    if (path === '/refunds') {
      return this.refund(form.get('payment_intent'), Number(form.get('amount') ?? 0), 'app');
    }
    if (path.startsWith('/payment_intents/')) {
      const payment = this.payments.get(path.match(/\/(pi_\w+)/)[1]);
      return reply(200, { id: payment.id, latest_charge: { refunded: refunded(payment) === payment.amount, disputed: payment.disputed } });
    }
    const session = this.sessions.get(path.split('/').at(-1));
    return session ? reply(200, this.view(session)) : reply(404, { error: { message: 'no such session' } });
  }

  createSession(form) {
    const expiresAt = Number(form.get('expires_at')) * SECOND;
    if (expiresAt < this.world.now + 30 * MINUTE) {
      return reply(400, { error: { message: 'expires_at is too soon' } });
    }
    const id = `cs_${this.sessions.size + 1}`;
    this.sessions.set(id, {
      id,
      expiresAt,
      complete: false,
      payment: null,
      offered: false,
      amount: Number(form.get('line_items[0][price_data][unit_amount]')),
      currency: form.get('line_items[0][price_data][currency]'),
      metadata: { slant_order: form.get('metadata[slant_order]'), scad_print_origin: form.get('metadata[scad_print_origin]') },
    });
    return reply(200, this.view(this.sessions.get(id)));
  }

  isOpen(session) {
    return !session.complete && this.world.now < session.expiresAt;
  }

  view(session) {
    const open = this.isOpen(session);
    const closed = session.complete ? 'complete' : 'expired';
    return {
      id: session.id,
      status: open ? 'open' : closed,
      url: open ? `https://stripe.example/${session.id}` : null,
      payment_status: session.payment?.settled ? 'paid' : 'unpaid',
      payment_intent: session.payment?.id ?? null,
      amount_total: session.amount,
      currency: session.currency,
      metadata: session.metadata,
    };
  }

  // The buyer submits the checkout page. A delayed payment settles later.
  submit(session, { delayed = false } = {}) {
    session.complete = true;
    session.payment = { id: `pi_${session.id}`, session, amount: session.amount, settled: !delayed, disputed: false, refunds: [] };
    this.payments.set(session.payment.id, session.payment);
    this.emit('checkout.session.completed', session);
  }

  settle(payment) {
    payment.settled = true;
    this.emit('checkout.session.async_payment_succeeded', payment.session);
  }

  refund(id, amount, by) {
    const payment = this.payments.get(id);
    if (!payment?.settled) {
      return reply(400, { error: { message: `no charge to refund for ${id}` } });
    }
    const left = payment.amount - refunded(payment);
    if (left === 0) {
      this.world.saw('refund of a refunded payment');
      return reply(400, { error: { code: 'charge_already_refunded', message: 'already refunded' } });
    }
    if (payment.disputed) {
      this.world.saw('refund of a disputed payment');
      return reply(400, { error: { code: 'charge_disputed', message: 'the charge is disputed' } });
    }
    payment.refunds.push({ amount: amount || left, by });
    this.world.log(`Stripe refunded ${id}`);
    if (by === 'app') {
      this.world.onRefund(payment);
    }
    return reply(200, { id: `re_${id}`, status: 'succeeded' });
  }

  emit(type, session) {
    const id = `evt_${this.events.length + 1}`;
    this.events.push({
      id,
      body: JSON.stringify({ id, type, data: { object: this.view(session) } }),
      payment: session.payment.id,
      at: this.world.now,
      next: this.world.now,
      tries: 0,
      done: false,
    });
  }

  // Schedules the delivery after one that failed, if Stripe still tries.
  retry(event) {
    const wait = RETRY_WAITS[event.tries++] ?? LAST_WAIT;
    event.next = this.world.now + wait;
    if (event.next - event.at > RETRY_WINDOW) {
      event.next = Infinity;
    }
  }
}

class FakeSlant {
  constructor(world) {
    this.world = world;
    this.orders = new Map();
    this.files = new Map();
    this.uploads = 0;
    this.down = false;
    // What processing a draft does: null charges the account, and a number
    // is the HTTP status it's refused with.
    this.refusal = null;
    // Whether replies about a placed order leave out its costs, and whether
    // the next reply leaves out the status.
    this.confused = false;
    this.mumbles = false;
    // Until when it answers 404 for orders it has.
    this.hiddenUntil = 0;
  }

  handle(method, path, { body }) {
    const [, kind, id, action] = path.split('/');
    const json = body ? JSON.parse(body) : {};
    if (kind === 'platforms') {
      return this.ok([{ id: 'plat-1', enabled: true }]);
    }
    if (kind === 'files') {
      return this.file(method, id, action, json);
    }
    if (method === 'POST' && !id) {
      return this.draft(json);
    }
    const order = this.orders.get(id);
    if (!order || this.world.now < this.hiddenUntil) {
      return reply(404, { success: false, message: 'no such order' });
    }
    if (method === 'DELETE') {
      return this.cancel(order);
    }
    return method === 'GET' ? this.ok({ order: this.view(order) }) : this.process(order);
  }

  // Cancelling refunds Slant 3D's charge. A shipped order is only refunded.
  cancel(order) {
    if (order.status !== 'SHIPPED') {
      order.status = 'CANCELLED';
    }
    this.world.log(`Slant 3D canceled ${order.id}`);
    return this.ok(this.view(order));
  }

  ok(data) {
    return reply(200, { success: true, data });
  }

  view(order) {
    const costs = order.status === 'DRAFT' || !this.confused;
    const status = this.mumbles ? undefined : order.status;
    this.mumbles = false;
    return {
      publicId: order.id,
      status,
      printingCost: costs ? (order.cents / 100).toFixed(2) : null,
      deliveryCost: costs ? '5.25' : null,
    };
  }

  draft(json) {
    if (json.items.some((item) => !this.files.has(item.publicFileServiceId))) {
      return reply(404, { success: false, message: 'no such file' });
    }
    const id = `SLANT_${this.orders.size + 1}`;
    this.orders.set(id, { id, status: 'DRAFT', cents: 450, charges: 0 });
    this.world.onDraft(json.items);
    return this.ok({ order: this.view(this.orders.get(id)) });
  }

  process(order) {
    if (order.status !== 'DRAFT' && !(this.world.lax && order.status === 'SUBMITTED')) {
      this.world.saw('Slant 3D refused to process a placed order');
      return reply(409, { success: false, message: `order is ${order.status}` });
    }
    if (this.refusal) {
      return reply(this.refusal, { success: false, message: 'refused' });
    }
    order.charges++;
    order.status = 'SUBMITTED';
    this.world.log(`Slant 3D processed ${order.id}`);
    this.world.onProcess(order);
    // Unlike the other replies, this one has the order itself.
    return this.ok(this.view(order));
  }

  file(method, id, action, json) {
    if (id === 'direct-upload') {
      const fileId = `file-${++this.uploads}`;
      this.files.set(fileId, { name: json.name, content: null, polls: 0 });
      return this.ok({ presignedUrl: `https://s3.example/${fileId}?X-Amz-SignedHeaders=host`, filePlaceholder: { publicFileServiceId: fileId } });
    }
    const fileId = id === 'confirm-upload' ? json.filePlaceholder.publicFileServiceId : id;
    const file = this.files.get(fileId);
    if (!file) {
      return reply(404, { success: false, message: 'no such file' });
    }
    if (method === 'POST') {
      return this.ok(action ? { total: 4.5 } : { publicFileServiceId: fileId });
    }
    return this.ok({ publicFileServiceId: fileId, metrics: ++file.polls > 1 ? { weight: 1 } : {} });
  }

  upload(fileId, content) {
    const file = this.files.get(fileId);
    if (file) {
      file.content = content;
    }
    return reply(file ? 200 : 404, null);
  }
}

export class World {
  // `hooks` has onPut, onDraft, onProcess, onRefund, and saw.
  constructor(ent, hooks) {
    this.ent = ent;
    this.now = Date.parse('2026-01-01T00:00:00Z');
    this.trace = [];
    this.tasks = [];
    this.calls = [];
    this.late = [];
    // One in this many calls goes wrong, or none if it's 0.
    this.faults = 0;
    // Whether Slant 3D would charge again for an order it already charged.
    this.lax = false;
    // What goes wrong with the next calls about an order to Slant 3D.
    this.plan = [];
    // Whether a call to place an order took effect after its error.
    this.lateProcess = false;
    this.started = 0;
    Object.assign(this, hooks);
    this.stls = new Bucket(this);
    this.records = new Bucket(this);
    this.stripe = new FakeStripe(this);
    this.slant = new FakeSlant(this);
  }

  log(line) {
    this.trace.push(line);
  }

  // About how much fuel the run has used since it began, in millions.
  get work() {
    return this.started + this.trace.length / 3;
  }

  // Starts a request, up to its first external call. `run(task)` handles it.
  async start(name, run, { timeout = 2 * MINUTE, onEnd = () => {} } = {}) {
    const task = { name: `${name}#${++this.started}`, waiting: 0, ended: false, due: this.now + timeout, onEnd, onPause: () => {} };
    this.tasks.push(task);
    run(task).then((result) => this.end(task, result), (err) => this.end(task, { status: 0, err }));
    await this.settle(task);
  }

  end(task, result) {
    if (!task.ended) {
      task.ended = true;
      this.tasks = this.tasks.filter((t) => t !== task);
      this.log(`${task.name} answered ${result ? result.status : 'nothing: it crashed'}${result?.err ? ` ${result.err}` : ''}`);
      task.onEnd(result);
      task.onPause();
    }
  }

  // Lets a request run until it waits for a call or ends.
  async settle(task) {
    if (!task.ended && task.waiting === 0) {
      await new Promise((resolve) => { task.onPause = resolve; });
    }
  }

  // Queues an external call of `task`. `run` takes effect when the scheduler
  // gets to it.
  call(task, name, changes, run) {
    return new Promise((resolve, reject) => {
      task.waiting++;
      this.calls.push({ task, name, changes, run, resolve, reject, due: run.service ? this.now + CALL_TIMEOUT : Infinity });
      task.onPause();
    });
  }

  sleep(ms, wake) {
    // Only the polling in waitForAnalysis sleeps, and nothing depends on how
    // long.
    this.now += ms;
    queueMicrotask(wake);
  }

  // The fetch function that one request sees.
  fetchFor(task) {
    return async (url, init) => {
      const { method } = init;
      const [service, base] = SERVICES.find(([, prefix]) => url.startsWith(prefix));
      const path = url.slice(base.length);
      const handle = {
        stripe: () => this.stripe.handle(method, path, init),
        slant: () => this.slant.handle(method, path, init),
        s3: () => this.slant.upload(url.match(/file-\d+/)[0], init.body),
      }[service];
      const { status, data } = await this.call(task, `${service} ${method} ${path}`, method !== 'GET', Object.assign(handle, { service, init }));
      return {
        ok: status < 300,
        status,
        text: async () => JSON.stringify(data),
        json: async () => data,
      };
    };
  }

  // How a call goes wrong, or null when it doesn't.
  drawFault(call) {
    if (this.plan.length && /^slant \w+ \/orders\//.test(call.name)) {
      return this.plan.shift();
    }
    const { service } = call.run;
    if (service === 'slant' && this.slant.down) {
      return 'refused';
    }
    if (!this.faults || !this.ent.chance(1, this.faults)) {
      return null;
    }
    return call.changes ? this.ent.pick(OUTCOMES) : 'refused';
  }

  // Runs a queued call and lets its request go on.
  async run(call) {
    this.calls.splice(this.calls.indexOf(call), 1);
    const { task, run } = call;
    this.now += CALL_MS;
    const fault = this.drawFault(call);
    this.log(`${task.name} ${call.name}${fault ? ` [${fault}]` : ''}`);
    let answer = null;
    if (fault === 'late') {
      this.late.push({ call, due: this.now + LATE_MS });
    } else if (fault !== 'refused') {
      answer = run();
    }
    task.waiting--;
    if (fault === null) {
      call.resolve(answer);
    } else if (!run.service || this.ent.chance(1, 4)) {
      call.reject(new TypeError('network connection lost'));
    } else if (run.service === 'stripe' && fault === 'refused' && this.ent.chance(1, 2)) {
      call.resolve(this.stripe.failAndSave(run.init));
    } else {
      call.resolve(reply(504, null));
    }
    await this.settle(task);
  }

  // A call whose caller has already heard that it failed takes effect.
  finishLate(entry) {
    this.late.splice(this.late.indexOf(entry), 1);
    this.log(`late: ${entry.call.task.name} ${entry.call.name}`);
    this.saw('call took effect after its error');
    this.lateProcess ||= entry.call.name.startsWith('slant POST /orders/');
    entry.call.run();
  }

  // Ends a request where it is. The call it was waiting for may still have
  // gone through.
  crash(task, applied) {
    for (const call of this.calls.filter((c) => c.task === task)) {
      this.calls.splice(this.calls.indexOf(call), 1);
      const { service } = call.run;
      if (applied && call.changes && !(service === 'slant' && this.slant.down)) {
        this.log(`${task.name} ${call.name} [then crashed]`);
        call.run();
      }
    }
    this.end(task, null);
  }

  // Moves the clock, and lets what time brings happen on the way: late calls
  // take effect, calls time out, and requests that run too long are cut off.
  async advance(ms) {
    const until = this.now + ms;
    this.log(`+${ms / SECOND}s`);
    for (;;) {
      const next = Math.min(until + 1, ...[...this.late, ...this.calls, ...this.tasks].map((x) => x.due));
      if (next > until) {
        break;
      }
      this.now = Math.max(this.now, next);
      const isDue = (x) => x.due === next;
      const [late, call] = [this.late.find(isDue), this.calls.find(isDue)];
      if (late) {
        this.finishLate(late);
      } else if (call) {
        await this.timeOut(call);
      } else {
        this.crash(this.tasks.find(isDue), this.ent.chance(1, 2));
      }
    }
    this.now = Math.max(this.now, until);
  }

  // The app gives up on a call, which may have gone through or still may.
  async timeOut(call) {
    this.calls.splice(this.calls.indexOf(call), 1);
    const down = call.run.service === 'slant' && this.slant.down;
    const effect = call.changes && !down ? this.ent.pick(OUTCOMES) : 'refused';
    this.log(`${call.task.name} ${call.name} [timed out, ${effect}]`);
    if (effect === 'lost') {
      call.run();
    } else if (effect === 'late') {
      this.late.push({ call, due: this.now + LATE_MS });
    }
    call.task.waiting--;
    call.reject(new TypeError('the call timed out'));
    await this.settle(call.task);
  }

  // Delivers a webhook, signed as Stripe signs each attempt.
  async deliver(event, app) {
    event.next = Infinity;
    const signature = await signWebhook(event.body, WEBHOOK_SECRET);
    await this.start(`webhook ${event.id}`, (task) => app(task, event.body, signature), {
      timeout: WEBHOOK_TIMEOUT,
      onEnd: (result) => {
        if (result?.status >= 200 && result.status < 300) {
          event.done = true;
        } else if (!event.done) {
          this.stripe.retry(event);
        }
      },
    });
  }

  envFor(task) {
    return {
      STL: this.stls.bindingFor(task),
      ORDERS: this.records.bindingFor(task),
      SLANT_API_KEY: 'sl-uatu',
      SLANT_PLATFORM_ID: 'plat-1',
      STRIPE_SECRET_KEY: 'sk_uatu',
      STRIPE_WEBHOOK_SECRET: WEBHOOK_SECRET,
    };
  }
}
