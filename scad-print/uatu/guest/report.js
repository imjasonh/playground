// What one run of the guest found. The harness reads it from stdout, one
// tab-separated record a line:
//
//   pass  <property>            held every time this run checked it
//   fail  <property>  <detail>  broke, with the first input that broke it
//   seen  <case>                the run reached an interesting case
//   done                        every check ran
export class Report {
  constructor() {
    this.checks = new Map();
    this.cases = new Set();
  }

  // `detail` is a value to show, or a function that makes one.
  check(property, ok, detail) {
    if (!ok && !this.checks.get(property)) {
      const value = typeof detail === 'function' ? detail() : detail;
      this.checks.set(property, JSON.stringify(value) ?? 'undefined');
    } else if (!this.checks.has(property)) {
      this.checks.set(property, null);
    }
    return ok;
  }

  equal(property, got, want, input) {
    const [g, w] = [JSON.stringify(got), JSON.stringify(want)];
    return this.check(property, g === w, () => ({ input, got, want }));
  }

  saw(name, condition = true) {
    if (condition) {
      this.cases.add(name);
    }
  }

  lines() {
    return [
      ...[...this.checks].map(([property, detail]) => (
        detail === null ? `pass\t${property}` : `fail\t${property}\t${detail}`
      )),
      ...[...this.cases].map((name) => `seen\t${name}`),
      'done',
    ];
  }
}
