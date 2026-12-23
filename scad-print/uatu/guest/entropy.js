// Turns the bytes that uatu puts on stdin into choices. Reading past the end
// gives zeros, and zero is always the simplest choice, so the shrinker can
// delete and zero bytes and still get a valid, smaller input.
export class Entropy {
  constructor(bytes) {
    this.data = bytes;
    this.pos = 0;
  }

  byte() {
    return this.pos < this.data.length ? this.data[this.pos++] : 0;
  }

  // A whole number in [0, bound).
  int(bound) {
    const wide = bound > 256 ? this.byte() * 256 : 0;
    return (wide + this.byte()) % bound;
  }

  // True about `num` times in `den`.
  chance(num, den) {
    return this.int(den) >= den - num;
  }

  pick(items) {
    return items[this.int(items.length)];
  }

  bytes(length) {
    return Uint8Array.from({ length }, () => this.byte());
  }

  // `min` to `max` values from `make`.
  list(min, max, make) {
    const length = min + this.int(max - min + 1);
    return Array.from({ length }, (_, i) => make(i));
  }
}
