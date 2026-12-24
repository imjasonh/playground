// A zip writer for stored entries, with the optional parts that a reader has
// to skip: a prefix, extra fields, and an archive comment.

export function crc32(bytes) {
  let c = 0xffffffff;
  for (const b of bytes) {
    c ^= b;
    for (let k = 0; k < 8; k++) {
      c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    }
  }
  return (c ^ 0xffffffff) >>> 0;
}

// Writes [value, width in bytes] pairs, little-endian.
function record(fields) {
  const out = [];
  for (const [value, width] of fields) {
    for (let i = 0; i < width; i++) {
      out.push((value >>> (8 * i)) & 0xff);
    }
  }
  return out;
}

const NONE = new Uint8Array(0);

// `entries` are { path, data, localExtra?, centralExtra?, comment? }, where
// everything but the path is bytes. With `shareData`, every entry in the
// central directory points at the first entry's header.
export function storedZip(entries, { prefix = NONE, comment = NONE, shareData = false } = {}) {
  const encoder = new TextEncoder();
  const out = [...prefix];
  const central = [];
  for (const entry of entries) {
    const { path, data, localExtra = NONE, centralExtra = NONE } = entry;
    const entryComment = entry.comment ?? NONE;
    const name = encoder.encode(path);
    const offset = shareData ? prefix.length : out.length;
    // Flags, method, time, date, CRC-32, and both sizes: the fields that
    // the two headers share. Flag 11 marks a UTF-8 name.
    const shared = [
      [1 << 11, 2], [0, 2], [0, 2], [0, 2],
      [crc32(data), 4], [data.length, 4], [data.length, 4],
      [name.length, 2],
    ];
    out.push(
      ...record([[0x04034b50, 4], [20, 2], ...shared, [localExtra.length, 2]]),
      ...name, ...localExtra, ...data,
    );
    central.push(
      ...record([
        [0x02014b50, 4], [20, 2], [20, 2], ...shared,
        [centralExtra.length, 2], [entryComment.length, 2],
        [0, 2], [0, 2], [0, 4], [offset, 4],
      ]),
      ...name, ...centralExtra, ...entryComment,
    );
  }
  const start = out.length;
  out.push(
    ...central,
    ...record([
      [0x06054b50, 4], [0, 2], [0, 2], [entries.length, 2],
      [entries.length, 2], [central.length, 4], [start, 4],
      [comment.length, 2],
    ]),
    ...comment,
  );
  return Uint8Array.from(out);
}
