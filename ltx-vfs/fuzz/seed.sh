#!/usr/bin/env bash
# Writes the seed inputs in seeds/: LTX segments that wrap the pages of small
# SQLite databases, the index tails a cold reader fetches from them, and
# metadata envelopes for each document type. Each file starts with the mode
# byte that its fuzz target reads first.

set -euo pipefail

fuzz="$(cd "$(dirname "$0")" && pwd)"
rm -rf "${fuzz}/seeds"
mkdir -p "${fuzz}"/seeds/{ltx_segment,metadata}

python3 - "${fuzz}/seeds" <<'PY'
import json
import os
import sqlite3
import struct
import sys
import tempfile

out = sys.argv[1]

POLY = 0xC96C5795D7870F42
TABLE = []
for i in range(256):
    crc = i
    for _ in range(8):
        crc = (crc >> 1) ^ POLY if crc & 1 else crc >> 1
    TABLE.append(crc)


def crc64(data):
    crc = 0xFFFFFFFFFFFFFFFF
    for b in data:
        crc = (crc >> 8) ^ TABLE[(crc ^ b) & 0xFF]
    return crc ^ 0xFFFFFFFFFFFFFFFF


def page_kind(pgno, page):
    if pgno == 1:
        return 1
    return 2 if page[0] in (0x02, 0x05) else 3


def encode(page_size, min_txid, max_txid, epoch, db_size, pages):
    index_offset = 64 + len(pages) * page_size
    head = b"LTX2\0\0\0\0" + struct.pack(
        "<HHIQQQIIQ", 2, 0, page_size, min_txid, max_txid, epoch, db_size,
        len(pages), index_offset)
    out = bytearray(head + struct.pack("<Q", crc64(head)))
    entries = []
    for pgno in sorted(pages):
        entries.append((pgno, page_kind(pgno, pages[pgno]), len(out),
                        crc64(pages[pgno])))
        out += pages[pgno]
    index = bytearray(struct.pack("<II", len(pages), 0))
    for pgno, kind, offset, crc in entries:
        index += struct.pack("<IB3xQI4xQ", pgno, kind, offset, page_size, crc)
    out += index + struct.pack("<Q", crc64(index)) + b"LTX2END\0"
    out += struct.pack("<Q", crc64(out))
    return bytes(out), index_offset


def database_pages(page_size, rows):
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "seed.db")
        db = sqlite3.connect(path)
        db.execute(f"PRAGMA page_size = {page_size}")
        db.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, v TEXT, n INTEGER)")
        db.execute("CREATE INDEX t_n ON t (n)")
        db.executemany("INSERT INTO t VALUES (?, ?, ?)",
                       [(i, "v" * (i % 40), i * 7) for i in range(rows)])
        db.commit()
        db.close()
        data = open(path, "rb").read()
    return {i // page_size + 1: data[i:i + page_size]
            for i in range(0, len(data), page_size)}


def write(target, name, data):
    with open(os.path.join(out, target, name), "wb") as f:
        f.write(data)


for name, page_size, rows, keep in [
    ("empty-db", 512, 0, None),
    ("small-db", 512, 40, None),
    ("interior-pages", 512, 400, None),
    ("sparse-pages", 1024, 300, {1, 3, 7}),
]:
    pages = database_pages(page_size, rows)
    db_size = max(pages)
    if keep is not None:
        pages = {p: pages[p] for p in keep if p in pages}
    seg, index_offset = encode(page_size, 3, 9, 2, db_size, pages)
    write("ltx_segment", name, b"\x00" + seg)
    write("ltx_segment", name + "-resealed", b"\x01" + seg)
    tail = struct.pack("<QI", index_offset, page_size) + seg[index_offset:]
    write("ltx_segment", name + "-tail", b"\x02" + tail)
seg, index_offset = encode(4096, 1, 1, 0, 0, {})
write("ltx_segment", "no-pages", b"\x00" + seg)


def envelope(doc):
    body = json.dumps(doc, separators=(",", ":")).encode()
    return b'{"crc64":"%016x","doc":%s}' % (crc64(body), body)


segment = {"level": 0, "min_txid": 1, "max_txid": 4,
           "key": "main/l0/000000001-000000004-e1-a1b2.ltx", "bytes": 4400,
           "index_offset": 4160}
docs = [
    ("manifest", 0, {"branch": "main", "epoch": 1, "tip_txid": 4,
                     "base_txid": 0, "page_size": 4096, "db_size_pages": 3,
                     "pre_deploy_manifest": None, "segments": [segment]}),
    ("ref", 1, {"branch": "feature", "parent_branch": "main", "fork_txid": 4,
                "fork_manifest": "manifests/000000004-e1-main.json",
                "head_manifest": "manifests/000000006-e1-feature.json",
                "lease_key": "leases/feature.json", "protected": False,
                "created_at_ms": 1000, "expires_at_ms": 90000,
                "state": {"forking": {"until_ms": 5000}}}),
    ("ref-without-state", 1, {"branch": "main", "parent_branch": None,
                              "fork_txid": 0, "fork_manifest": None,
                              "head_manifest": "manifests/000000001-e1-main.json",
                              "lease_key": "leases/main.json",
                              "protected": True, "created_at_ms": 0,
                              "expires_at_ms": None}),
    ("lease", 2, {"leader_id": "node-a", "epoch": 3,
                  "expires_at_ms": 4000,
                  "leader_url": "https://node-a.example/q"}),
    ("gc-lock", 3, {"holder_id": "gc-1", "expires_at_ms": 9000,
                    "deleting_segments": ["main/l0/000000001-000000004-e1-a1b2.ltx"]}),
]
for name, mode, doc in docs:
    write("metadata", name, bytes([mode]) + envelope(doc))
    body = json.dumps(doc, separators=(",", ":")).encode()
    write("metadata", name + "-body", bytes([mode | 0x80]) + body)
PY
echo "seeds written to ${fuzz}/seeds"
