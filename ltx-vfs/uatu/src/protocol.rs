//! Wire protocol shared between `ltx-vfs`'s `uatu` harness and its
//! `wasm32-unknown-unknown` guest (`sqlite3.c` + `ltx-vfs`).

use ltx_vfs::engine::SessionState;
use serde::Deserialize;
use serde::Serialize;

/// One row mutation inside a group-committed OLTP batch.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum RowOp {
    Upsert { id: i64, amount: i64, note: String },
    Delete { id: i64 },
}

/// Operation dispatched to a simulated `ltx-vfs` Wasm guest isolate.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum GuestOp {
    /// Ensure base `orders` schema exists and execute a group-committed OLTP batch.
    GroupWrite { branch: String, ops: Vec<RowOp> },
    /// Optionally cycle `PRAGMA ltx_branch` across branches, optionally corrupt a Tier 2
    /// slab frame, and read + integrity-check `branch`.
    ReadVerify {
        branch: String,
        min_txid: Option<u64>,
        switch_branches: Vec<String>,
        corrupt_tier2: bool,
    },
    /// Fork a CoW or `schema_only` branch from `parent`.
    CreateBranch {
        name: String,
        parent: String,
        schema_only: bool,
        ttl_ms: Option<i64>,
    },
    /// Apply a Category A (`ADD COLUMN`) or Category B (`DROP COLUMN` + `CHECK`) DDL
    /// migration on a feature branch in preparation for an online Deploy Request.
    PrepareBranchDdl {
        branch: String,
        category_b_shadow: bool,
        /// Rebuild `orders` with a `UNIQUE` column that a deploy's shadow copy fills with its
        /// default, so the copy breaks the constraint on any `main` with two rows.
        #[serde(default)]
        unique: bool,
    },
    /// Execute a 4-phase online Deploy Request from `source` onto `target`,
    /// copying shadow tables `chunk_rows` rows at a time.
    DeployBranch {
        source: String,
        target: String,
        chunk_rows: usize,
    },
    /// Atomically revert `target` back to its `pre_deploy_manifest`.
    RevertDeploy { target: String },
    /// Run non-destructive leveled compaction on `branch` and optional mark-and-sweep GC.
    CompactAndGc { branch: String, run_gc: bool },
    /// Run `sql` as one client request, the way the HTTP server and the Worker do: against
    /// `branch`, with `execute_standalone_async`, so that no state is meant to survive it.
    Request { branch: String, sql: String },
    /// Upsert `orders` row `id` on `main` as one client request with idempotency key `key`:
    /// the first application inserts the row with amount 0, and each later one adds 1.
    KeyedRequest { key: String, id: i64 },
}

/// Result returned by a completed [`GuestOp`].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum GuestResult {
    WriteCommitted {
        branch: String,
        tip_txid: u64,
        coalesced_pages: u64,
        fenced_demotions: u64,
        active_borrows: usize,
    },
    ReadSnapshot {
        branch: String,
        tip_txid: u64,
        rows: Vec<(i64, i64)>,
        has_note_col: bool,
        has_tag_col: bool,
        integrity_ok: bool,
        fk_ok: bool,
        xfetch_hits: u64,
        active_borrows: usize,
    },
    BranchCreated {
        name: String,
        fork_txid: u64,
        schema_only: bool,
    },
    BranchDdlPrepared {
        branch: String,
        category_b_shadow: bool,
        tip_txid: u64,
    },
    Deployed {
        source: String,
        target: String,
        shadow_tables_copied: usize,
        backfill_batches: usize,
        tip_txid: u64,
    },
    Reverted {
        target: String,
        tip_txid: u64,
    },
    MaintenanceDone {
        compacted: bool,
        expired_branches: Vec<String>,
        deleted_segments: usize,
    },
    /// A [`GuestOp::Request`] ran. `error` is the engine error's text when it failed.
    /// `before` was read just ahead of the request and `session` straight after it, with
    /// nothing else run on the connection in between. `rows` and `tip_txid` come from a
    /// read of `orders` that followed.
    RequestDone {
        branch: String,
        error: Option<String>,
        changes: u64,
        before: SessionState,
        session: SessionState,
        tip_txid: u64,
        rows: Option<Vec<(i64, i64)>>,
        active_borrows: usize,
    },
    /// A [`GuestOp::KeyedRequest`] ran. `txid` is the transaction ID that it returned.
    KeyedRequestDone {
        key: String,
        txid: Option<u64>,
        error: Option<String>,
        active_borrows: usize,
    },
    Rejected {
        reason: String,
        fenced: bool,
        checksum_failures: u64,
        active_borrows: usize,
        /// Deploy objects that the caller removed after a failed deploy.
        #[serde(default)]
        leftovers_removed: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PutCondWire {
    Unconditional,
    IfNoneMatchStar,
    IfMatch(String),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObjMetaWire {
    pub key: String,
    pub etag: String,
    pub size: u64,
    pub last_modified_ms: i64,
}

/// The identity and cache sizes that the host gives a new guest isolate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IsolateConfig {
    pub id: u64,
    /// The writer identity in branch leases. Isolates that share one act
    /// as connections of one leader node.
    pub node_id: String,
    pub tier1_frames: usize,
    pub tier2_bytes: usize,
    pub prefetch_max_bytes: u32,
    pub lease_ttl_ms: i64,
    /// How many times the guest sends a request again after a storage
    /// error, as an R2 client with retries would. The guest retries reads,
    /// unconditional writes, and segment writes, whose keys are new.
    pub retries: u32,
    /// The largest body one read returns, or 0 for no limit. The guest
    /// splits a larger read into ranges, because uatu delivers each
    /// response with a fixed fuel budget that a body of a few hundred
    /// kilobytes exhausts. Only immutable objects (segments) grow that big,
    /// so the ranges of one read see one version of the object.
    pub max_read_bytes: u64,
}

/// Host call suspended across the Wasm guest boundary.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum HostReq {
    RegisterIsolate,
    R2GetWithMeta {
        key: String,
    },
    R2GetRange {
        key: String,
        offset: u64,
        len: u64,
    },
    R2Head {
        key: String,
    },
    R2PutConditional {
        key: String,
        #[serde(with = "b64::bytes")]
        data: Vec<u8>,
        condition: PutCondWire,
        now_ms: i64,
    },
    R2Delete {
        key: String,
    },
    R2ListPrefix {
        prefix: String,
    },
}

/// Response delivered back to a suspended Wasm guest.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum HostResp {
    Isolate(IsolateConfig),
    ObjOpt(#[serde(with = "b64::obj_opt")] Option<(Vec<u8>, ObjMetaWire)>),
    BytesOpt(#[serde(with = "b64::bytes_opt")] Option<Vec<u8>>),
    MetaOpt(Option<ObjMetaWire>),
    CasCommitted(ObjMetaWire),
    CasConflict(Option<String>),
    List(Vec<ObjMetaWire>),
    OkUnit,
    StorageErr(String),
}

/// Base64 for object bodies, which JSON would otherwise carry as arrays of
/// numbers about three times as long. uatu delivers each response with a
/// fixed fuel budget, so the shorter text lets the guest decode bigger
/// bodies.
mod b64 {
    use serde::de::Error;
    use serde::Deserialize;
    use serde::Deserializer;
    use serde::Serialize;
    use serde::Serializer;

    const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

    fn encode(bytes: &[u8]) -> String {
        let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
        for chunk in bytes.chunks(3) {
            let b = [
                chunk[0],
                chunk.get(1).copied().unwrap_or(0),
                chunk.get(2).copied().unwrap_or(0),
            ];
            let n = u32::from(b[0]) << 16 | u32::from(b[1]) << 8 | u32::from(b[2]);
            for i in 0..4 {
                if i <= chunk.len() {
                    out.push(char::from(ALPHABET[(n >> (18 - 6 * i)) as usize & 63]));
                } else {
                    out.push('=');
                }
            }
        }
        out
    }

    fn decode(text: &str) -> Result<Vec<u8>, String> {
        let text = text.trim_end_matches('=').as_bytes();
        let mut out = Vec::with_capacity(text.len() * 3 / 4);
        let mut acc = 0u32;
        let mut bits = 0;
        for &c in text {
            let v = match c {
                b'A'..=b'Z' => c - b'A',
                b'a'..=b'z' => c - b'a' + 26,
                b'0'..=b'9' => c - b'0' + 52,
                b'+' => 62,
                b'/' => 63,
                _ => return Err(format!("invalid base64 byte {c:#04x}")),
            };
            acc = acc << 6 | u32::from(v);
            bits += 6;
            if bits >= 8 {
                bits -= 8;
                out.push((acc >> bits) as u8);
                acc &= (1 << bits) - 1;
            }
        }
        Ok(out)
    }

    struct Ref<'a>(&'a [u8]);

    impl Serialize for Ref<'_> {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
            s.serialize_str(&encode(self.0))
        }
    }

    struct Buf(Vec<u8>);

    impl<'de> Deserialize<'de> for Buf {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            let text = String::deserialize(d)?;
            decode(&text).map(Buf).map_err(D::Error::custom)
        }
    }

    pub mod bytes {
        use super::Buf;
        use super::Ref;
        use serde::Deserialize;
        use serde::Deserializer;
        use serde::Serialize;
        use serde::Serializer;

        pub fn serialize<S: Serializer>(v: &[u8], s: S) -> Result<S::Ok, S::Error> {
            Ref(v).serialize(s)
        }

        pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<u8>, D::Error> {
            Ok(Buf::deserialize(d)?.0)
        }
    }

    pub mod bytes_opt {
        use super::Buf;
        use super::Ref;
        use serde::Deserialize;
        use serde::Deserializer;
        use serde::Serialize;
        use serde::Serializer;

        pub fn serialize<S: Serializer>(v: &Option<Vec<u8>>, s: S) -> Result<S::Ok, S::Error> {
            v.as_deref().map(Ref).serialize(s)
        }

        pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Option<Vec<u8>>, D::Error> {
            Ok(Option::<Buf>::deserialize(d)?.map(|b| b.0))
        }
    }

    pub mod obj_opt {
        use super::super::ObjMetaWire;
        use super::Buf;
        use super::Ref;
        use serde::Deserialize;
        use serde::Deserializer;
        use serde::Serialize;
        use serde::Serializer;

        type Obj = Option<(Vec<u8>, ObjMetaWire)>;

        pub fn serialize<S: Serializer>(v: &Obj, s: S) -> Result<S::Ok, S::Error> {
            v.as_ref().map(|(b, m)| (Ref(b), m)).serialize(s)
        }

        pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Obj, D::Error> {
            Ok(Option::<(Buf, ObjMetaWire)>::deserialize(d)?.map(|(b, m)| (b.0, m)))
        }
    }

    #[cfg(test)]
    mod tests {
        use super::decode;
        use super::encode;

        #[test]
        fn round_trips_every_length() {
            let data: Vec<u8> = (0..=255u8).cycle().take(1_000).collect();
            for len in 0..data.len() {
                let text = encode(&data[..len]);
                assert_eq!(text.len(), len.div_ceil(3) * 4);
                assert_eq!(decode(&text).unwrap(), &data[..len]);
            }
            assert_eq!(encode(b"foobar"), "Zm9vYmFy");
            assert_eq!(encode(b"fo"), "Zm8=");
            assert!(decode("Zm9v!").is_err());
        }
    }
}
