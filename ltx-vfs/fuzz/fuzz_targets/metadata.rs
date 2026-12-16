//! Fuzzes the metadata envelope decoder. The first byte picks the document
//! type, and its top bit picks whether the rest is a whole envelope or a
//! document body that gets wrapped in an envelope with the right checksum, so
//! mutations reach the JSON decoder.
//!
//! A decoded document must survive another encode and decode unchanged. The
//! check is on values, not bytes, because documents written before a field
//! existed omit it and still decode.

#![no_main]

use libfuzzer_sys::fuzz_target;
use ltx_vfs::ltx::crc64;
use ltx_vfs::pagemap::decode_metadata;
use ltx_vfs::pagemap::encode_metadata;
use ltx_vfs::pagemap::BranchRef;
use ltx_vfs::pagemap::GcLockDoc;
use ltx_vfs::pagemap::LeaseDoc;
use ltx_vfs::pagemap::Manifest;
use serde::de::DeserializeOwned;
use serde::Serialize;
use std::fmt::Debug;

fuzz_target!(|data: &[u8]| {
    let Some((&mode, rest)) = data.split_first() else {
        return;
    };
    let wrapped;
    let bytes = if mode & 0x80 != 0 {
        wrapped = wrap(rest);
        &wrapped[..]
    } else {
        rest
    };
    match mode & 0x7f {
        0 => check::<Manifest>(bytes),
        1 => check::<BranchRef>(bytes),
        2 => check::<LeaseDoc>(bytes),
        _ => check::<GcLockDoc>(bytes),
    }
});

fn wrap(body: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(body.len() + 40);
    out.extend_from_slice(b"{\"crc64\":\"");
    out.extend_from_slice(format!("{:016x}", crc64(body)).as_bytes());
    out.extend_from_slice(b"\",\"doc\":");
    out.extend_from_slice(body);
    out.push(b'}');
    out
}

fn check<T: Serialize + DeserializeOwned + PartialEq + Debug>(bytes: &[u8]) {
    let Ok(doc) = decode_metadata::<T>(bytes) else {
        return;
    };
    let encoded = encode_metadata(&doc);
    let again = decode_metadata::<T>(&encoded).expect("a re-encoded document decodes");
    assert_eq!(again, doc);
    assert_eq!(
        encode_metadata(&again),
        encoded,
        "encoding is not a fixed point"
    );
}
