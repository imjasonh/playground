//! Generic, target-agnostic wire ABI between `omniscience`'s Wasm host VM
//! and any `wasm32-unknown-unknown` guest.
//!
//! The host VM treats operation payloads, hostcall requests, hostcall
//! responses, and operation results as opaque byte buffers (`Vec<u8>`). Each
//! [`crate::target::Target`] defines its own serialization format on top of
//! these primitives.

use serde::{Deserialize, Serialize};

/// Result of one `guest_poll()` invocation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum RawPollOutcome {
    /// Guest suspended waiting on one or more concurrent hostcalls. Each entry
    /// is `(req_id, opaque_request_bytes)`.
    Pending(Vec<(u64, Vec<u8>)>),
    /// Guest finished executing the operation and returned opaque result bytes.
    Ready(Vec<u8>),
}

/// Response delivered back to a suspended guest for a specific `req_id`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RawDelivery {
    pub req_id: u64,
    pub resp: Vec<u8>,
}
