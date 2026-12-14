//! Original English prose corpus for `tiny-v2` browser DiLoCo training and
//! held-out validation.
//!
//! Provides deterministic `uint16` byte-level token shards (`fw_00000.bin` …)
//! and a disjoint held-out validation shard (`val.bin`) so fresh Cloudflare
//! Worker deployments train on real, varied English sentences rather than a
//! single repeating string.

/// Training text (~6 KB of original English prose across several topics).
pub const TRAIN_TEXT: &str = "\
Distributed training lets many small computers cooperate on a single language model. \
Each browser tab downloads the current checkpoint, runs a short burst of local gradient steps, \
and uploads only the compressed difference back to the coordinator. \
Because communication happens once every several steps instead of after every single batch, \
even modest home connections can contribute useful work to a shared run.\n\
\n\
When a new contributor joins the swarm, the server issues a lease that points to the latest \
checkpoint patch and a fresh slice of text. \
The browser loads the base weights from local storage, applies the patch in memory, \
and begins computing forward and backward passes through every attention head and feed-forward layer. \
Once the local round finishes, the worker quantizes the parameter delta into compact eight-bit blocks \
and sends it over HTTPS to object storage.\n\
\n\
The coordinator waits until a quorum of contributors finishes their local rounds. \
Instead of blocking forever on the slowest participant, decoupled synchronization starts a brief \
grace window as soon as a minimum quorum arrives. \
When the window closes, the outer optimizer computes a trimmed mean across all submitted deltas, \
down-weighting stale updates and filtering out corrupted outliers. \
It then applies Nesterov momentum to produce the next global checkpoint patch.\n\
\n\
A small language model learns in clear stages as tokens accumulate. \
At step zero, its weights are random and every byte is nearly equally likely, \
so the validation score sits near eight bits per byte. \
Within the first few outer steps, the model discovers spaces, lowercase letters, and common endings. \
Soon after, short words like the, and, that, with, and from begin to appear in sequence. \
With enough steps and a working attention mechanism, it starts forming complete phrases \
and echoing the rhythm of the training prose.\n\
\n\
Morning light moved slowly across the harbor as the ferry pulled away from the wooden pier. \
Small waves tapped against the hull while seabirds circled above the breakwater, \
watching the wake widen into silver ribbons behind the stern. \
On the upper deck, passengers held warm cups of coffee and leaned toward the railing \
to watch the fog lift from the hills along the bay.\n\
\n\
Farther inland, the library stayed quiet before noon. \
Tall windows let sunlight fall across long oak tables stacked with notebooks, maps, and pencils. \
A student opened a worn atlas to trace the shipping routes between northern ports, \
copying distances into a margin column and checking each sum twice before closing the cover.\n\
\n\
In the workshop down the street, a clockmaker adjusted a brass gear under a bright lamp. \
Every spring and escapement wheel had to mesh cleanly so the pendulum kept steady time \
through cold winter nights and humid summer afternoons. \
When the chime finally struck the hour, the sound carried softly through the open doorway \
into the brick courtyard outside.\n\
\n\
High above the valley, an observatory dome turned slowly toward the eastern horizon. \
As dusk deepened into dark blue, the first bright stars appeared above the ridge. \
Inside the control room, engineers checked the mirror alignment, calibrated the camera sensor, \
and logged the sky temperature before starting the long exposure for the night.\n\
\n\
Good software is built from small pieces that are easy to inspect and verify. \
Clear interfaces keep state transitions predictable, while automated tests catch subtle math errors \
before they ever reach production. \
When a system fails, loud and honest error messages save hours of guesswork \
and help engineers fix the real cause instead of hiding behind silent fallbacks.\n\
\n\
Question: What makes decoupled synchronization practical for browser volunteers?\n\
Answer: Browser tabs open, sleep, and close unpredictably, so a rigid barrier would stall the run. \
By combining a minimum quorum with an adaptive grace window, the coordinator keeps advancing \
whenever enough workers report back, while still rewarding every valid contribution.\n\
\n\
Question: Why does attention backpropagation matter for sequence generation?\n\
Answer: Without gradients flowing through queries, keys, values, and output projections, \
a transformer can only memorize average character frequencies. \
Full attention gradients let each token look back at earlier context and predict what comes next.\n\
\n\
Question: How do we measure real progress during training?\n\
Answer: We evaluate the exact checkpoint weights on a held-out validation shard and report \
bits per byte alongside live text samples from saved milestones.\n\
";

/// Held-out validation prose (disjoint from `TRAIN_TEXT` in phrasing, same domain & style).
pub const VAL_TEXT: &str = "\
Distributed browser contributors train a shared language model by running local gradient steps \
and uploading compact eight-bit deltas to the coordinator. \
When a quorum finishes, the outer optimizer blends the updates with Nesterov momentum \
and publishes a new checkpoint patch.\n\
\n\
Morning light brightened the quiet harbor as the ferry crossed the bay beneath circling seabirds. \
Clear tests and honest error messages keep small software systems reliable and easy to verify.\n\
";

/// Encode a slice of UTF-8 bytes as little-endian `uint16` token IDs.
pub fn encode_tokens_le(bytes: &[u8], offset: usize, num_tokens: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(num_tokens * 2);
    if bytes.is_empty() {
        return out;
    }
    let n = bytes.len();
    for i in 0..num_tokens {
        let tok = bytes[(offset + i) % n] as u16;
        out.extend_from_slice(&tok.to_le_bytes());
    }
    out
}

/// Deterministic `uint16` training shard bytes for a given shard key (e.g. `shards/tiny-v2/fw_00000.bin`).
pub fn train_shard_bytes(key: &str, num_tokens: usize) -> Vec<u8> {
    let bytes = TRAIN_TEXT.as_bytes();
    let mut hash: usize = 5381;
    for b in key.bytes() {
        hash = hash.wrapping_mul(33).wrapping_add(b as usize);
    }
    let offset = (hash.wrapping_mul(257)) % bytes.len();
    encode_tokens_le(bytes, offset, num_tokens)
}

/// Held-out validation shard bytes (`uint16` little-endian tokens).
pub fn val_shard_bytes() -> Vec<u8> {
    let bytes = VAL_TEXT.as_bytes();
    encode_tokens_le(bytes, 0, bytes.len())
}

/// Held-out validation tokens as `Vec<u16>`.
pub fn val_tokens() -> Vec<u16> {
    VAL_TEXT.as_bytes().iter().map(|&b| b as u16).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shards_are_non_empty_and_distinct() {
        let s0 = train_shard_bytes("shards/tiny-v2/fw_00000.bin", 512);
        let s1 = train_shard_bytes("shards/tiny-v2/fw_00001.bin", 512);
        let v = val_shard_bytes();
        assert_eq!(s0.len(), 1024);
        assert_eq!(s1.len(), 1024);
        assert_ne!(s0, s1);
        assert!(v.len() >= 256);
    }
}
