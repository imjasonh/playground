//! Deterministic in-memory TCP and Unix socket router shared across Wasm
//! processes in a [`crate::cluster::Cluster`].
//!
//! Every operation is non-blocking and deterministic (using `BTreeMap`s and
//! monotonic handle allocation), so multi-process runs replay identically from
//! the same seed.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub const ERR_INVAL: i32 = -22;
pub const ERR_BADF: i32 = -9;
pub const ERR_AGAIN: i32 = -11;
pub const ERR_PIPE: i32 = -32;
pub const ERR_ADDRINUSE: i32 = -98;
pub const ERR_CONNRESET: i32 = -104;
pub const ERR_CONNREFUSED: i32 = -111;
pub const ERR_HOSTUNREACH: i32 = -113;

/// Max buffered bytes per connection direction before `write` returns `EAGAIN`.
const MAX_CONN_BUF: usize = 256 * 1024;

#[derive(Debug, Clone)]
struct Listener {
    owner: String,
    addr: String,
    backlog: VecDeque<i32>,
    closed: bool,
}

#[derive(Debug, Clone)]
struct ConnEnd {
    owner: String,
    peer_handle: i32,
    local_addr: String,
    peer_addr: String,
    rx: VecDeque<u8>,
    read_closed: bool,
    write_closed: bool,
    peer_write_closed: bool,
    reset: bool,
}

/// Deterministic virtual TCP/Unix socket switchboard.
#[derive(Debug, Default)]
pub struct VirtualNet {
    next_handle: i32,
    next_ephemeral_port: u16,
    listeners: BTreeMap<i32, Listener>,
    /// Normalized listen address -> listener handle.
    addr_to_listener: BTreeMap<String, i32>,
    conns: BTreeMap<i32, ConnEnd>,
    /// Symmetric set of partitioned process pairs `(min(a,b), max(a,b))`.
    partitions: BTreeSet<(String, String)>,
}

impl VirtualNet {
    pub fn new() -> Self {
        Self {
            next_handle: 1,
            next_ephemeral_port: 32768,
            ..Default::default()
        }
    }

    fn alloc_handle(&mut self) -> i32 {
        let h = self.next_handle;
        self.next_handle += 1;
        h
    }

    fn alloc_ephemeral_addr(&mut self) -> String {
        let p = self.next_ephemeral_port;
        self.next_ephemeral_port = if p == 60999 { 32768 } else { p + 1 };
        format!("127.0.0.1:{p}")
    }

    /// Partitions `a` and `b` so new connects fail with `EHOSTUNREACH` and
    /// existing connections between them are reset.
    pub fn partition(&mut self, a: &str, b: &str) {
        let pair = ordered_pair(a, b);
        self.partitions.insert(pair);
        let to_reset: Vec<i32> = self
            .conns
            .iter()
            .filter_map(|(&h, end)| {
                let peer_owner = self.conns.get(&end.peer_handle).map(|p| p.owner.as_str())?;
                if ordered_pair(&end.owner, peer_owner) == ordered_pair(a, b) {
                    Some(h)
                } else {
                    None
                }
            })
            .collect();
        for h in to_reset {
            if let Some(c) = self.conns.get_mut(&h) {
                c.reset = true;
            }
        }
    }

    /// Heals a partition between `a` and `b`.
    pub fn heal(&mut self, a: &str, b: &str) {
        self.partitions.remove(&ordered_pair(a, b));
    }

    fn is_partitioned(&self, a: &str, b: &str) -> bool {
        a != b && self.partitions.contains(&ordered_pair(a, b))
    }

    /// Drops all listeners and resets all connections owned by `owner`
    /// (simulating an abrupt process crash).
    pub fn drop_owner(&mut self, owner: &str) {
        let lids: Vec<i32> = self
            .listeners
            .iter()
            .filter_map(|(&h, l)| (l.owner == owner).then_some(h))
            .collect();
        for h in lids {
            self.close(owner, h);
        }
        let cids: Vec<i32> = self
            .conns
            .iter()
            .filter_map(|(&h, c)| (c.owner == owner).then_some(h))
            .collect();
        for h in cids {
            if let Some(c) = self.conns.remove(&h) {
                if let Some(peer) = self.conns.get_mut(&c.peer_handle) {
                    peer.reset = true;
                    peer.peer_write_closed = true;
                }
            }
        }
    }

    pub fn listen(&mut self, owner: &str, addr: &str) -> i32 {
        let norm = normalize_listen_addr(addr);
        if norm.is_empty() {
            return ERR_INVAL;
        }
        // Handle ":0" ephemeral port allocation.
        let final_addr = if let Some(host) = norm.strip_suffix(":0") {
            let p = self.next_ephemeral_port;
            self.next_ephemeral_port = if p == 60999 { 32768 } else { p + 1 };
            format!("{host}:{p}")
        } else {
            norm
        };
        if self.addr_to_listener.contains_key(&final_addr) {
            return ERR_ADDRINUSE;
        }
        let h = self.alloc_handle();
        self.addr_to_listener.insert(final_addr.clone(), h);
        self.listeners.insert(
            h,
            Listener {
                owner: owner.to_string(),
                addr: final_addr,
                backlog: VecDeque::new(),
                closed: false,
            },
        );
        h
    }

    pub fn accept(&mut self, owner: &str, lid: i32) -> i32 {
        let Some(l) = self.listeners.get_mut(&lid) else {
            return ERR_BADF;
        };
        if l.owner != owner {
            return ERR_BADF;
        }
        if l.closed {
            return ERR_CONNRESET;
        }
        match l.backlog.pop_front() {
            Some(cid) => cid,
            None => ERR_AGAIN,
        }
    }

    pub fn connect(&mut self, owner: &str, addr: &str) -> i32 {
        let lid = match self.find_listener(addr) {
            Some(h) => h,
            None => return ERR_CONNREFUSED,
        };
        let (server_owner, server_addr) = {
            let l = &self.listeners[&lid];
            if l.closed {
                return ERR_CONNREFUSED;
            }
            (l.owner.clone(), l.addr.clone())
        };
        if self.is_partitioned(owner, &server_owner) {
            return ERR_HOSTUNREACH;
        }
        let client_addr = self.alloc_ephemeral_addr();
        let client_h = self.alloc_handle();
        let server_h = self.alloc_handle();
        self.conns.insert(
            client_h,
            ConnEnd {
                owner: owner.to_string(),
                peer_handle: server_h,
                local_addr: client_addr.clone(),
                peer_addr: server_addr.clone(),
                rx: VecDeque::new(),
                read_closed: false,
                write_closed: false,
                peer_write_closed: false,
                reset: false,
            },
        );
        self.conns.insert(
            server_h,
            ConnEnd {
                owner: server_owner,
                peer_handle: client_h,
                local_addr: server_addr,
                peer_addr: client_addr,
                rx: VecDeque::new(),
                read_closed: false,
                write_closed: false,
                peer_write_closed: false,
                reset: false,
            },
        );
        if let Some(l) = self.listeners.get_mut(&lid) {
            l.backlog.push_back(server_h);
        }
        client_h
    }

    fn find_listener(&self, addr: &str) -> Option<i32> {
        let norm = normalize_listen_addr(addr);
        if let Some(&h) = self.addr_to_listener.get(&norm) {
            return Some(h);
        }
        // Fall back to wildcard port match (e.g. "0.0.0.0:443" for "10.96.0.1:443").
        if let Some((_, port)) = norm.rsplit_once(':') {
            let wild = format!("0.0.0.0:{port}");
            if let Some(&h) = self.addr_to_listener.get(&wild) {
                return Some(h);
            }
        }
        None
    }

    pub fn read(&mut self, owner: &str, cid: i32, dst: &mut [u8]) -> i32 {
        let Some(c) = self.conns.get_mut(&cid) else {
            return ERR_BADF;
        };
        if c.owner != owner {
            return ERR_BADF;
        }
        if !c.rx.is_empty() {
            let n = dst.len().min(c.rx.len());
            for b in &mut dst[..n] {
                *b = c.rx.pop_front().unwrap();
            }
            return n as i32;
        }
        if c.reset {
            return ERR_CONNRESET;
        }
        if c.read_closed || c.peer_write_closed {
            return 0; // EOF
        }
        ERR_AGAIN
    }

    pub fn write(&mut self, owner: &str, cid: i32, src: &[u8]) -> i32 {
        let (peer_h, write_closed, reset) = match self.conns.get(&cid) {
            Some(c) if c.owner == owner => (c.peer_handle, c.write_closed, c.reset),
            _ => return ERR_BADF,
        };
        if reset {
            return ERR_CONNRESET;
        }
        if write_closed {
            return ERR_PIPE;
        }
        let Some(peer) = self.conns.get_mut(&peer_h) else {
            return ERR_PIPE;
        };
        if peer.reset || peer.read_closed {
            return ERR_PIPE;
        }
        if peer.rx.len() >= MAX_CONN_BUF {
            return ERR_AGAIN;
        }
        let avail = MAX_CONN_BUF - peer.rx.len();
        let n = src.len().min(avail);
        peer.rx.extend(&src[..n]);
        n as i32
    }

    pub fn shutdown(&mut self, owner: &str, cid: i32, how: i32) -> i32 {
        let peer_h = match self.conns.get_mut(&cid) {
            Some(c) if c.owner == owner => {
                if how & 1 != 0 {
                    c.read_closed = true;
                }
                if how & 2 != 0 {
                    c.write_closed = true;
                }
                c.peer_handle
            }
            _ => return ERR_BADF,
        };
        if how & 2 != 0 {
            if let Some(peer) = self.conns.get_mut(&peer_h) {
                peer.peer_write_closed = true;
            }
        }
        0
    }

    pub fn close(&mut self, owner: &str, handle: i32) -> i32 {
        if let Some(l) = self.listeners.get(&handle) {
            if l.owner != owner {
                return ERR_BADF;
            }
            let l = self.listeners.remove(&handle).unwrap();
            self.addr_to_listener.remove(&l.addr);
            for cid in l.backlog {
                if let Some(c) = self.conns.remove(&cid) {
                    if let Some(peer) = self.conns.get_mut(&c.peer_handle) {
                        peer.reset = true;
                        peer.peer_write_closed = true;
                    }
                }
            }
            return 0;
        }
        if let Some(c) = self.conns.get(&handle) {
            if c.owner != owner {
                return ERR_BADF;
            }
            let c = self.conns.remove(&handle).unwrap();
            if let Some(peer) = self.conns.get_mut(&c.peer_handle) {
                peer.peer_write_closed = true;
            }
            return 0;
        }
        ERR_BADF
    }

    pub fn local_addr(&self, owner: &str, handle: i32) -> Option<&str> {
        if let Some(l) = self.listeners.get(&handle) {
            return (l.owner == owner).then_some(l.addr.as_str());
        }
        if let Some(c) = self.conns.get(&handle) {
            return (c.owner == owner).then_some(c.local_addr.as_str());
        }
        None
    }

    pub fn peer_addr(&self, owner: &str, handle: i32) -> Option<&str> {
        self.conns
            .get(&handle)
            .filter(|c| c.owner == owner)
            .map(|c| c.peer_addr.as_str())
    }
}

fn ordered_pair(a: &str, b: &str) -> (String, String) {
    if a <= b {
        (a.to_string(), b.to_string())
    } else {
        (b.to_string(), a.to_string())
    }
}

fn normalize_listen_addr(addr: &str) -> String {
    let trimmed = addr.trim();
    if let Some(port) = trimmed.strip_prefix(':') {
        return format!("0.0.0.0:{port}");
    }
    if let Some(port) = trimmed.strip_prefix("[::]:") {
        return format!("0.0.0.0:{port}");
    }
    if let Some(port) = trimmed.strip_prefix("[::1]:") {
        return format!("127.0.0.1:{port}");
    }
    trimmed.to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn virtual_net_tcp_roundtrip_and_partition() {
        let mut net = VirtualNet::new();
        let lid = net.listen("server", ":443");
        assert!(lid > 0);
        assert_eq!(net.accept("server", lid), ERR_AGAIN);

        let cid = net.connect("client", "10.96.0.1:443");
        assert!(cid > 0);
        let sid = net.accept("server", lid);
        assert!(sid > 0);

        assert_eq!(net.write("client", cid, b"hello"), 5);
        let mut buf = [0u8; 16];
        assert_eq!(net.read("server", sid, &mut buf), 5);
        assert_eq!(&buf[..5], b"hello");

        net.partition("client", "server");
        assert_eq!(net.connect("client", "10.96.0.1:443"), ERR_HOSTUNREACH);
        assert_eq!(net.read("server", sid, &mut buf), ERR_CONNRESET);

        net.heal("client", "server");
        let cid2 = net.connect("client", "10.96.0.1:443");
        assert!(cid2 > 0);
    }
}
