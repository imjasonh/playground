//! Deterministic in-memory simulation of Cloudflare Durable Objects (SQLite KV
//! storage, input gates, hibernatable WebSockets, and fault injection) for
//! `rails-server`.

use crate::protocol::HostReq;
use crate::protocol::HostResp;
use rails_server::room::RoomDoc;
use rails_server::room::WsAttachment;
use rails_server::room::WsId;
use serde::Deserialize;
use serde::Serialize;
use std::collections::BTreeMap;
use uatu::choices::Choices;
use uatu_cf::DoFaultConfig;

/// Durable Object fault configuration for `rails-server`.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct FaultConfig {
    pub durable: DoFaultConfig,
}

impl FaultConfig {
    pub fn none() -> Self {
        Self {
            durable: DoFaultConfig::none(),
        }
    }
}

/// Counters for simulated Durable Object operations and injected faults.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct DoStats {
    pub storage_gets: u64,
    pub storage_puts: u64,
    pub ws_accepted: u64,
    pub ws_closed: u64,
    pub ws_frames_sent: u64,
    pub gate_busy: u64,
    pub errors_injected: u64,
    pub unknown_outcomes_injected: u64,
}

/// One simulated hibernatable WebSocket connection inside a room DO.
#[derive(Debug, Clone)]
pub struct SimSocket {
    pub attachment_json: String,
    pub closing: bool,
    pub closing_worker: Option<u64>,
    pub inbox: Vec<String>,
}

impl SimSocket {
    pub fn attachment(&self) -> WsAttachment {
        serde_json::from_str(&self.attachment_json).unwrap_or_default()
    }
}

/// One room's Durable Object state.
#[derive(Debug, Clone, Default)]
pub struct SimRoom {
    pub doc_json: Option<String>,
    pub sockets: BTreeMap<WsId, SimSocket>,
    pub gate_holder: Option<u64>,
    /// Frames sent by each active worker during its operation, keyed by `worker_id`.
    pub op_frames: BTreeMap<u64, Vec<(WsId, String)>>,
}

impl SimRoom {
    pub fn parsed_doc(&self) -> Option<RoomDoc> {
        self.doc_json
            .as_deref()
            .and_then(|raw| serde_json::from_str(raw).ok())
    }
}

/// Deterministic in-memory Durable Object cluster for `rails-server`.
#[derive(Debug, Clone, Default)]
pub struct SimBackend {
    pub rooms: BTreeMap<String, SimRoom>,
    pub next_ws_id: WsId,
    pub stats: DoStats,
}

impl SimBackend {
    /// Mark a socket as closing (matches Cloudflare Workers Hibernation where
    /// `get_websockets()` still returns the closing socket during
    /// `websocket_close` until the handler completes).
    pub fn mark_ws_closing(&mut self, room: &str, ws_id: WsId) {
        if let Some(r) = self.rooms.get_mut(room) {
            if let Some(s) = r.sockets.get_mut(&ws_id) {
                s.closing = true;
            }
        }
    }

    /// Remove a closed socket after `websocket_close` finishes (or crashes).
    pub fn finalize_ws_close(&mut self, room: &str, ws_id: WsId) {
        if let Some(r) = self.rooms.get_mut(room) {
            if r.sockets.remove(&ws_id).is_some() {
                self.stats.ws_closed += 1;
            }
        }
    }

    /// Bind a closing socket to the Worker VM running its `websocket_close` handler.
    pub fn bind_closing_worker(&mut self, room: &str, ws_id: WsId, worker_id: u64) {
        if let Some(r) = self.rooms.get_mut(room) {
            if let Some(s) = r.sockets.get_mut(&ws_id) {
                s.closing = true;
                s.closing_worker = Some(worker_id);
            }
        }
    }

    /// Remove any closing socket whose `websocket_close` Worker crashed or ran out of fuel,
    /// and drop frame buffers left behind by crashed workers.
    pub fn reap_dead_closing_sockets(&mut self, current_worker_id: u64, active_worker_ids: &[u64]) {
        for r in self.rooms.values_mut() {
            r.op_frames
                .retain(|&wid, _| wid == current_worker_id || active_worker_ids.contains(&wid));
            let dead: Vec<WsId> = r
                .sockets
                .iter()
                .filter_map(|(&id, s)| {
                    s.closing_worker
                        .filter(|&wid| {
                            wid != current_worker_id && !active_worker_ids.contains(&wid)
                        })
                        .map(|_| id)
                })
                .collect();
            for id in dead {
                if r.sockets.remove(&id).is_some() {
                    self.stats.ws_closed += 1;
                }
            }
        }
    }

    /// Take the frames emitted by `worker_id` on `room` when its operation completes.
    pub fn take_op_frames(&mut self, room: &str, worker_id: u64) -> Vec<(WsId, String)> {
        self.rooms
            .get_mut(room)
            .and_then(|r| r.op_frames.remove(&worker_id))
            .unwrap_or_default()
    }

    /// Execute one [`HostReq`] against the simulated Durable Object cluster.
    pub fn execute(
        &mut self,
        worker_id: u64,
        active_worker_ids: &[u64],
        req: &HostReq,
        faults: &FaultConfig,
        choices: &mut Choices,
    ) -> HostResp {
        self.reap_dead_closing_sockets(worker_id, active_worker_ids);
        match req {
            HostReq::BeginGate { room } => {
                let entry = self.rooms.entry(room.clone()).or_default();
                if let Some(holder) = entry.gate_holder {
                    if holder != worker_id && active_worker_ids.contains(&holder) {
                        self.stats.gate_busy += 1;
                        return HostResp::GateBusy;
                    }
                }
                entry.gate_holder = Some(worker_id);
                entry.op_frames.insert(worker_id, Vec::new());
                HostResp::GateAcquired
            }
            HostReq::EndGate { room } => {
                if let Some(entry) = self.rooms.get_mut(room) {
                    if entry.gate_holder == Some(worker_id) {
                        entry.gate_holder = None;
                    }
                }
                HostResp::OkUnit
            }
            HostReq::StorageGet { room } => {
                if let Err(e) = faults.durable.maybe_pre_error(choices) {
                    self.stats.errors_injected += 1;
                    return HostResp::DoErr(e);
                }
                self.stats.storage_gets += 1;
                let json = self.rooms.get(room).and_then(|r| r.doc_json.clone());
                HostResp::JsonOpt(json)
            }
            HostReq::StoragePut { room, json } => {
                if let Err(e) = faults.durable.maybe_pre_error(choices) {
                    self.stats.errors_injected += 1;
                    return HostResp::DoErr(e);
                }
                self.stats.storage_puts += 1;
                let entry = self.rooms.entry(room.clone()).or_default();
                entry.doc_json = Some(json.clone());
                if let Err(e) = faults.durable.maybe_unknown_outcome("storage_put", choices) {
                    self.stats.errors_injected += 1;
                    self.stats.unknown_outcomes_injected += 1;
                    return HostResp::DoErr(e);
                }
                HostResp::OkUnit
            }
            HostReq::AcceptWs {
                room,
                attachment_json,
            } => {
                self.next_ws_id += 1;
                let ws_id = self.next_ws_id;
                self.stats.ws_accepted += 1;
                let entry = self.rooms.entry(room.clone()).or_default();
                entry.sockets.insert(
                    ws_id,
                    SimSocket {
                        attachment_json: attachment_json.clone(),
                        closing: false,
                        closing_worker: None,
                        inbox: Vec::new(),
                    },
                );
                HostResp::WsId(ws_id)
            }
            HostReq::ListSockets { room } => {
                let list = self
                    .rooms
                    .get(room)
                    .map(|r| {
                        r.sockets
                            .iter()
                            .map(|(&id, s)| (id, s.attachment_json.clone()))
                            .collect()
                    })
                    .unwrap_or_default();
                HostResp::Sockets(list)
            }
            HostReq::SetAttachment {
                room,
                ws_id,
                attachment_json,
            } => {
                if let Some(r) = self.rooms.get_mut(room) {
                    if let Some(s) = r.sockets.get_mut(ws_id) {
                        s.attachment_json = attachment_json.clone();
                    }
                }
                HostResp::OkUnit
            }
            HostReq::SendWs { room, ws_id, text } => {
                self.stats.ws_frames_sent += 1;
                if let Some(r) = self.rooms.get_mut(room) {
                    r.op_frames
                        .entry(worker_id)
                        .or_default()
                        .push((*ws_id, text.clone()));
                    if let Some(s) = r.sockets.get_mut(ws_id) {
                        if s.inbox.len() < 128 {
                            s.inbox.push(text.clone());
                        }
                    }
                }
                HostResp::OkUnit
            }
        }
    }
}
