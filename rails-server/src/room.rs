//! Transport-agnostic multiplayer room Durable Object and HTTP router.
//!
//! `worker_entry.rs` binds these handlers to Cloudflare Workers and Durable
//! Objects; native unit tests and the `uatu` Wasm simulation harness drive the
//! exact same logic against in-memory backends.

use crate::engine::ai::play_ai_turn;
use crate::engine::ebm::default_server_map;
use crate::engine::map::MapIndex;
use crate::engine::map::PlayerId;
use crate::engine::protocol::ClientMsg;
use crate::engine::protocol::DraftPreview;
use crate::engine::protocol::RoomLobby;
use crate::engine::protocol::SeatInfo;
use crate::engine::protocol::ServerMsg;
use crate::engine::rules::apply_action;
use crate::engine::rules::new_game;
use crate::engine::rules::validate_game_config;
use crate::engine::rules::PlayerSpec;
use crate::engine::state::Action;
use crate::engine::state::GameConfig;
use crate::engine::state::GameState;
use crate::engine::state::RuleError;
use crate::engine::state::TurnPhase;
use crate::engine::state::PLAYER_COLORS;
use async_trait::async_trait;
use serde::Deserialize;
use serde::Serialize;

pub const ROOM_KEY: &str = "room_doc";

pub type WsId = u64;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SeatRecord {
    pub slot: PlayerId,
    pub name: String,
    pub color: String,
    pub is_bot: bool,
    pub token: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RoomDoc {
    pub code: String,
    pub config: GameConfig,
    pub seats: Vec<SeatRecord>,
    pub seq: u64,
    pub game: Option<GameState>,
}

impl RoomDoc {
    pub fn new(code: String) -> Self {
        Self {
            code,
            config: GameConfig::standard(),
            seats: Vec::new(),
            seq: 0,
            game: None,
        }
    }

    pub fn lobby(&self, connected_slots: &[PlayerId]) -> RoomLobby {
        RoomLobby {
            code: self.code.clone(),
            config: self.config.clone(),
            seats: self
                .seats
                .iter()
                .map(|s| SeatInfo {
                    slot: s.slot,
                    name: s.name.clone(),
                    color: s.color.clone(),
                    is_bot: s.is_bot,
                    connected: s.is_bot || connected_slots.contains(&s.slot),
                })
                .collect(),
            started: self.game.is_some(),
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct WsAttachment {
    pub slot: Option<PlayerId>,
    /// Stable per-seat token so seat identity survives bot removals and mid-op
    /// crashes even if a socket's cached `slot` index has not been rewritten yet.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub token: Option<String>,
}

impl WsAttachment {
    pub fn seated(slot: PlayerId, token: String) -> Self {
        Self {
            slot: Some(slot),
            token: Some(token),
        }
    }

    /// Resolve the socket's current human seat slot against `doc`.
    pub fn resolve_slot(&self, doc: &RoomDoc) -> Option<PlayerId> {
        if let Some(tok) = self.token.as_deref() {
            return doc
                .seats
                .iter()
                .find(|s| !s.is_bot && s.token == tok)
                .map(|s| s.slot);
        }
        self.slot.filter(|&slot| {
            doc.seats
                .get(slot as usize)
                .is_some_and(|seat| !seat.is_bot)
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HttpReply {
    pub status: u16,
    pub body: String,
    pub websocket: bool,
}

impl HttpReply {
    pub fn ok(body: impl Into<String>) -> Self {
        Self {
            status: 200,
            body: body.into(),
            websocket: false,
        }
    }

    pub fn empty(status: u16) -> Self {
        Self {
            status,
            body: String::new(),
            websocket: false,
        }
    }

    pub fn error(status: u16, message: impl Into<String>) -> Self {
        Self {
            status,
            body: message.into(),
            websocket: false,
        }
    }

    pub fn ws_accepted() -> Self {
        Self {
            status: 101,
            body: String::new(),
            websocket: true,
        }
    }
}

pub fn random_room_code(mut seed: u64) -> String {
    const ALPHABET: &[u8] = b"ABCDEFGHJKLMNPQRSTUVWXYZ23456789";
    let mut out = String::with_capacity(4);
    for _ in 0..4 {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let idx = ((seed >> 32) as usize) % ALPHABET.len();
        out.push(ALPHABET[idx] as char);
    }
    out
}

pub fn random_token(a: u64, b: u64) -> String {
    format!("{a:016x}{b:016x}")
}

/// Transport-agnostic client for routing Worker HTTP requests to a room Durable Object.
#[async_trait(?Send)]
pub trait RoomDoClient {
    async fn fetch_do(
        &self,
        room_code: &str,
        method: &str,
        path: &str,
        query: Option<&str>,
    ) -> Result<HttpReply, String>;

    fn random_u64(&self) -> u64;
}

pub fn valid_room_code(code: &str) -> bool {
    code.len() >= 3 && code.len() <= 8 && code.chars().all(|c| c.is_ascii_alphanumeric())
}

/// Parse `/api/rooms/<CODE>` or `/api/rooms/<CODE>/ws`, rejecting extra path
/// segments. Returns `(raw_code, is_websocket)`.
pub fn parse_room_route(path: &str) -> Option<(&str, bool)> {
    let rest = path.strip_prefix("/api/rooms/")?;
    let mut parts = rest.split('/');
    let code = parts.next()?;
    if code.is_empty() {
        return None;
    }
    match (parts.next(), parts.next()) {
        (None, None) => Some((code, false)),
        (Some("ws"), None) => Some((code, true)),
        _ => None,
    }
}

/// Handle a front-door Worker HTTP request.
pub async fn handle_worker_http<C: RoomDoClient>(
    client: &C,
    method: &str,
    path: &str,
    query: Option<&str>,
) -> Result<HttpReply, String> {
    if method == "OPTIONS" {
        return Ok(HttpReply::empty(204));
    }

    if path == "/health" {
        return Ok(HttpReply::ok("ok"));
    }

    if path == "/api/rooms" && method == "POST" {
        for _ in 0..8 {
            let code = random_room_code(client.random_u64());
            let init_query = format!("code={code}");
            let reply = client
                .fetch_do(&code, "POST", "/init", Some(&init_query))
                .await?;
            if reply.status == 409 {
                continue;
            }
            if reply.status >= 400 {
                return Ok(reply);
            }
            let body = format!(r#"{{"code":"{code}"}}"#);
            return Ok(HttpReply::ok(body));
        }
        return Ok(HttpReply::error(
            503,
            "Failed to allocate a unique room code; please retry",
        ));
    }

    // Routes: /api/rooms/<CODE>/ws or /api/rooms/<CODE>
    if let Some((raw_code, _is_ws)) = parse_room_route(path) {
        let code = raw_code.to_ascii_uppercase();
        if !valid_room_code(&code) {
            return Ok(HttpReply::error(400, "Invalid room code"));
        }
        return client.fetch_do(&code, method, path, query).await;
    }

    Ok(HttpReply::error(404, "Not found"))
}

/// Transport-agnostic backend for a single `GameRoomDo` Durable Object instance.
#[async_trait(?Send)]
pub trait RoomBackend {
    async fn load_doc(&self) -> Result<Option<RoomDoc>, String>;
    async fn save_doc(&self, doc: &RoomDoc) -> Result<(), String>;
    async fn accept_ws(&self, initial_attachment: WsAttachment) -> Result<WsId, String>;
    async fn list_sockets(&self) -> Result<Vec<(WsId, WsAttachment)>, String>;
    async fn set_attachment(&self, ws: WsId, attachment: WsAttachment) -> Result<(), String>;
    async fn send_ws(&self, ws: WsId, text: &str) -> Result<(), String>;
    fn random_u64(&self) -> u64;
}

/// Room Durable Object business logic.
pub struct RoomHandler<'a, B: RoomBackend> {
    backend: &'a B,
}

impl<'a, B: RoomBackend> RoomHandler<'a, B> {
    pub fn new(backend: &'a B) -> Self {
        Self { backend }
    }

    async fn load_room(&self, fallback_code: &str) -> Result<RoomDoc, String> {
        if let Some(doc) = self.backend.load_doc().await? {
            Ok(doc)
        } else {
            Ok(RoomDoc::new(fallback_code.to_string()))
        }
    }

    async fn save_room(&self, doc: &RoomDoc) -> Result<(), String> {
        self.backend.save_doc(doc).await
    }

    async fn connected_slots(&self, doc: &RoomDoc, exclude_ws: Option<WsId>) -> Vec<PlayerId> {
        match self.backend.list_sockets().await {
            Ok(sockets) => sockets
                .into_iter()
                .filter(|(id, _)| Some(*id) != exclude_ws)
                .filter_map(|(_, a)| a.resolve_slot(doc))
                .collect(),
            Err(_) => Vec::new(),
        }
    }

    async fn send_msg(&self, ws: WsId, msg: &ServerMsg) {
        if let Ok(json) = serde_json::to_string(msg) {
            let _ = self.backend.send_ws(ws, &json).await;
        }
    }

    async fn broadcast(&self, msg: &ServerMsg) {
        self.broadcast_excluding_ws(None, msg).await;
    }

    async fn broadcast_excluding_ws(&self, exclude_ws: Option<WsId>, msg: &ServerMsg) {
        if let Ok(json) = serde_json::to_string(msg) {
            if let Ok(sockets) = self.backend.list_sockets().await {
                for (ws, _) in sockets {
                    if Some(ws) == exclude_ws {
                        continue;
                    }
                    let _ = self.backend.send_ws(ws, &json).await;
                }
            }
        }
    }

    async fn broadcast_except(
        &self,
        doc: &RoomDoc,
        sender_slot: Option<PlayerId>,
        msg: &ServerMsg,
    ) {
        if let Ok(json) = serde_json::to_string(msg) {
            if let Ok(sockets) = self.backend.list_sockets().await {
                for (ws, att) in sockets {
                    if sender_slot.is_some() && att.resolve_slot(doc) == sender_slot {
                        continue;
                    }
                    let _ = self.backend.send_ws(ws, &json).await;
                }
            }
        }
    }

    fn run_bot_turns_if_needed(&self, map: &MapIndex, doc: &mut RoomDoc) {
        let Some(game) = doc.game.as_mut() else {
            return;
        };
        if !game.players.iter().any(|p| !p.is_bot) {
            return;
        }
        let mut guard = 0;
        while game.phase != TurnPhase::Finished && guard < 64 {
            let cur = game.current_player as usize;
            if cur >= game.players.len() || !game.players[cur].is_bot {
                break;
            }
            guard += 1;
            let before_player = game.current_player;
            let before_phase = game.phase;
            let ai_res = play_ai_turn(map, game);
            let stalled = game.phase != TurnPhase::Finished
                && game.current_player == before_player
                && game.phase == before_phase;
            if ai_res.is_err() || stalled {
                // Fall back to a minimal legal turn-advancing action so a bot
                // never stalls the room.
                let pid = game.current_player;
                let fallback = match game.phase {
                    TurnPhase::TrimHand => {
                        let excess = game.players[pid as usize].hand.len().saturating_sub(3);
                        Action::DiscardInitialCards {
                            indices: (0..excess).collect(),
                        }
                    }
                    TurnPhase::InitialBuild | TurnPhase::Operate | TurnPhase::Build => {
                        Action::EndTurn
                    }
                    TurnPhase::Finished => break,
                };
                if apply_action(map, game, pid, fallback).is_err() {
                    break;
                }
            }
            doc.seq += 1;
        }
    }

    pub async fn handle_fetch(&self, path: &str, query: Option<&str>) -> Result<HttpReply, String> {
        if path == "/init" {
            if self.backend.load_doc().await?.is_some() {
                return Ok(HttpReply::error(409, "Room already exists"));
            }
            let code = query
                .and_then(|q| {
                    q.split('&')
                        .filter_map(|pair| pair.split_once('='))
                        .find(|(k, _)| *k == "code")
                        .map(|(_, v)| v.to_ascii_uppercase())
                })
                .unwrap_or_else(|| "ROOM".to_string());
            let doc = RoomDoc::new(code);
            self.save_room(&doc).await?;
            return Ok(HttpReply::ok("initialized"));
        }

        let Some((raw_code, is_ws)) = parse_room_route(path) else {
            return Ok(HttpReply::error(404, "Not found"));
        };
        let code = raw_code.to_ascii_uppercase();

        if is_ws {
            if self.backend.load_doc().await?.is_none() {
                self.save_room(&RoomDoc::new(code)).await?;
            }
            self.backend.accept_ws(WsAttachment::default()).await?;
            return Ok(HttpReply::ws_accepted());
        }

        let doc = self.load_room(&code).await?;
        let connected = self.connected_slots(&doc, None).await;
        let lobby = doc.lobby(&connected);
        let body = serde_json::to_string(&lobby).unwrap_or_else(|_| "{}".to_string());
        Ok(HttpReply::ok(body))
    }

    pub async fn handle_ws_message(&self, ws: WsId, text: &str) -> Result<(), String> {
        let msg: ClientMsg = match serde_json::from_str(text) {
            Ok(m) => m,
            Err(e) => {
                self.send_msg(
                    ws,
                    &ServerMsg::Error {
                        message: format!("Malformed message: {e}"),
                    },
                )
                .await;
                return Ok(());
            }
        };

        if matches!(msg, ClientMsg::Ping) {
            self.send_msg(ws, &ServerMsg::Pong).await;
            return Ok(());
        }

        let mut doc = self.load_room("ROOM").await?;
        let attachment = self
            .backend
            .list_sockets()
            .await
            .ok()
            .and_then(|list| list.into_iter().find(|(id, _)| *id == ws).map(|(_, a)| a))
            .unwrap_or_default();
        let resolved_slot = attachment.resolve_slot(&doc);
        if resolved_slot != attachment.slot {
            let _ = self
                .backend
                .set_attachment(
                    ws,
                    WsAttachment {
                        slot: resolved_slot,
                        token: attachment.token.clone(),
                    },
                )
                .await;
        }

        match msg {
            ClientMsg::Join { name, color, token } => {
                let clean_name = name.trim();
                let clean_name = if clean_name.is_empty() {
                    "Conductor".to_string()
                } else {
                    clean_name.chars().take(24).collect()
                };

                // Reclaim seat by token if provided.
                if let Some(tok) = token {
                    if let Some(seat) = doc.seats.iter().find(|s| !s.is_bot && s.token == tok) {
                        let slot = seat.slot;
                        let tok_copy = seat.token.clone();
                        self.backend
                            .set_attachment(ws, WsAttachment::seated(slot, tok_copy.clone()))
                            .await?;
                        let connected = self.connected_slots(&doc, None).await;
                        let lobby = doc.lobby(&connected);
                        self.send_msg(
                            ws,
                            &ServerMsg::Welcome {
                                code: doc.code.clone(),
                                slot: Some(slot),
                                token: Some(tok_copy),
                                lobby: lobby.clone(),
                                state: doc.game.as_ref().map(|g| g.to_public()),
                            },
                        )
                        .await;
                        self.broadcast(&ServerMsg::LobbyUpdate { lobby }).await;
                        return Ok(());
                    }
                    // A fresh socket may carry a stale token from a prior room in
                    // localStorage and fall through to join normally; an already-seated
                    // socket sending an unknown token must not silently mutate its seat.
                    if resolved_slot.is_some() {
                        self.send_msg(
                            ws,
                            &ServerMsg::Error {
                                message: "Invalid reconnect token".into(),
                            },
                        )
                        .await;
                        return Ok(());
                    }
                }

                // If this socket already holds a human seat, reuse it instead of
                // allocating a duplicate seat.
                if let Some(slot) = resolved_slot {
                    let tok_copy = doc.seats[slot as usize].token.clone();
                    if doc.game.is_none() && doc.seats[slot as usize].name != clean_name {
                        doc.seats[slot as usize].name = clean_name;
                        self.save_room(&doc).await?;
                    }
                    self.backend
                        .set_attachment(ws, WsAttachment::seated(slot, tok_copy.clone()))
                        .await?;
                    let connected = self.connected_slots(&doc, None).await;
                    let lobby = doc.lobby(&connected);
                    self.send_msg(
                        ws,
                        &ServerMsg::Welcome {
                            code: doc.code.clone(),
                            slot: Some(slot),
                            token: Some(tok_copy),
                            lobby: lobby.clone(),
                            state: doc.game.as_ref().map(|g| g.to_public()),
                        },
                    )
                    .await;
                    self.broadcast(&ServerMsg::LobbyUpdate { lobby }).await;
                    return Ok(());
                }

                // If game already started or room full, join as spectator.
                if doc.game.is_some() || doc.seats.len() >= 6 {
                    let connected = self.connected_slots(&doc, None).await;
                    let lobby = doc.lobby(&connected);
                    self.send_msg(
                        ws,
                        &ServerMsg::Welcome {
                            code: doc.code.clone(),
                            slot: None,
                            token: None,
                            lobby,
                            state: doc.game.as_ref().map(|g| g.to_public()),
                        },
                    )
                    .await;
                    return Ok(());
                }

                // Assign new seat.
                let slot = doc.seats.len() as PlayerId;
                let used_colors: Vec<&str> = doc.seats.iter().map(|s| s.color.as_str()).collect();
                let picked_color = color
                    .filter(|c| {
                        PLAYER_COLORS.contains(&c.as_str()) && !used_colors.contains(&c.as_str())
                    })
                    .unwrap_or_else(|| {
                        PLAYER_COLORS
                            .iter()
                            .find(|c| !used_colors.contains(*c))
                            .copied()
                            .unwrap_or(PLAYER_COLORS[slot as usize % PLAYER_COLORS.len()])
                            .to_string()
                    });
                let new_token = random_token(self.backend.random_u64(), self.backend.random_u64());
                doc.seats.push(SeatRecord {
                    slot,
                    name: clean_name,
                    color: picked_color,
                    is_bot: false,
                    token: new_token.clone(),
                });
                self.save_room(&doc).await?;
                self.backend
                    .set_attachment(ws, WsAttachment::seated(slot, new_token.clone()))
                    .await?;

                let connected = self.connected_slots(&doc, None).await;
                let lobby = doc.lobby(&connected);
                self.send_msg(
                    ws,
                    &ServerMsg::Welcome {
                        code: doc.code.clone(),
                        slot: Some(slot),
                        token: Some(new_token),
                        lobby: lobby.clone(),
                        state: None,
                    },
                )
                .await;
                self.broadcast(&ServerMsg::LobbyUpdate { lobby }).await;
            }

            ClientMsg::UpdateConfig { config } => {
                if resolved_slot.is_none() {
                    self.send_msg(
                        ws,
                        &ServerMsg::Error {
                            message: "Join the room as a player before changing config".into(),
                        },
                    )
                    .await;
                    return Ok(());
                }
                if doc.game.is_some() {
                    self.send_msg(
                        ws,
                        &ServerMsg::Error {
                            message: "Cannot change config after game starts".into(),
                        },
                    )
                    .await;
                    return Ok(());
                }
                if let Err(e) = validate_game_config(default_server_map(), &config) {
                    self.send_msg(ws, &ServerMsg::Error { message: e.message })
                        .await;
                    return Ok(());
                }
                doc.config = config;
                self.save_room(&doc).await?;
                let connected = self.connected_slots(&doc, None).await;
                let lobby = doc.lobby(&connected);
                self.broadcast(&ServerMsg::LobbyUpdate { lobby }).await;
            }

            ClientMsg::AddBot { name } => {
                if resolved_slot.is_none() {
                    self.send_msg(
                        ws,
                        &ServerMsg::Error {
                            message: "Join the room as a player before adding a bot".into(),
                        },
                    )
                    .await;
                    return Ok(());
                }
                if doc.game.is_some() || doc.seats.len() >= 6 {
                    self.send_msg(
                        ws,
                        &ServerMsg::Error {
                            message: "Cannot add bot right now".into(),
                        },
                    )
                    .await;
                    return Ok(());
                }
                let slot = doc.seats.len() as PlayerId;
                let used_colors: Vec<&str> = doc.seats.iter().map(|s| s.color.as_str()).collect();
                let color = PLAYER_COLORS
                    .iter()
                    .find(|c| !used_colors.contains(*c))
                    .copied()
                    .unwrap_or(PLAYER_COLORS[slot as usize % PLAYER_COLORS.len()])
                    .to_string();
                let bot_name = name.unwrap_or_else(|| format!("RailBot {}", slot + 1));
                doc.seats.push(SeatRecord {
                    slot,
                    name: bot_name,
                    color,
                    is_bot: true,
                    token: String::new(),
                });
                self.save_room(&doc).await?;
                let connected = self.connected_slots(&doc, None).await;
                let lobby = doc.lobby(&connected);
                self.broadcast(&ServerMsg::LobbyUpdate { lobby }).await;
            }

            ClientMsg::RemoveBot { slot } => {
                if resolved_slot.is_none() {
                    self.send_msg(
                        ws,
                        &ServerMsg::Error {
                            message: "Join the room as a player before removing a bot".into(),
                        },
                    )
                    .await;
                    return Ok(());
                }
                if doc.game.is_some() {
                    return Ok(());
                }
                if let Some(pos) = doc.seats.iter().position(|s| s.slot == slot && s.is_bot) {
                    doc.seats.remove(pos);
                    for (i, s) in doc.seats.iter_mut().enumerate() {
                        s.slot = i as PlayerId;
                    }
                    self.save_room(&doc).await?;

                    // Update cached slot indices on shifted sockets and inform those clients.
                    let mut shifted: Vec<(WsId, PlayerId, String)> = Vec::new();
                    if let Ok(sockets) = self.backend.list_sockets().await {
                        for (other_ws, other_att) in sockets {
                            let new_slot = other_att.resolve_slot(&doc);
                            if new_slot != other_att.slot {
                                let _ = self
                                    .backend
                                    .set_attachment(
                                        other_ws,
                                        WsAttachment {
                                            slot: new_slot,
                                            token: other_att.token.clone(),
                                        },
                                    )
                                    .await;
                                if let (Some(ns), Some(tok)) = (new_slot, other_att.token) {
                                    shifted.push((other_ws, ns, tok));
                                }
                            }
                        }
                    }

                    let connected = self.connected_slots(&doc, None).await;
                    let lobby = doc.lobby(&connected);
                    for (other_ws, new_slot, tok) in shifted {
                        self.send_msg(
                            other_ws,
                            &ServerMsg::Welcome {
                                code: doc.code.clone(),
                                slot: Some(new_slot),
                                token: Some(tok),
                                lobby: lobby.clone(),
                                state: None,
                            },
                        )
                        .await;
                    }
                    self.broadcast(&ServerMsg::LobbyUpdate { lobby }).await;
                }
            }

            ClientMsg::StartGame => {
                if resolved_slot.is_none() {
                    self.send_msg(
                        ws,
                        &ServerMsg::Error {
                            message: "Join the room as a player before starting the game".into(),
                        },
                    )
                    .await;
                    return Ok(());
                }
                if doc.game.is_some() {
                    return Ok(());
                }
                if doc.seats.len() < 2 {
                    self.send_msg(
                        ws,
                        &ServerMsg::Error {
                            message: "Need at least 2 players (or add a RailBot) to start".into(),
                        },
                    )
                    .await;
                    return Ok(());
                }
                if !doc.seats.iter().any(|s| !s.is_bot) {
                    self.send_msg(
                        ws,
                        &ServerMsg::Error {
                            message: "At least one human player is required to start".into(),
                        },
                    )
                    .await;
                    return Ok(());
                }
                let map = default_server_map();
                let specs: Vec<PlayerSpec> = doc
                    .seats
                    .iter()
                    .map(|s| PlayerSpec {
                        name: s.name.clone(),
                        color: Some(s.color.clone()),
                        is_bot: s.is_bot,
                    })
                    .collect();
                match new_game(map, doc.config.clone(), &specs, self.backend.random_u64()) {
                    Ok(g) => {
                        doc.game = Some(g);
                        doc.seq = 1;
                        self.run_bot_turns_if_needed(map, &mut doc);
                        self.save_room(&doc).await?;
                        let connected = self.connected_slots(&doc, None).await;
                        let lobby = doc.lobby(&connected);
                        self.broadcast(&ServerMsg::LobbyUpdate { lobby }).await;
                        if let Some(g) = &doc.game {
                            self.broadcast(&ServerMsg::StateUpdate {
                                seq: doc.seq,
                                state: g.to_public(),
                            })
                            .await;
                        }
                    }
                    Err(e) => {
                        self.send_msg(ws, &ServerMsg::Error { message: e.message })
                            .await;
                    }
                }
            }

            ClientMsg::GameAction { action } => {
                let Some(slot) = resolved_slot else {
                    self.send_msg(
                        ws,
                        &ServerMsg::Error {
                            message: "Spectators cannot perform actions".into(),
                        },
                    )
                    .await;
                    return Ok(());
                };
                let map = default_server_map();
                let res = match doc.game.as_mut() {
                    Some(g) => apply_action(map, g, slot, action),
                    None => Err(RuleError::new("Game has not started")),
                };
                match res {
                    Ok(()) => {
                        doc.seq += 1;
                        self.run_bot_turns_if_needed(map, &mut doc);
                        self.save_room(&doc).await?;
                        if let Some(g) = &doc.game {
                            self.broadcast(&ServerMsg::StateUpdate {
                                seq: doc.seq,
                                state: g.to_public(),
                            })
                            .await;
                        }
                    }
                    Err(e) => {
                        self.send_msg(ws, &ServerMsg::Error { message: e.message })
                            .await;
                    }
                }
            }

            ClientMsg::Draft {
                build_edges,
                move_path,
            } => {
                if let Some(slot) = resolved_slot {
                    self.broadcast_except(
                        &doc,
                        Some(slot),
                        &ServerMsg::DraftBroadcast {
                            draft: DraftPreview {
                                player_id: slot,
                                build_edges,
                                move_path,
                            },
                        },
                    )
                    .await;
                }
            }

            ClientMsg::Ping => {}
        }

        Ok(())
    }

    pub async fn handle_ws_close(&self, ws: WsId) -> Result<(), String> {
        if let Ok(doc) = self.load_room("ROOM").await {
            let connected = self.connected_slots(&doc, Some(ws)).await;
            let lobby = doc.lobby(&connected);
            self.broadcast_excluding_ws(Some(ws), &ServerMsg::LobbyUpdate { lobby })
                .await;
        }
        Ok(())
    }
}
