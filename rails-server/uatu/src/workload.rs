//! Deterministic multiplayer client & adversarial workload generator for
//! `rails-server`.
//!
//! Exercises HTTP routing, room creation (including code collisions),
//! WebSocket lifecycle (connect, join, duplicate join, token reconnect,
//! spectator mode, close), lobby mutations (`UpdateConfig`, `AddBot`,
//! `RemoveBot`, `StartGame`), and full Empire Builder gameplay across all
//! phases, actions, upgrades/crossgrades, loans, undo, events, and bots.

use crate::protocol::GuestOp;
use crate::services::SimBackend;
use rails_server::engine::ebm::default_server_map;
use rails_server::engine::map::Card;
use rails_server::engine::map::EventEffect;
use rails_server::engine::map::MapIndex;
use rails_server::engine::map::MilepostId;
use rails_server::engine::map::PlayerId;
use rails_server::engine::protocol::ClientMsg;
use rails_server::engine::rules::active_hazards;
use rails_server::engine::rules::can_enter_city;
use rails_server::engine::rules::edge_owners_map;
use rails_server::engine::rules::effective_move_limit;
use rails_server::engine::rules::opponent_occupied_edges;
use rails_server::engine::rules::player_build_anchors;
use rails_server::engine::rules::player_owned_edges;
use rails_server::engine::state::Action;
use rails_server::engine::state::GameConfig;
use rails_server::engine::state::GameMode;
use rails_server::engine::state::GameState;
use rails_server::engine::state::TrainTier;
use rails_server::engine::state::TurnPhase;
use rails_server::room::RoomDoc;
use rails_server::room::WsId;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use uatu::choices::Choices;

const PLAYER_NAMES: &[&str] = &[
    "Alice",
    "Bob",
    "Carol",
    "Dave",
    "Eve",
    "Frank",
    "   ",
    "SuperLongConductorNameExceedingTwentyFourChars",
];

/// Metadata attached to a spawned operation so `RailsServerTarget` can check
/// operation-specific invariants when it finishes.
#[derive(Debug, Clone)]
pub enum OpMeta {
    CreateRoom {
        forced_collision: bool,
    },
    GetLobby {
        room: String,
    },
    ConnectWs {
        room: String,
    },
    HttpProbe {
        kind: &'static str,
    },
    WsJoin {
        room: String,
        ws_id: WsId,
        reconnect_token: Option<String>,
    },
    WsUpdateConfig {
        room: String,
        ws_id: WsId,
        config: GameConfig,
    },
    WsAddBot {
        room: String,
        ws_id: WsId,
    },
    WsRemoveBot {
        room: String,
        ws_id: WsId,
        target_slot: PlayerId,
    },
    WsStartGame {
        room: String,
        ws_id: WsId,
    },
    WsGameAction {
        room: String,
        ws_id: WsId,
        action_tag: &'static str,
        /// True if the player's train was at a strike city before sending `DeliverEventBonus`.
        on_strike_city: bool,
    },
    WsDraft {
        room: String,
        ws_id: WsId,
    },
    WsPing {
        room: String,
        ws_id: WsId,
    },
    WsMalformed {
        room: String,
        ws_id: WsId,
    },
    WsClose {
        room: String,
        ws_id: WsId,
    },
}

fn socket_slot(
    sim_room: &crate::services::SimRoom,
    doc: Option<&RoomDoc>,
    ws_id: WsId,
) -> Option<PlayerId> {
    let att = sim_room.sockets.get(&ws_id)?.attachment();
    match doc {
        Some(d) => att.resolve_slot(d),
        None => att.slot,
    }
}

/// Client-side shadow tracking of known rooms, saved reconnect tokens, and
/// observed state sequence numbers.
#[derive(Debug, Clone, Default)]
pub struct RailsClientModel {
    /// Known room codes created or opened, mapped to the `rng_seed` used to create them.
    pub created_room_seeds: BTreeMap<String, u64>,
    /// Per-room saved reconnect tokens (`token -> (player_name, initial_slot)`).
    pub saved_tokens: BTreeMap<String, BTreeMap<String, String>>,
    /// Per-socket expected token (set when `Welcome` assigns a seat token to a socket).
    pub socket_tokens: BTreeMap<WsId, (String, String)>,
    /// Highest `StateUpdate.seq` observed per room.
    pub max_seq_seen: BTreeMap<String, u64>,
    /// Rooms that already had seats or a game when we saw them (must never be wiped by `/api/rooms`).
    pub active_rooms: BTreeSet<String>,
    /// Monotonic counter for deterministic operation variety.
    pub seq: u64,
}

impl RailsClientModel {
    pub fn next_op(
        &mut self,
        backend: &SimBackend,
        choices: &mut Choices,
        now_ms: i64,
    ) -> (GuestOp, OpMeta) {
        self.seq += 1;
        let op_seed = choices.next_u64() ^ (now_ms as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);

        let room_codes: Vec<String> = backend.rooms.keys().cloned().collect();

        // Always create at least one room first.
        if room_codes.is_empty() {
            return (
                GuestOp::Http {
                    method: "POST".to_string(),
                    path: "/api/rooms".to_string(),
                    query: None,
                    rng_seed: op_seed,
                },
                OpMeta::CreateRoom {
                    forced_collision: false,
                },
            );
        }

        // Occasionally create a second room (up to 2 rooms for multi-room concurrency)
        // or test room-code collision by replaying a prior creation seed.
        let any_active_game = backend.rooms.values().any(|r| {
            r.parsed_doc()
                .and_then(|d| d.game)
                .is_some_and(|g| g.phase != TurnPhase::Finished)
        });
        if room_codes.len() < 2 && choices.chance(if any_active_game { 4 } else { 12 }, 100) {
            return (
                GuestOp::Http {
                    method: "POST".to_string(),
                    path: "/api/rooms".to_string(),
                    query: None,
                    rng_seed: op_seed,
                },
                OpMeta::CreateRoom {
                    forced_collision: false,
                },
            );
        }

        // 2% room-code collision test: reuse the exact rng_seed of an existing active room.
        if !self.created_room_seeds.is_empty() && choices.chance(2, 100) {
            let entries: Vec<(&String, &u64)> = self.created_room_seeds.iter().collect();
            let (_, &colliding_seed) = entries[choices.gen_range(entries.len())];
            return (
                GuestOp::Http {
                    method: "POST".to_string(),
                    path: "/api/rooms".to_string(),
                    query: None,
                    rng_seed: colliding_seed,
                },
                OpMeta::CreateRoom {
                    forced_collision: true,
                },
            );
        }

        // 3% HTTP probes (health, OPTIONS, invalid room codes, 404, GET lobby).
        if choices.chance(3, 100) {
            return self.make_http_probe(&room_codes, choices, op_seed);
        }

        // Pick a room to interact with, biasing toward an active in-progress game
        // so simulations reach mid/late-game deliveries, events, and victory.
        let active_game_rooms: Vec<&String> = room_codes
            .iter()
            .filter(|code| {
                backend.rooms[*code]
                    .parsed_doc()
                    .and_then(|d| d.game)
                    .is_some_and(|g| g.phase != TurnPhase::Finished)
            })
            .collect();
        let room = if !active_game_rooms.is_empty() && choices.chance(85, 100) {
            active_game_rooms[choices.gen_range(active_game_rooms.len())].clone()
        } else {
            room_codes[choices.gen_range(room_codes.len())].clone()
        };
        let sim_room = &backend.rooms[&room];
        let open_sockets: Vec<WsId> = sim_room
            .sockets
            .iter()
            .filter(|(_, s)| !s.closing)
            .map(|(&id, _)| id)
            .collect();

        // If no open sockets in this room, connect one first.
        let doc = sim_room.parsed_doc();
        let in_game = doc.as_ref().is_some_and(|d| d.game.is_some());
        let extra_ws_pct = if in_game { 4 } else { 14 };
        if open_sockets.is_empty() || (open_sockets.len() < 3 && choices.chance(extra_ws_pct, 100))
        {
            return (
                GuestOp::Http {
                    method: "GET".to_string(),
                    path: format!("/api/rooms/{room}/ws"),
                    query: None,
                    rng_seed: op_seed,
                },
                OpMeta::ConnectWs { room },
            );
        }

        // 3% close an open socket (tests disconnect/reconnect + lobby connected flag).
        if open_sockets.len() >= 2 && choices.chance(3, 100) {
            let ws_id = open_sockets[choices.gen_range(open_sockets.len())];
            return (
                GuestOp::WsClose {
                    room: room.clone(),
                    ws_id,
                    rng_seed: op_seed,
                },
                OpMeta::WsClose { room, ws_id },
            );
        }

        let ws_id = open_sockets[choices.gen_range(open_sockets.len())];
        let sender_slot = socket_slot(sim_room, doc.as_ref(), ws_id);

        // 2% Ping or Malformed message.
        let misc = choices.gen_range(100);
        if misc < 1 {
            let text = if choices.chance(50, 100) {
                serde_json::to_string(&ClientMsg::Ping).expect("serialize ping")
            } else {
                r#"{"type":"ping","extra_int":42,"extra_str":"ignored"}"#.to_string()
            };
            return (
                GuestOp::WsMessage {
                    room: room.clone(),
                    ws_id,
                    text,
                    rng_seed: op_seed,
                },
                OpMeta::WsPing { room, ws_id },
            );
        }
        if misc < 4 {
            let bad = match choices.gen_range(14) {
                0 => "{not valid json".to_string(),
                1 => r#"{"type":"nonexistent_msg"}"#.to_string(),
                2 => r#"{"type":"game_action","action":{"type":"bogus"}}"#.to_string(),
                3 => r#"{"type":"join","name":123,"color":true}"#.to_string(),
                4 => r#"{"type":"update_config","config":{"mode":123,"events_enabled":"yes"}}"#
                    .to_string(),
                5 => r#"{"type":"update_config","config":{"mode":"fast","events_enabled":true,"victory_cash":1.5e2,"victory_major_cities":5}}"#.to_string(),
                6 => r#"{"type":"game_action","action":{"type":"build_track","edges":["bad"]}}"#
                    .to_string(),
                7 => r#"{"type":"game_action","action":{"type":"move_train","path":"chicago"}}"#
                    .to_string(),
                8 => r#"{"type":"game_action","action":{"type":"place_train","milepost":1.25}}"#
                    .to_string(),
                9 => r#"{"type":"game_action","action":{"type":"borrow","amount":-5}}"#
                    .to_string(),
                10 => r#"{"type":"game_action","action":{"type":"upgrade_train","target_tier":"rocket"}}"#.to_string(),
                11 => r#"{"type":"game_action","action":{"type":"deliver_load","slot":"zero","card_index":0,"demand_index":0}}"#.to_string(),
                12 => r#"{"type":"remove_bot","slot":999999999999999999999}"#.to_string(),
                _ => r#"{"type":"draft","edges":123,"move_path":true}"#.to_string(),
            };
            return (
                GuestOp::WsMessage {
                    room: room.clone(),
                    ws_id,
                    text: bad,
                    rng_seed: op_seed,
                },
                OpMeta::WsMalformed { room, ws_id },
            );
        }

        match doc {
            Some(ref d) if d.game.is_some() => {
                self.next_in_game_op(&room, d, sim_room, &open_sockets, choices, op_seed)
            }
            opt_doc => {
                let other_room_fast = backend
                    .rooms
                    .iter()
                    .filter(|(c, _)| c.as_str() != room.as_str())
                    .find_map(|(_, r)| r.parsed_doc().map(|d| d.config.mode == GameMode::Fast));
                self.next_lobby_op(
                    &room,
                    opt_doc.as_ref(),
                    ws_id,
                    sender_slot,
                    &open_sockets,
                    sim_room,
                    other_room_fast,
                    choices,
                    op_seed,
                )
            }
        }
    }

    fn make_http_probe(
        &self,
        room_codes: &[String],
        choices: &mut Choices,
        op_seed: u64,
    ) -> (GuestOp, OpMeta) {
        match choices.gen_range(9) {
            0 => (
                GuestOp::Http {
                    method: "GET".to_string(),
                    path: "/health".to_string(),
                    query: None,
                    rng_seed: op_seed,
                },
                OpMeta::HttpProbe { kind: "health" },
            ),
            1 => (
                GuestOp::Http {
                    method: "OPTIONS".to_string(),
                    path: "/api/rooms".to_string(),
                    query: None,
                    rng_seed: op_seed,
                },
                OpMeta::HttpProbe { kind: "options" },
            ),
            2 => (
                GuestOp::Http {
                    method: "OPTIONS".to_string(),
                    path: "/api/rooms/ABCD/ws".to_string(),
                    query: None,
                    rng_seed: op_seed,
                },
                OpMeta::HttpProbe { kind: "options_ws" },
            ),
            3 => (
                GuestOp::Http {
                    method: "GET".to_string(),
                    path: "/api/rooms/x".to_string(),
                    query: None,
                    rng_seed: op_seed,
                },
                OpMeta::HttpProbe { kind: "short_code" },
            ),
            4 => (
                GuestOp::Http {
                    method: "GET".to_string(),
                    path: "/api/rooms/BAD!CODE".to_string(),
                    query: None,
                    rng_seed: op_seed,
                },
                OpMeta::HttpProbe { kind: "bad_chars" },
            ),
            5 => (
                GuestOp::Http {
                    method: "GET".to_string(),
                    path: "/unknown/route".to_string(),
                    query: None,
                    rng_seed: op_seed,
                },
                OpMeta::HttpProbe { kind: "not_found" },
            ),
            6 => (
                GuestOp::Http {
                    method: "GET".to_string(),
                    path: "/api/rooms/ABCD/extra".to_string(),
                    query: None,
                    rng_seed: op_seed,
                },
                OpMeta::HttpProbe { kind: "not_found" },
            ),
            7 => (
                GuestOp::Http {
                    method: "GET".to_string(),
                    path: "/api/rooms/ABCD/extra/ws".to_string(),
                    query: None,
                    rng_seed: op_seed,
                },
                OpMeta::HttpProbe { kind: "not_found" },
            ),
            _ => {
                let room = room_codes[choices.gen_range(room_codes.len())].clone();
                (
                    GuestOp::Http {
                        method: "GET".to_string(),
                        path: format!("/api/rooms/{room}"),
                        query: None,
                        rng_seed: op_seed,
                    },
                    OpMeta::GetLobby { room },
                )
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn next_lobby_op(
        &self,
        room: &str,
        doc: Option<&RoomDoc>,
        ws_id: WsId,
        sender_slot: Option<PlayerId>,
        open_sockets: &[WsId],
        sim_room: &crate::services::SimRoom,
        other_room_fast: Option<bool>,
        choices: &mut Choices,
        op_seed: u64,
    ) -> (GuestOp, OpMeta) {
        let seat_count = doc.map_or(0, |d| d.seats.len());
        let bot_count = doc.map_or(0, |d| d.seats.iter().filter(|s| s.is_bot).count());
        let has_bots = bot_count > 0;
        let is_default_config = doc.is_none_or(|d| d.config == GameConfig::standard());

        // If this socket hasn't joined yet, usually join (but 18% of the time let an
        // unjoined socket probe lobby mutation endpoints to test authorization!).
        if sender_slot.is_none() && choices.chance(82, 100) {
            return self.make_join_msg(room, ws_id, choices, op_seed);
        }

        let roll = choices.gen_range(100);
        if seat_count < 2 && roll < 65 {
            // Prioritize getting players/bots into the lobby so games start quickly.
            if seat_count == 0 || choices.chance(45, 100) {
                let unjoined = open_sockets
                    .iter()
                    .copied()
                    .find(|&id| socket_slot(sim_room, doc, id).is_none());
                let target_ws = unjoined.unwrap_or(ws_id);
                return self.make_join_msg(room, target_ws, choices, op_seed);
            }
            return (
                GuestOp::WsMessage {
                    room: room.to_string(),
                    ws_id,
                    text: serde_json::to_string(&ClientMsg::AddBot {
                        name: if choices.chance(40, 100) {
                            Some(format!("Bot{}", self.seq))
                        } else {
                            None
                        },
                    })
                    .expect("serialize add_bot"),
                    rng_seed: op_seed,
                },
                OpMeta::WsAddBot {
                    room: room.to_string(),
                    ws_id,
                },
            );
        }

        // Before starting a game on default config, frequently configure Fast mode +
        // events + attainable victory thresholds so games reach TrimHand, deliveries,
        // events, final_round, and Finished within exploration budgets.
        if sender_slot.is_some() && is_default_config && choices.chance(65, 100) {
            let config = self.make_config(other_room_fast, choices);
            return (
                GuestOp::WsMessage {
                    room: room.to_string(),
                    ws_id,
                    text: serde_json::to_string(&ClientMsg::UpdateConfig {
                        config: config.clone(),
                    })
                    .expect("serialize update_config"),
                    rng_seed: op_seed,
                },
                OpMeta::WsUpdateConfig {
                    room: room.to_string(),
                    ws_id,
                    config,
                },
            );
        }

        if roll < 10 {
            // Join (may be duplicate join on already-seated socket or token reconnect!).
            return self.make_join_msg(room, ws_id, choices, op_seed);
        }
        if roll < 24 {
            // UpdateConfig (fast, standard, events, and occasional adversarial values).
            let config = self.make_config(other_room_fast, choices);
            let mut text = serde_json::to_string(&ClientMsg::UpdateConfig {
                config: config.clone(),
            })
            .expect("serialize update_config");
            if choices.chance(30, 100) && text.ends_with("}}") {
                text.truncate(text.len() - 2);
                text.push_str(r#","extra_int":42,"extra_str":"ignored"}}"#);
            }
            return (
                GuestOp::WsMessage {
                    room: room.to_string(),
                    ws_id,
                    text,
                    rng_seed: op_seed,
                },
                OpMeta::WsUpdateConfig {
                    room: room.to_string(),
                    ws_id,
                    config,
                },
            );
        }
        if roll < 36 && bot_count < 2 {
            return (
                GuestOp::WsMessage {
                    room: room.to_string(),
                    ws_id,
                    text: serde_json::to_string(&ClientMsg::AddBot { name: None })
                        .expect("serialize add_bot"),
                    rng_seed: op_seed,
                },
                OpMeta::WsAddBot {
                    room: room.to_string(),
                    ws_id,
                },
            );
        }
        if roll < 48 && (has_bots || choices.chance(15, 100)) {
            let target_slot = doc
                .and_then(|d| {
                    // Prefer removing a bot that sits before a human seat to expose slot-shift bugs!
                    let bots: Vec<PlayerId> = d
                        .seats
                        .iter()
                        .filter(|s| s.is_bot)
                        .map(|s| s.slot)
                        .collect();
                    if !bots.is_empty() && choices.chance(80, 100) {
                        Some(bots[choices.gen_range(bots.len())])
                    } else if !d.seats.is_empty() {
                        Some(d.seats[choices.gen_range(d.seats.len())].slot)
                    } else {
                        None
                    }
                })
                .unwrap_or(0);
            return (
                GuestOp::WsMessage {
                    room: room.to_string(),
                    ws_id,
                    text: serde_json::to_string(&ClientMsg::RemoveBot { slot: target_slot })
                        .expect("serialize remove_bot"),
                    rng_seed: op_seed,
                },
                OpMeta::WsRemoveBot {
                    room: room.to_string(),
                    ws_id,
                    target_slot,
                },
            );
        }

        // StartGame!
        (
            GuestOp::WsMessage {
                room: room.to_string(),
                ws_id,
                text: serde_json::to_string(&ClientMsg::StartGame).expect("serialize start_game"),
                rng_seed: op_seed,
            },
            OpMeta::WsStartGame {
                room: room.to_string(),
                ws_id,
            },
        )
    }

    fn make_join_msg(
        &self,
        room: &str,
        ws_id: WsId,
        choices: &mut Choices,
        op_seed: u64,
    ) -> (GuestOp, OpMeta) {
        let name = PLAYER_NAMES[choices.gen_range(PLAYER_NAMES.len())].to_string();
        let color = if choices.chance(30, 100) {
            if choices.chance(15, 100) {
                // Adversarial invalid color (must fall back to a valid palette entry).
                Some("javascript:alert(1)".to_string())
            } else {
                Some(
                    rails_server::engine::state::PLAYER_COLORS
                        [choices.gen_range(rails_server::engine::state::PLAYER_COLORS.len())]
                    .to_string(),
                )
            }
        } else {
            None
        };

        let reconnect_token = if let Some(tokens) = self.saved_tokens.get(room) {
            if !tokens.is_empty() && choices.chance(35, 100) {
                let list: Vec<&String> = tokens.keys().collect();
                Some(list[choices.gen_range(list.len())].clone())
            } else if choices.chance(10, 100) {
                Some("bogus-token-0000".to_string())
            } else {
                None
            }
        } else {
            None
        };

        let msg = ClientMsg::Join {
            name,
            color,
            token: reconnect_token.clone(),
        };
        (
            GuestOp::WsMessage {
                room: room.to_string(),
                ws_id,
                text: serde_json::to_string(&msg).expect("serialize join"),
                rng_seed: op_seed,
            },
            OpMeta::WsJoin {
                room: room.to_string(),
                ws_id,
                reconnect_token,
            },
        )
    }

    fn make_config(&self, other_room_fast: Option<bool>, choices: &mut Choices) -> GameConfig {
        let mode = match other_room_fast {
            Some(false) if choices.chance(80, 100) => GameMode::Fast,
            Some(true) if choices.chance(80, 100) => GameMode::Standard,
            _ if choices.chance(55, 100) => GameMode::Fast,
            _ => GameMode::Standard,
        };
        let events_enabled = choices.chance(85, 100);
        // Mix fast-completing thresholds (so exploration reaches final_round
        // and Finished), standard (250, 5) for long event/delivery runs, and invalid configs.
        let (victory_cash, victory_major_cities) = if mode == GameMode::Fast
            && other_room_fast == Some(false)
            && choices.chance(70, 100)
        {
            (25, 1)
        } else {
            match choices.gen_range(20) {
                0 => (0, 5),
                1 => (250, 0),
                2 => (250, 99),
                3..=6 => (25, 1),
                7..=10 => (45, 2),
                _ => (250, 5),
            }
        };
        GameConfig {
            map_id: "na_classic".to_string(),
            mode,
            events_enabled,
            victory_cash,
            victory_major_cities,
        }
    }

    fn next_in_game_op(
        &self,
        room: &str,
        doc: &RoomDoc,
        sim_room: &crate::services::SimRoom,
        open_sockets: &[WsId],
        choices: &mut Choices,
        op_seed: u64,
    ) -> (GuestOp, OpMeta) {
        let game = doc.game.as_ref().expect("game is Some");
        let cur_pid = game.current_player;

        // Find a socket holding the current player's seat, if any.
        let cur_ws = open_sockets
            .iter()
            .copied()
            .find(|&id| socket_slot(sim_room, Some(doc), id) == Some(cur_pid));

        // 8% non-action in-game traffic: spectator Join, token reconnect, Draft, post-start lobby mutation.
        let side_roll = choices.gen_range(100);
        if side_roll < 3 {
            let ws_id = open_sockets[choices.gen_range(open_sockets.len())];
            return self.make_join_msg(room, ws_id, choices, op_seed);
        }
        if side_roll < 5 {
            let ws_id =
                cur_ws.unwrap_or_else(|| open_sockets[choices.gen_range(open_sockets.len())]);
            let msg = ClientMsg::Draft {
                build_edges: vec![(0, 1)],
                move_path: vec![0, 1],
            };
            return (
                GuestOp::WsMessage {
                    room: room.to_string(),
                    ws_id,
                    text: serde_json::to_string(&msg).expect("serialize draft"),
                    rng_seed: op_seed,
                },
                OpMeta::WsDraft {
                    room: room.to_string(),
                    ws_id,
                },
            );
        }
        if side_roll < 8 {
            // Try post-start UpdateConfig / AddBot / RemoveBot / StartGame (must be rejected/no-op).
            let ws_id = open_sockets[choices.gen_range(open_sockets.len())];
            match choices.gen_range(4) {
                0 => {
                    let config = GameConfig::fast();
                    return (
                        GuestOp::WsMessage {
                            room: room.to_string(),
                            ws_id,
                            text: serde_json::to_string(&ClientMsg::UpdateConfig {
                                config: config.clone(),
                            })
                            .expect("serialize"),
                            rng_seed: op_seed,
                        },
                        OpMeta::WsUpdateConfig {
                            room: room.to_string(),
                            ws_id,
                            config,
                        },
                    );
                }
                1 => {
                    return (
                        GuestOp::WsMessage {
                            room: room.to_string(),
                            ws_id,
                            text: serde_json::to_string(&ClientMsg::AddBot { name: None })
                                .expect("serialize"),
                            rng_seed: op_seed,
                        },
                        OpMeta::WsAddBot {
                            room: room.to_string(),
                            ws_id,
                        },
                    );
                }
                2 => {
                    return (
                        GuestOp::WsMessage {
                            room: room.to_string(),
                            ws_id,
                            text: serde_json::to_string(&ClientMsg::RemoveBot { slot: 0 })
                                .expect("serialize"),
                            rng_seed: op_seed,
                        },
                        OpMeta::WsRemoveBot {
                            room: room.to_string(),
                            ws_id,
                            target_slot: 0,
                        },
                    );
                }
                _ => {
                    return (
                        GuestOp::WsMessage {
                            room: room.to_string(),
                            ws_id,
                            text: serde_json::to_string(&ClientMsg::StartGame).expect("serialize"),
                            rng_seed: op_seed,
                        },
                        OpMeta::WsStartGame {
                            room: room.to_string(),
                            ws_id,
                        },
                    );
                }
            }
        }

        // If the current human player is disconnected, reconnect them with their saved token!
        if cur_ws.is_none() {
            if let Some(seat) = doc.seats.get(cur_pid as usize) {
                if !seat.is_bot && !seat.token.is_empty() {
                    let unjoined = open_sockets
                        .iter()
                        .copied()
                        .find(|&id| socket_slot(sim_room, Some(doc), id).is_none());
                    if let Some(ws_id) = unjoined {
                        let msg = ClientMsg::Join {
                            name: seat.name.clone(),
                            color: None,
                            token: Some(seat.token.clone()),
                        };
                        return (
                            GuestOp::WsMessage {
                                room: room.to_string(),
                                ws_id,
                                text: serde_json::to_string(&msg).expect("serialize join"),
                                rng_seed: op_seed,
                            },
                            OpMeta::WsJoin {
                                room: room.to_string(),
                                ws_id,
                                reconnect_token: Some(seat.token.clone()),
                            },
                        );
                    }
                    // Otherwise open a new socket to reconnect.
                    return (
                        GuestOp::Http {
                            method: "GET".to_string(),
                            path: format!("/api/rooms/{room}/ws"),
                            query: None,
                            rng_seed: op_seed,
                        },
                        OpMeta::ConnectWs {
                            room: room.to_string(),
                        },
                    );
                }
            }
        }

        // 6% send an action from a wrong player or spectator socket (must be rejected!).
        let ws_id = match cur_ws {
            Some(ws) if !choices.chance(6, 100) => ws,
            _ => open_sockets[choices.gen_range(open_sockets.len())],
        };
        let sender_slot = socket_slot(sim_room, Some(doc), ws_id);

        let map = default_server_map();
        let (action, action_tag, on_strike_city) =
            choose_game_action(map, game, sender_slot.unwrap_or(cur_pid), choices);

        (
            GuestOp::WsMessage {
                room: room.to_string(),
                ws_id,
                text: serde_json::to_string(&ClientMsg::GameAction { action })
                    .expect("serialize game_action"),
                rng_seed: op_seed,
            },
            OpMeta::WsGameAction {
                room: room.to_string(),
                ws_id,
                action_tag,
                on_strike_city,
            },
        )
    }
}

/// Choose a realistic or edge-case `Action` for `pid` given the current `GameState`.
/// Uses strictly deterministic ordering (sorted vectors / BTreeSet).
fn choose_game_action(
    map: &MapIndex,
    state: &GameState,
    pid: PlayerId,
    choices: &mut Choices,
) -> (Action, &'static str, bool) {
    let is_current = state.current_player == pid;
    let Some(player) = state.players.get(pid as usize) else {
        return (Action::EndTurn, "end_turn", false);
    };

    // If `can_undo` is advertised, test `Undo` 8% of the time!
    if is_current && state.turn_tracker.can_undo && choices.chance(8, 100) {
        return (Action::Undo, "undo", false);
    }

    // 3% test Borrow across all phases (valid & invalid amounts, even in TrimHand/InitialBuild!).
    if choices.chance(3, 100) {
        let amount = match choices.gen_range(5) {
            0 => 0,
            1 => 25,
            2 => 5,
            3 => 15,
            _ => 20,
        };
        return (Action::Borrow { amount }, "borrow", false);
    }

    // 2% test Undo when can_undo is false (must be rejected cleanly).
    if choices.chance(2, 100) {
        return (Action::Undo, "undo", false);
    }

    match state.phase {
        TurnPhase::Finished => (Action::EndTurn, "end_turn", false),
        TurnPhase::TrimHand => {
            let hand_len = player.hand.len();
            let to_drop = hand_len.saturating_sub(3);
            if choices.chance(15, 100) {
                // Adversarial discard indices (duplicate or out-of-bounds).
                let bad = match choices.gen_range(3) {
                    0 => vec![0, 0],
                    1 => vec![99],
                    _ => vec![],
                };
                return (
                    Action::DiscardInitialCards { indices: bad },
                    "discard_initial",
                    false,
                );
            }
            let indices: Vec<usize> = (0..to_drop).collect();
            (
                Action::DiscardInitialCards { indices },
                "discard_initial",
                false,
            )
        }
        TurnPhase::InitialBuild | TurnPhase::Build => {
            // Test train upgrades & crossgrades (including HeavyFreight -> FastFreight while carrying 3 cargo!).
            let upgrade_pct = if state.phase == TurnPhase::Build {
                22
            } else {
                6
            };
            if choices.chance(upgrade_pct, 100) {
                let target_tier =
                    choose_upgrade_target(player.train_tier, player.cargo.len(), choices);
                return (Action::UpgradeTrain { target_tier }, "upgrade_train", false);
            }

            // Build legal track toward carried cargo destination or best demand pair, then end turn
            // promptly so exploration advances into Operate, deliveries, events, and victory.
            let build_pct = if state.turn_tracker.build_spent >= 10 {
                10
            } else {
                85
            };
            if choices.chance(build_pct, 100) {
                if let Some(edges) = choose_build_edges(map, state, pid, choices) {
                    return (Action::BuildTrack { edges }, "build_track", false);
                }
            }

            // Adversarial BuildTrack / wrong-phase probes to exercise validation branches.
            if choices.chance(6, 100) {
                return match choices.gen_range(6) {
                    0 => (Action::BuildTrack { edges: vec![] }, "build_track", false),
                    1 => (
                        Action::BuildTrack {
                            edges: vec![(0, 0)],
                        },
                        "build_track",
                        false,
                    ),
                    2 => (
                        Action::BuildTrack {
                            edges: vec![(60000, 60001)],
                        },
                        "build_track",
                        false,
                    ),
                    3 => (Action::EndOperatePhase, "end_operate", false),
                    4 => (Action::PitchHand, "pitch_hand", false),
                    _ => (
                        Action::DiscardInitialCards { indices: vec![0] },
                        "discard_initial",
                        false,
                    ),
                };
            }

            (Action::EndTurn, "end_turn", false)
        }
        TurnPhase::Operate => {
            // 1. Place train if not placed.
            if player.train_pos.is_none() {
                if choices.chance(8, 100) {
                    // Adversarial placement: non-city milepost or out-of-bounds.
                    let mp = if choices.chance(50, 100) {
                        map.data
                            .mileposts
                            .iter()
                            .find(|m| m.city_id.is_none())
                            .map(|m| m.id)
                            .unwrap_or(0)
                    } else {
                        60000
                    };
                    return (Action::PlaceTrain { milepost: mp }, "place_train", false);
                }
                let mp = choose_city_milepost(map, state, pid, choices);
                return (Action::PlaceTrain { milepost: mp }, "place_train", false);
            }

            let pos = player.train_pos.unwrap();
            let hazards = active_hazards(map, state);

            // 2. Pitch hand BEFORE pickup/drop so `!has_acted_this_turn` is actually reachable!
            // When events are enabled and none are active yet, pitch more often to reliably draw
            // event cards (Storm, Flood, Strike, Derailment, RailTax, HeatingFuelShortage);
            // once events are active, focus on moving/delivering under those hazards.
            let pitch_pct = if state.final_round {
                45
            } else if state.config.events_enabled && state.active_events.is_empty() {
                55
            } else {
                15
            };
            if !state.turn_tracker.has_acted_this_turn && choices.chance(pitch_pct, 100) {
                return (Action::PitchHand, "pitch_hand", false);
            }

            // 3. Check immediate delivery or event bonus delivery!
            if let Some(city) = map.city_at(pos) {
                let on_strike = hazards.strike_cities.contains(&city.id);

                // Event bonus delivery (intentionally ALSO try when on_strike to test invariant).
                for ev in &state.active_events {
                    if let EventEffect::HeatingFuelShortage {
                        commodity,
                        target_cities,
                        ..
                    } = &ev.effect
                    {
                        if target_cities.contains(&city.id) {
                            for (slot, c) in player.cargo.iter().enumerate() {
                                if c == commodity || c == "coal" {
                                    return (
                                        Action::DeliverEventBonus {
                                            slot,
                                            event_card_id: ev.card_id,
                                        },
                                        "deliver_event_bonus",
                                        on_strike,
                                    );
                                }
                            }
                        }
                    }
                }

                // Normal demand delivery.
                for (slot, cargo_comm) in player.cargo.iter().enumerate() {
                    for (ci, card) in player.hand.iter().enumerate() {
                        if let Card::Demand { demands, .. } = card {
                            for (di, d) in demands.iter().enumerate() {
                                if d.city_id == city.id && &d.commodity == cargo_comm {
                                    return (
                                        Action::DeliverLoad {
                                            slot,
                                            card_index: ci,
                                            demand_index: di,
                                        },
                                        "deliver_load",
                                        on_strike,
                                    );
                                }
                            }
                        }
                    }
                }

                // Pick up a demanded commodity produced here (prefer one we actually have a card for!).
                if player.cargo.len() < player.train_tier.capacity() && !city.commodities.is_empty()
                {
                    let demanded: Option<String> = city
                        .commodities
                        .iter()
                        .find(|comm| {
                            !player.cargo.contains(*comm)
                                && (player.hand.iter().any(|card| {
                                    matches!(card, Card::Demand { demands, .. } if demands.iter().any(|d| &d.commodity == *comm))
                                }) || state.active_events.iter().any(|ev| {
                                    matches!(
                                        &ev.effect,
                                        EventEffect::HeatingFuelShortage { commodity, .. }
                                            if commodity == *comm || *comm == "coal"
                                    )
                                }))
                        })
                        .cloned();
                    if let Some(comm) = demanded {
                        if choices.chance(92, 100) {
                            return (Action::PickupLoad { commodity: comm }, "pickup_load", false);
                        }
                    } else if choices.chance(30, 100) {
                        let comm =
                            city.commodities[choices.gen_range(city.commodities.len())].clone();
                        return (Action::PickupLoad { commodity: comm }, "pickup_load", false);
                    }
                }

                // Occasionally drop a load (prefer cargo we have no demand for).
                if !player.cargo.is_empty() && choices.chance(15, 100) {
                    let slot = choices.gen_range(player.cargo.len());
                    return (Action::DropLoad { slot }, "drop_load", false);
                }
            }

            // 4. Occasional adversarial Operate probes (exercise validation branches in rules.rs).
            if choices.chance(6, 100) {
                return match choices.gen_range(7) {
                    0 => (Action::MoveTrain { path: vec![pos] }, "move_train", false),
                    1 => (
                        Action::MoveTrain {
                            path: vec![pos, pos.saturating_add(50)],
                        },
                        "move_train",
                        false,
                    ),
                    2 => (
                        Action::PickupLoad {
                            commodity: "unobtanium".into(),
                        },
                        "pickup_load",
                        false,
                    ),
                    3 => (Action::DropLoad { slot: 99 }, "drop_load", false),
                    4 => (
                        Action::DeliverLoad {
                            slot: 0,
                            card_index: 0,
                            demand_index: 0,
                        },
                        "deliver_load",
                        false,
                    ),
                    5 => (
                        Action::DeliverEventBonus {
                            slot: 0,
                            event_card_id: 9999,
                        },
                        "deliver_event_bonus",
                        false,
                    ),
                    _ => (Action::PlaceTrain { milepost: pos }, "place_train", false),
                };
            }

            // 5. Move train toward a cargo destination or demand source city.
            if choices.chance(88, 100) {
                if let Some(path) = choose_move_path(map, state, pid, choices) {
                    return (Action::MoveTrain { path }, "move_train", false);
                }
            }

            // 6. Transition to Build phase (or occasionally EndTurn directly).
            if choices.chance(88, 100) {
                (Action::EndOperatePhase, "end_operate", false)
            } else {
                (Action::EndTurn, "end_turn", false)
            }
        }
    }
}

fn choose_upgrade_target(cur: TrainTier, cargo_len: usize, choices: &mut Choices) -> TrainTier {
    match cur {
        TrainTier::Freight => {
            if choices.chance(55, 100) {
                TrainTier::HeavyFreight
            } else {
                TrainTier::FastFreight
            }
        }
        TrainTier::HeavyFreight => {
            // Deliberately prioritize crossgrading to FastFreight when carrying 3 cargo!
            if cargo_len >= 3 || choices.chance(50, 100) {
                TrainTier::FastFreight
            } else {
                TrainTier::Superfreight
            }
        }
        TrainTier::FastFreight => {
            if choices.chance(40, 100) {
                TrainTier::HeavyFreight
            } else {
                TrainTier::Superfreight
            }
        }
        TrainTier::Superfreight => TrainTier::Freight, // invalid downgrade probe
    }
}

fn mp_dist_sq(map: &MapIndex, a: MilepostId, b: MilepostId) -> u64 {
    let ma = &map.data.mileposts[a as usize];
    let mb = &map.data.mileposts[b as usize];
    let dx = (ma.x - mb.x) as f64;
    let dy = (ma.y - mb.y) as f64;
    ((dx * dx + dy * dy) * 100.0) as u64
}

fn choose_city_milepost(
    map: &MapIndex,
    state: &GameState,
    pid: PlayerId,
    choices: &mut Choices,
) -> MilepostId {
    // Prefer a city already connected to our track (especially one producing a demanded load!).
    let mut owned_cities: BTreeSet<MilepostId> = BTreeSet::new();
    for t in &state.tracks {
        if t.owner == pid {
            if map.city_at(t.a).is_some() {
                owned_cities.insert(t.a);
            }
            if map.city_at(t.b).is_some() {
                owned_cities.insert(t.b);
            }
        }
    }
    if !owned_cities.is_empty() {
        let player = &state.players[pid as usize];
        let mut source_cities: Vec<MilepostId> = owned_cities
            .iter()
            .copied()
            .filter(|&mp| {
                map.city_at(mp).is_some_and(|city| {
                    city.commodities.iter().any(|comm| {
                        player.hand.iter().any(|card| {
                            matches!(card, Card::Demand { demands, .. } if demands.iter().any(|d| &d.commodity == comm))
                        })
                    })
                })
            })
            .collect();
        source_cities.sort_unstable();
        if !source_cities.is_empty() {
            return source_cities[0];
        }
        let list: Vec<MilepostId> = owned_cities.into_iter().collect();
        return list[choices.gen_range(list.len())];
    }
    let idx = choices.gen_range(map.major_city_ids.len());
    map.city(&map.major_city_ids[idx])
        .map(|c| c.center_mp)
        .unwrap_or(0)
}

fn choose_build_edges(
    map: &MapIndex,
    state: &GameState,
    pid: PlayerId,
    choices: &mut Choices,
) -> Option<Vec<(MilepostId, MilepostId)>> {
    let rem_budget = state
        .config
        .build_budget_per_turn()
        .saturating_sub(state.turn_tracker.build_spent);
    let max_spend = rem_budget.min(state.players[pid as usize].cash);
    if max_spend == 0 {
        return None;
    }

    let mut anchors = player_build_anchors(map, state, pid);
    anchors.sort_unstable();
    let anchor_set: BTreeSet<MilepostId> = anchors.iter().copied().collect();
    let owned = player_owned_edges(state, pid);
    let mut hazards = active_hazards(map, state);
    hazards
        .blocked_edges
        .extend(opponent_occupied_edges(state, pid));

    // Score (source, destination) demand pairs by distance from current anchors so
    // players rapidly complete real source -> destination corridors!
    let mut scored_targets: Vec<(u64, MilepostId)> = Vec::new();
    let player = &state.players[pid as usize];
    for comm in &player.cargo {
        for card in &player.hand {
            if let Card::Demand { demands, .. } = card {
                for d in demands {
                    if &d.commodity == comm {
                        if let Some(dst_city) = map.city(&d.city_id) {
                            let dst_connected =
                                dst_city.mileposts.iter().any(|mp| anchor_set.contains(mp));
                            if !dst_connected {
                                let d_anchor = anchors
                                    .iter()
                                    .map(|&a| mp_dist_sq(map, a, dst_city.center_mp))
                                    .min()
                                    .unwrap_or(u64::MAX);
                                scored_targets.push((d_anchor / 4, dst_city.center_mp));
                            }
                        }
                    }
                }
            }
        }
    }
    for card in &player.hand {
        if let Card::Demand { demands, .. } = card {
            for d in demands {
                let Some(dst_city) = map.city(&d.city_id) else {
                    continue;
                };
                let dst_mp = dst_city.center_mp;
                let dst_connected = dst_city.mileposts.iter().any(|mp| anchor_set.contains(mp));
                if let Some(srcs) = map.commodity_sources.get(&d.commodity) {
                    for src_id in srcs {
                        let Some(src_city) = map.city(src_id) else {
                            continue;
                        };
                        let src_mp = src_city.center_mp;
                        let src_connected =
                            src_city.mileposts.iter().any(|mp| anchor_set.contains(mp));
                        if !src_connected {
                            let d_anchor = anchors
                                .iter()
                                .map(|&a| mp_dist_sq(map, a, src_mp))
                                .min()
                                .unwrap_or(u64::MAX);
                            let d_pair = mp_dist_sq(map, src_mp, dst_mp);
                            scored_targets.push((d_anchor.saturating_add(d_pair / 2), src_mp));
                        } else if !dst_connected {
                            let d_anchor = anchors
                                .iter()
                                .map(|&a| mp_dist_sq(map, a, dst_mp))
                                .min()
                                .unwrap_or(u64::MAX);
                            // Prioritize finishing the second leg of an already-connected source!
                            scored_targets.push((d_anchor / 2, dst_mp));
                        }
                    }
                }
            }
        }
    }
    scored_targets.sort_unstable();

    let target = if !scored_targets.is_empty() && choices.chance(85, 100) {
        let top = scored_targets.len().min(3);
        scored_targets[choices.gen_range(top)].1
    } else if !map.data.cities.is_empty() {
        map.data.cities[choices.gen_range(map.data.cities.len())].center_mp
    } else {
        return None;
    };

    let (edges, _) = map.shortest_build_path(
        &anchors,
        target,
        &owned,
        &hazards.blocked_edges,
        &hazards.blocked_nodes,
        |cid| can_enter_city(map, state, pid, cid),
    )?;
    if edges.is_empty() {
        return None;
    }

    let mut affordable = Vec::new();
    let mut spent = 0u32;
    for (a, b) in edges {
        let c = map.build_step_cost(a, b)?;
        if spent + c > max_spend {
            break;
        }
        spent += c;
        affordable.push((a, b));
    }
    if affordable.is_empty() {
        None
    } else {
        Some(affordable)
    }
}

fn choose_move_path(
    map: &MapIndex,
    state: &GameState,
    pid: PlayerId,
    choices: &mut Choices,
) -> Option<Vec<MilepostId>> {
    let p = &state.players[pid as usize];
    let start = p.train_pos?;
    let limit = effective_move_limit(map, state, pid);
    let remaining = limit.saturating_sub(state.turn_tracker.moves_used);
    if remaining == 0 {
        return None;
    }

    let hazards = active_hazards(map, state);
    let owners = edge_owners_map(state);
    let mut paid_mask = 0u8;
    for &opp in &state.turn_tracker.paid_opponents {
        paid_mask |= 1u8 << opp;
    }

    // Collect candidate city targets (demand destinations, cargo destinations, commodity sources).
    let mut targets: Vec<MilepostId> = Vec::new();
    for comm in &p.cargo {
        for card in &p.hand {
            if let Card::Demand { demands, .. } = card {
                for d in demands {
                    if &d.commodity == comm {
                        if let Some(c) = map.city(&d.city_id) {
                            targets.push(c.center_mp);
                        }
                    }
                }
            }
        }
    }
    for card in &p.hand {
        if let Card::Demand { demands, .. } = card {
            for d in demands {
                if let Some(srcs) = map.commodity_sources.get(&d.commodity) {
                    for s in srcs {
                        if let Some(c) = map.city(s) {
                            targets.push(c.center_mp);
                        }
                    }
                }
            }
        }
    }

    for target in targets.into_iter().take(8) {
        if target == start {
            continue;
        }
        if let Some(res) = map.shortest_move_path(
            start,
            target,
            pid,
            &owners,
            &hazards.blocked_edges,
            &hazards.blocked_nodes,
            40,
            paid_mask,
            p.cash,
            state.config.trackage_fee(),
        ) {
            if res.path.len() >= 2 {
                let take = (remaining as usize + 1).min(res.path.len());
                let slice = res.path[..take].to_vec();
                let enters_storm = slice.iter().any(|mp| hazards.half_speed_nodes.contains(mp));
                let eff_limit = if enters_storm {
                    p.train_tier.speed(state.config.mode).div_ceil(2)
                } else {
                    limit
                };
                let eff_rem = eff_limit.saturating_sub(state.turn_tracker.moves_used) as usize;
                let safe_take = (eff_rem + 1).min(slice.len());
                if safe_take >= 2 {
                    return Some(slice[..safe_take].to_vec());
                }
            }
        }
    }

    // Fallback: take a random 1-step legal move along any adjacent owned/opponent track.
    let mut nbs: Vec<MilepostId> = map.adj[start as usize]
        .iter()
        .map(|&(nb, _)| nb)
        .filter(|&nb| {
            let ek = rails_server::engine::map::edge_key(start, nb);
            map.is_same_major_city(start, nb) || owners.contains_key(&ek)
        })
        .collect();
    nbs.sort_unstable();
    if nbs.is_empty() {
        return None;
    }
    let next = nbs[choices.gen_range(nbs.len())];
    Some(vec![start, next])
}
