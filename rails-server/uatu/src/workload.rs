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
use rails_server::engine::ebm::default_map;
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
use uatu::rng::DetRng;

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
        had_seat_before: Option<PlayerId>,
        reconnect_token: Option<String>,
    },
    WsUpdateConfig {
        room: String,
        ws_id: WsId,
        sender_slot: Option<PlayerId>,
        config: GameConfig,
    },
    WsAddBot {
        room: String,
        ws_id: WsId,
        sender_slot: Option<PlayerId>,
    },
    WsRemoveBot {
        room: String,
        ws_id: WsId,
        sender_slot: Option<PlayerId>,
        target_slot: PlayerId,
    },
    WsStartGame {
        room: String,
        ws_id: WsId,
        sender_slot: Option<PlayerId>,
    },
    WsGameAction {
        room: String,
        ws_id: WsId,
        sender_slot: Option<PlayerId>,
        action_tag: &'static str,
        /// True if `turn_tracker.can_undo` was true for this player before sending `Action::Undo`.
        advertised_undo: bool,
        /// True if the player's train was at a strike city before sending `DeliverEventBonus`.
        on_strike_city: bool,
    },
    WsDraft {
        room: String,
        ws_id: WsId,
        sender_slot: Option<PlayerId>,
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
        closed_slot: Option<PlayerId>,
    },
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
        rng: &mut DetRng,
        now_ms: i64,
    ) -> (GuestOp, OpMeta) {
        self.seq += 1;
        let op_seed = rng.next_u64() ^ (now_ms as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);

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
        if room_codes.len() < 2 && rng.chance(12, 100) {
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

        // 3% room-code collision test: reuse the exact rng_seed of an existing active room.
        if !self.created_room_seeds.is_empty() && rng.chance(3, 100) {
            let entries: Vec<(&String, &u64)> = self.created_room_seeds.iter().collect();
            let (_, &colliding_seed) = entries[rng.gen_range(entries.len())];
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

        // 4% HTTP probes (health, OPTIONS, invalid room codes, 404, GET lobby).
        if rng.chance(4, 100) {
            return self.make_http_probe(&room_codes, rng, op_seed);
        }

        // Pick a room to interact with.
        let room = room_codes[rng.gen_range(room_codes.len())].clone();
        let sim_room = &backend.rooms[&room];
        let open_sockets: Vec<WsId> = sim_room
            .sockets
            .iter()
            .filter(|(_, s)| !s.closing)
            .map(|(&id, _)| id)
            .collect();

        // If no open sockets in this room, connect one first.
        if open_sockets.is_empty() || (open_sockets.len() < 4 && rng.chance(14, 100)) {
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

        // 5% close an open socket (tests disconnect/reconnect + lobby connected flag).
        if open_sockets.len() >= 2 && rng.chance(5, 100) {
            let ws_id = open_sockets[rng.gen_range(open_sockets.len())];
            let closed_slot = sim_room.sockets[&ws_id].attachment().slot;
            return (
                GuestOp::WsClose {
                    room: room.clone(),
                    ws_id,
                    rng_seed: op_seed,
                },
                OpMeta::WsClose {
                    room,
                    ws_id,
                    closed_slot,
                },
            );
        }

        let doc = sim_room.parsed_doc();
        let ws_id = open_sockets[rng.gen_range(open_sockets.len())];
        let sender_slot = sim_room.sockets[&ws_id].attachment().slot;

        // 3% Ping or Malformed message.
        let misc = rng.gen_range(100);
        if misc < 2 {
            return (
                GuestOp::WsMessage {
                    room: room.clone(),
                    ws_id,
                    text: serde_json::to_string(&ClientMsg::Ping).expect("serialize ping"),
                    rng_seed: op_seed,
                },
                OpMeta::WsPing { room, ws_id },
            );
        }
        if misc < 4 {
            let bad = match rng.gen_range(3) {
                0 => "{not valid json".to_string(),
                1 => r#"{"type":"nonexistent_msg"}"#.to_string(),
                _ => r#"{"type":"game_action","action":{"type":"bogus"}}"#.to_string(),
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
                self.next_in_game_op(&room, d, sim_room, &open_sockets, rng, op_seed)
            }
            opt_doc => self.next_lobby_op(
                &room,
                opt_doc.as_ref(),
                ws_id,
                sender_slot,
                &open_sockets,
                sim_room,
                rng,
                op_seed,
            ),
        }
    }

    fn make_http_probe(
        &self,
        room_codes: &[String],
        rng: &mut DetRng,
        op_seed: u64,
    ) -> (GuestOp, OpMeta) {
        match rng.gen_range(6) {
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
                    method: "GET".to_string(),
                    path: "/api/rooms/x".to_string(),
                    query: None,
                    rng_seed: op_seed,
                },
                OpMeta::HttpProbe { kind: "short_code" },
            ),
            3 => (
                GuestOp::Http {
                    method: "GET".to_string(),
                    path: "/api/rooms/BAD!CODE".to_string(),
                    query: None,
                    rng_seed: op_seed,
                },
                OpMeta::HttpProbe { kind: "bad_chars" },
            ),
            4 => (
                GuestOp::Http {
                    method: "GET".to_string(),
                    path: "/unknown/route".to_string(),
                    query: None,
                    rng_seed: op_seed,
                },
                OpMeta::HttpProbe { kind: "not_found" },
            ),
            _ => {
                let room = room_codes[rng.gen_range(room_codes.len())].clone();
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
        rng: &mut DetRng,
        op_seed: u64,
    ) -> (GuestOp, OpMeta) {
        let seat_count = doc.map_or(0, |d| d.seats.len());
        let has_bots = doc.is_some_and(|d| d.seats.iter().any(|s| s.is_bot));

        // If this socket hasn't joined yet, usually join (but 20% of the time let an
        // unjoined socket probe lobby mutation endpoints to test authorization!).
        if sender_slot.is_none() && rng.chance(78, 100) {
            return self.make_join_msg(room, ws_id, None, rng, op_seed);
        }

        let roll = rng.gen_range(100);
        if seat_count < 2 && roll < 45 {
            // Prioritize getting players/bots into the lobby so games start quickly.
            if rng.chance(55, 100) {
                // Pick an unjoined socket if one exists, otherwise send Join on ws_id
                // (testing duplicate Join behavior too!).
                let unjoined = open_sockets
                    .iter()
                    .copied()
                    .find(|id| sim_room.sockets[id].attachment().slot.is_none());
                let target_ws = unjoined.unwrap_or(ws_id);
                let had = sim_room.sockets[&target_ws].attachment().slot;
                return self.make_join_msg(room, target_ws, had, rng, op_seed);
            }
            return (
                GuestOp::WsMessage {
                    room: room.to_string(),
                    ws_id,
                    text: serde_json::to_string(&ClientMsg::AddBot {
                        name: if rng.chance(40, 100) {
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
                    sender_slot,
                },
            );
        }

        if roll < 14 {
            // Join (may be duplicate join on already-seated socket or token reconnect!).
            return self.make_join_msg(room, ws_id, sender_slot, rng, op_seed);
        }
        if roll < 30 {
            // UpdateConfig (standard, fast, events, and occasional adversarial values).
            let config = self.make_config(rng);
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
                    sender_slot,
                    config,
                },
            );
        }
        if roll < 48 {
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
                    sender_slot,
                },
            );
        }
        if roll < 64 && (has_bots || rng.chance(25, 100)) {
            let target_slot = doc
                .and_then(|d| {
                    // Prefer removing a bot that sits before a human seat to expose slot-shift bugs!
                    let bots: Vec<PlayerId> = d
                        .seats
                        .iter()
                        .filter(|s| s.is_bot)
                        .map(|s| s.slot)
                        .collect();
                    if !bots.is_empty() && rng.chance(80, 100) {
                        Some(bots[rng.gen_range(bots.len())])
                    } else if !d.seats.is_empty() {
                        Some(d.seats[rng.gen_range(d.seats.len())].slot)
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
                    sender_slot,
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
                sender_slot,
            },
        )
    }

    fn make_join_msg(
        &self,
        room: &str,
        ws_id: WsId,
        had_seat_before: Option<PlayerId>,
        rng: &mut DetRng,
        op_seed: u64,
    ) -> (GuestOp, OpMeta) {
        let name = PLAYER_NAMES[rng.gen_range(PLAYER_NAMES.len())].to_string();
        let color = if rng.chance(30, 100) {
            Some(
                rails_server::engine::state::PLAYER_COLORS
                    [rng.gen_range(rails_server::engine::state::PLAYER_COLORS.len())]
                .to_string(),
            )
        } else {
            None
        };

        let reconnect_token = if let Some(tokens) = self.saved_tokens.get(room) {
            if !tokens.is_empty() && rng.chance(35, 100) {
                let list: Vec<&String> = tokens.keys().collect();
                Some(list[rng.gen_range(list.len())].clone())
            } else if rng.chance(10, 100) {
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
                had_seat_before,
                reconnect_token,
            },
        )
    }

    fn make_config(&self, rng: &mut DetRng) -> GameConfig {
        let mode = if rng.chance(50, 100) {
            GameMode::Fast
        } else {
            GameMode::Standard
        };
        let events_enabled = rng.chance(60, 100);
        // 15% adversarial config values (victory_cash=0, victory_major_cities=0 or 99).
        let (victory_cash, victory_major_cities) = match rng.gen_range(20) {
            0 => (0, 5),
            1 => (250, 0),
            2 => (250, 99),
            3 => (30, 1),
            _ => (250, 5),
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
        rng: &mut DetRng,
        op_seed: u64,
    ) -> (GuestOp, OpMeta) {
        let game = doc.game.as_ref().expect("game is Some");
        let cur_pid = game.current_player;

        // Find a socket holding the current player's seat, if any.
        let cur_ws = open_sockets
            .iter()
            .copied()
            .find(|id| sim_room.sockets[id].attachment().slot == Some(cur_pid));

        // 10% non-action in-game traffic: spectator Join, token reconnect, Draft, post-start lobby mutation.
        let side_roll = rng.gen_range(100);
        if side_roll < 4 {
            let ws_id = open_sockets[rng.gen_range(open_sockets.len())];
            let had = sim_room.sockets[&ws_id].attachment().slot;
            return self.make_join_msg(room, ws_id, had, rng, op_seed);
        }
        if side_roll < 7 {
            let ws_id = cur_ws.unwrap_or_else(|| open_sockets[rng.gen_range(open_sockets.len())]);
            let sender_slot = sim_room.sockets[&ws_id].attachment().slot;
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
                    sender_slot,
                },
            );
        }
        if side_roll < 10 {
            // Try post-start UpdateConfig / AddBot / RemoveBot / StartGame (must be rejected/no-op).
            let ws_id = open_sockets[rng.gen_range(open_sockets.len())];
            let sender_slot = sim_room.sockets[&ws_id].attachment().slot;
            match rng.gen_range(4) {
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
                            sender_slot,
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
                            sender_slot,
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
                            sender_slot,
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
                            sender_slot,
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
                        .find(|id| sim_room.sockets[id].attachment().slot.is_none());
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
                                had_seat_before: None,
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

        // 8% send an action from a wrong player or spectator socket (must be rejected!).
        let ws_id = match cur_ws {
            Some(ws) if !rng.chance(8, 100) => ws,
            _ => open_sockets[rng.gen_range(open_sockets.len())],
        };
        let sender_slot = sim_room.sockets[&ws_id].attachment().slot;

        let map = default_map();
        let (action, action_tag, advertised_undo, on_strike_city) =
            choose_game_action(map, game, sender_slot.unwrap_or(cur_pid), rng);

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
                sender_slot,
                action_tag,
                advertised_undo,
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
    rng: &mut DetRng,
) -> (Action, &'static str, bool, bool) {
    let is_current = state.current_player == pid;
    let Some(player) = state.players.get(pid as usize) else {
        return (Action::EndTurn, "end_turn", false, false);
    };

    // If `can_undo` is advertised, test `Undo` 20% of the time!
    if is_current && state.turn_tracker.can_undo && rng.chance(20, 100) {
        return (Action::Undo, "undo", true, false);
    }

    // 5% test Borrow across all phases (valid & invalid amounts, even in TrimHand/InitialBuild!).
    if rng.chance(5, 100) {
        let amount = match rng.gen_range(5) {
            0 => 0,
            1 => 25,
            2 => 5,
            3 => 15,
            _ => 20,
        };
        return (Action::Borrow { amount }, "borrow", false, false);
    }

    // 3% test Undo when can_undo is false (must be rejected cleanly).
    if rng.chance(3, 100) {
        return (Action::Undo, "undo", false, false);
    }

    match state.phase {
        TurnPhase::Finished => (Action::EndTurn, "end_turn", false, false),
        TurnPhase::TrimHand => {
            let hand_len = player.hand.len();
            let to_drop = hand_len.saturating_sub(3);
            if rng.chance(15, 100) {
                // Adversarial discard indices (duplicate or out-of-bounds).
                let bad = match rng.gen_range(3) {
                    0 => vec![0, 0],
                    1 => vec![99],
                    _ => vec![],
                };
                return (
                    Action::DiscardInitialCards { indices: bad },
                    "discard_initial",
                    false,
                    false,
                );
            }
            let indices: Vec<usize> = (0..to_drop).collect();
            (
                Action::DiscardInitialCards { indices },
                "discard_initial",
                false,
                false,
            )
        }
        TurnPhase::InitialBuild | TurnPhase::Build => {
            // Test train upgrades & crossgrades (including HeavyFreight -> FastFreight while carrying 3 cargo!).
            if rng.chance(20, 100) {
                let target_tier = choose_upgrade_target(player.train_tier, player.cargo.len(), rng);
                return (
                    Action::UpgradeTrain { target_tier },
                    "upgrade_train",
                    false,
                    false,
                );
            }

            // Try building legal track toward a city or demand.
            if rng.chance(68, 100) {
                if let Some(edges) = choose_build_edges(map, state, pid, rng) {
                    return (Action::BuildTrack { edges }, "build_track", false, false);
                }
            }

            // 5% adversarial BuildTrack (empty, self-loop, out-of-bounds).
            if rng.chance(10, 100) {
                let bad = match rng.gen_range(3) {
                    0 => vec![],
                    1 => vec![(0, 0)],
                    _ => vec![(60000, 60001)],
                };
                return (
                    Action::BuildTrack { edges: bad },
                    "build_track",
                    false,
                    false,
                );
            }

            (Action::EndTurn, "end_turn", false, false)
        }
        TurnPhase::Operate => {
            // 1. Place train if not placed.
            if player.train_pos.is_none() {
                if rng.chance(10, 100) {
                    // Adversarial placement: non-city milepost or out-of-bounds.
                    let mp = if rng.chance(50, 100) {
                        map.data
                            .mileposts
                            .iter()
                            .find(|m| m.city_id.is_none())
                            .map(|m| m.id)
                            .unwrap_or(0)
                    } else {
                        60000
                    };
                    return (
                        Action::PlaceTrain { milepost: mp },
                        "place_train",
                        false,
                        false,
                    );
                }
                let mp = choose_city_milepost(map, state, pid, rng);
                return (
                    Action::PlaceTrain { milepost: mp },
                    "place_train",
                    false,
                    false,
                );
            }

            let pos = player.train_pos.unwrap();
            let hazards = active_hazards(map, state);

            // 2. Check immediate delivery or event bonus delivery!
            if let Some(city) = map.city_at(pos) {
                let on_strike = hazards.strike_cities.contains(&city.id);

                // Event bonus delivery (intentionally ALSO try when on_strike to test bug!).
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
                                        false,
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
                                        false,
                                        on_strike,
                                    );
                                }
                            }
                        }
                    }
                }

                // Pick up a commodity produced here if we have room.
                if player.cargo.len() < player.train_tier.capacity()
                    && !city.commodities.is_empty()
                    && rng.chance(70, 100)
                {
                    let comm = city.commodities[rng.gen_range(city.commodities.len())].clone();
                    return (
                        Action::PickupLoad { commodity: comm },
                        "pickup_load",
                        false,
                        false,
                    );
                }

                // Occasionally drop a load.
                if !player.cargo.is_empty() && rng.chance(15, 100) {
                    let slot = rng.gen_range(player.cargo.len());
                    return (Action::DropLoad { slot }, "drop_load", false, false);
                }
            }

            // 3. Pitch hand occasionally.
            if !state.turn_tracker.has_acted_this_turn && rng.chance(12, 100) {
                return (Action::PitchHand, "pitch_hand", false, false);
            }

            // 4. Try moving train along built track.
            if rng.chance(60, 100) {
                if let Some(path) = choose_move_path(map, state, pid, rng) {
                    return (Action::MoveTrain { path }, "move_train", false, false);
                }
            }

            // 5. Transition to Build phase (or occasionally EndTurn directly).
            if rng.chance(85, 100) {
                (Action::EndOperatePhase, "end_operate", false, false)
            } else {
                (Action::EndTurn, "end_turn", false, false)
            }
        }
    }
}

fn choose_upgrade_target(cur: TrainTier, cargo_len: usize, rng: &mut DetRng) -> TrainTier {
    match cur {
        TrainTier::Freight => {
            if rng.chance(55, 100) {
                TrainTier::HeavyFreight
            } else {
                TrainTier::FastFreight
            }
        }
        TrainTier::HeavyFreight => {
            // Deliberately prioritize crossgrading to FastFreight when carrying 3 cargo!
            if cargo_len >= 3 || rng.chance(50, 100) {
                TrainTier::FastFreight
            } else {
                TrainTier::Superfreight
            }
        }
        TrainTier::FastFreight => {
            if rng.chance(40, 100) {
                TrainTier::HeavyFreight
            } else {
                TrainTier::Superfreight
            }
        }
        TrainTier::Superfreight => TrainTier::Freight, // invalid downgrade probe
    }
}

fn choose_city_milepost(
    map: &MapIndex,
    state: &GameState,
    pid: PlayerId,
    rng: &mut DetRng,
) -> MilepostId {
    // Prefer a city already connected to our track so we can immediately move/pick up.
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
        let list: Vec<MilepostId> = owned_cities.into_iter().collect();
        return list[rng.gen_range(list.len())];
    }
    let idx = rng.gen_range(map.major_city_ids.len());
    map.city(&map.major_city_ids[idx])
        .map(|c| c.center_mp)
        .unwrap_or(0)
}

fn choose_build_edges(
    map: &MapIndex,
    state: &GameState,
    pid: PlayerId,
    rng: &mut DetRng,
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
    let owned = player_owned_edges(state, pid);
    let mut hazards = active_hazards(map, state);
    hazards
        .blocked_edges
        .extend(opponent_occupied_edges(state, pid));

    // Candidate targets: cities from our demand hand + nearby cities.
    let mut targets: Vec<MilepostId> = Vec::new();
    for card in &state.players[pid as usize].hand {
        if let Card::Demand { demands, .. } = card {
            for d in demands {
                if let Some(c) = map.city(&d.city_id) {
                    targets.push(c.center_mp);
                }
                if let Some(srcs) = map.commodity_sources.get(&d.commodity) {
                    if let Some(first_src) = srcs.first() {
                        if let Some(sc) = map.city(first_src) {
                            targets.push(sc.center_mp);
                        }
                    }
                }
            }
        }
    }
    if !map.data.cities.is_empty() {
        targets.push(map.data.cities[rng.gen_range(map.data.cities.len())].center_mp);
    }
    if targets.is_empty() {
        return None;
    }

    let target = targets[rng.gen_range(targets.len())];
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
    rng: &mut DetRng,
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
    let next = nbs[rng.gen_range(nbs.len())];
    Some(vec![start, next])
}
