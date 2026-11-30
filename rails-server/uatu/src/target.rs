//! `rails-server` target adapter for `uatu`.
//!
//! Drives `rails-server`'s Worker HTTP router, Durable Object room handler,
//! hibernatable WebSockets, and Empire Builder rules/AI engine inside `uatu`'s
//! deterministic multi-VM Wasm cluster, checking room, protocol, and game-rule
//! invariants on every state transition.

use crate::protocol::GuestOp;
use crate::protocol::GuestResult;
use crate::protocol::HostReq;
use crate::protocol::HostResp;
use crate::services::FaultConfig;
use crate::services::SimBackend;
use crate::workload::OpMeta;
use crate::workload::RailsClientModel;
use rails_server::engine::ebm::default_map;
use rails_server::engine::map::Card;
use rails_server::engine::protocol::ServerMsg;
use rails_server::engine::rules::connected_major_cities_count;
use rails_server::engine::rules::verify_invariants;
use rails_server::engine::state::GameMode;
use rails_server::engine::state::TurnPhase;
use rails_server::room::RoomDoc;
use std::collections::BTreeSet;
use uatu::properties::PropertyLedger;
use uatu::rng::DetRng;
use uatu::target::ReqHandled;
use uatu::target::Target;

/// Per-worker metadata tracked alongside each `rails-server` Worker VM.
/// Pre-operation fields are snapshotted at `DoBegin -> GateAcquired` (the
/// exact Durable Object serialization point) so concurrent workers on the same
/// room do not produce stale pre-state observations.
#[derive(Debug, Clone)]
pub struct WorkerOpMeta {
    pub op: OpMeta,
    pub rng_seed: u64,
    pub had_do_error: bool,
    pub pre_seats_len: Option<usize>,
    pub pre_game_started: bool,
    pub pre_phase: Option<TurnPhase>,
    pub pre_final_round: bool,
    pub pre_is_last_in_round: bool,
    pub pre_sender_slot: Option<rails_server::engine::map::PlayerId>,
    pub pre_can_undo_for_sender: bool,
}

/// Pluggable [`Target`] implementation for testing `rails-server` under
/// Cloudflare Workers / Durable Object fault models.
#[derive(Debug, Clone)]
pub struct RailsServerTarget {
    pub faults: FaultConfig,
    pub backend: SimBackend,
    pub client: RailsClientModel,
}

impl RailsServerTarget {
    pub fn new(faults: FaultConfig) -> Self {
        Self {
            faults,
            backend: SimBackend::default(),
            client: RailsClientModel::default(),
        }
    }
}

impl Default for RailsServerTarget {
    fn default() -> Self {
        Self::new(FaultConfig::default())
    }
}

impl Target for RailsServerTarget {
    type OpMeta = WorkerOpMeta;

    fn next_op(&mut self, rng: &mut DetRng, now_ms: i64) -> (Vec<u8>, Self::OpMeta, String) {
        let (op, meta) = self.client.next_op(&self.backend, rng, now_ms);
        let rng_seed = match &op {
            GuestOp::Http { rng_seed, .. }
            | GuestOp::WsMessage { rng_seed, .. }
            | GuestOp::WsClose { rng_seed, .. } => *rng_seed,
        };

        if let OpMeta::WsClose {
            ref room, ws_id, ..
        } = meta
        {
            self.backend.mark_ws_closing(room, ws_id);
        }

        let label = meta_label(&meta);
        let bytes = serde_json::to_vec(&op).expect("serialize GuestOp");
        (
            bytes,
            WorkerOpMeta {
                op: meta,
                rng_seed,
                had_do_error: false,
                pre_seats_len: None,
                pre_game_started: false,
                pre_phase: None,
                pre_final_round: false,
                pre_is_last_in_round: false,
                pre_sender_slot: None,
                pre_can_undo_for_sender: false,
            },
            label,
        )
    }

    fn on_spawn_active(&mut self, active_metas: &[&Self::OpMeta], ledger: &mut PropertyLedger) {
        let active_closes: BTreeSet<(&str, u64)> = active_metas
            .iter()
            .filter_map(|m| match &m.op {
                OpMeta::WsClose { room, ws_id, .. } => Some((room.as_str(), *ws_id)),
                _ => None,
            })
            .collect();
        let orphaned: Vec<(String, u64)> = self
            .backend
            .rooms
            .iter()
            .flat_map(|(code, r)| {
                r.sockets
                    .iter()
                    .filter(|(&id, s)| s.closing && !active_closes.contains(&(code.as_str(), id)))
                    .map(move |(&id, _)| (code.clone(), id))
            })
            .collect();
        for (room, ws_id) in orphaned {
            self.backend.finalize_ws_close(&room, ws_id);
            self.client.socket_tokens.remove(&ws_id);
        }

        let distinct_rooms: BTreeSet<&str> =
            active_metas.iter().filter_map(|m| op_room(&m.op)).collect();
        if distinct_rooms.len() >= 2 {
            ledger.sometimes("multi_room_concurrent", true);
        }
        if active_metas.len() >= 2 {
            ledger.sometimes("concurrent_workers_active", true);
        }
    }

    fn handle_req(
        &mut self,
        worker_id: u64,
        meta: &mut Self::OpMeta,
        req_bytes: &[u8],
        active_worker_ids: &[u64],
        rng: &mut DetRng,
        _now_ms: i64,
        step: u64,
        ledger: &mut PropertyLedger,
    ) -> ReqHandled {
        let req: HostReq = serde_json::from_slice(req_bytes).expect("valid HostReq json");
        let req_tag = host_req_tag(&req);
        if let OpMeta::WsClose { room, ws_id, .. } = &meta.op {
            self.backend.bind_closing_worker(room, *ws_id, worker_id);
        }
        let is_mutating = matches!(
            req,
            HostReq::StoragePut { .. } | HostReq::SetAttachment { .. } | HostReq::EndGate { .. }
        );

        let resp = self
            .backend
            .execute(worker_id, active_worker_ids, &req, &self.faults, rng);

        // Snapshot room state at the exact DO serialization point (`DoBegin -> GateAcquired`).
        if let (HostReq::BeginGate { room }, HostResp::GateAcquired) = (&req, &resp) {
            if let Some(sim_room) = self.backend.rooms.get(room) {
                if let Some(doc) = sim_room.parsed_doc() {
                    meta.pre_seats_len = Some(doc.seats.len());
                    meta.pre_game_started = doc.game.is_some();
                    if let Some(ws_id) = op_ws_id(&meta.op) {
                        meta.pre_sender_slot = sim_room
                            .sockets
                            .get(&ws_id)
                            .and_then(|s| s.attachment().resolve_slot(&doc));
                    }
                    if let Some(g) = &doc.game {
                        let n = g.players.len() as u8;
                        meta.pre_phase = Some(g.phase);
                        meta.pre_final_round = g.final_round;
                        meta.pre_is_last_in_round =
                            n > 0 && ((g.current_player + 1) % n) == g.first_player;
                        meta.pre_can_undo_for_sender = g.phase != TurnPhase::Finished
                            && meta.pre_sender_slot == Some(g.current_player)
                            && g.turn_tracker.can_undo;
                    }
                }
            }
        }

        // Keep `socket_tokens` in sync when a Join explicitly rebinds a socket to a token.
        if let (
            HostReq::SetAttachment {
                room,
                ws_id,
                attachment_json,
            },
            HostResp::OkUnit,
        ) = (&req, &resp)
        {
            if let OpMeta::WsJoin {
                reconnect_token: Some(_),
                ..
            } = &meta.op
            {
                if let Ok(att) =
                    serde_json::from_str::<rails_server::room::WsAttachment>(attachment_json)
                {
                    if let Some(tok) = att.token {
                        self.client
                            .socket_tokens
                            .insert(*ws_id, (room.clone(), tok));
                    }
                }
            }
        }

        if matches!(resp, HostResp::DoErr(_)) {
            meta.had_do_error = true;
            ledger.sometimes("do_fault_injected", true);
        }

        if let HostReq::SendWs { ref text, .. } = req {
            let parsed = serde_json::from_str::<ServerMsg>(text);
            ledger.always("ws_frame_valid_server_msg", parsed.is_ok(), step, || {
                format!("server sent invalid ServerMsg JSON: {text:?}")
            });
            if let Ok(ServerMsg::StateUpdate { seq, .. }) = parsed {
                if let HostReq::SendWs { ref room, .. } = req {
                    let prev = self.client.max_seq_seen.get(room).copied().unwrap_or(0);
                    ledger.always("seq_monotonic", seq >= prev, step, || {
                        format!("room {room} StateUpdate seq went backwards: {seq} < {prev}")
                    });
                    if seq > prev {
                        self.client.max_seq_seen.insert(room.clone(), seq);
                    }
                }
            }
        }

        let trace_summary = format!("{req_tag} -> {}", host_resp_tag(&resp));
        let resp_bytes = serde_json::to_vec(&resp).expect("serialize HostResp");
        ReqHandled {
            resp_bytes,
            trace_summary,
            check_invariants: is_mutating,
        }
    }

    fn on_complete(
        &mut self,
        _worker_id: u64,
        meta: &Self::OpMeta,
        result_bytes: &[u8],
        step: u64,
        ledger: &mut PropertyLedger,
    ) -> String {
        let res: GuestResult =
            serde_json::from_slice(result_bytes).expect("valid GuestResult json");

        match (&meta.op, res) {
            (OpMeta::CreateRoom { forced_collision }, GuestResult::Http { status, body, .. }) => {
                if status == 200 {
                    ledger.sometimes("room_created_via_http", true);
                    if let Ok(val) = serde_json::from_str::<serde_json::Value>(&body) {
                        if let Some(code) = val["code"].as_str() {
                            let code = code.to_string();
                            if *forced_collision {
                                ledger.sometimes("room_code_collision_tested", true);
                                let was_active = self.client.active_rooms.contains(&code);
                                let now_empty = self
                                    .backend
                                    .rooms
                                    .get(&code)
                                    .and_then(|r| r.parsed_doc())
                                    .is_some_and(|d| d.seats.is_empty() && d.game.is_none());
                                ledger.always(
                                    "room_code_never_clobbered",
                                    !(was_active && now_empty),
                                    step,
                                    || {
                                        format!(
                                            "POST /api/rooms with colliding code {code} wiped an active room!"
                                        )
                                    },
                                );
                            }
                            self.client
                                .created_room_seeds
                                .entry(code)
                                .or_insert(meta.rng_seed);
                        }
                    }
                }
                format!("done create-room(collide={forced_collision}) -> HTTP {status}")
            }
            (OpMeta::GetLobby { room }, GuestResult::Http { status, body, .. }) => {
                if status == 200 {
                    let ok =
                        serde_json::from_str::<rails_server::engine::protocol::RoomLobby>(&body)
                            .is_ok();
                    ledger.always("get_lobby_valid_json", ok, step, || {
                        format!("GET /api/rooms/{room} returned invalid RoomLobby JSON: {body:?}")
                    });
                    if ok {
                        ledger.sometimes("get_lobby_succeeded", true);
                    }
                }
                format!("done get-lobby({room}) -> HTTP {status}")
            }
            (
                OpMeta::ConnectWs { room },
                GuestResult::Http {
                    status,
                    websocket,
                    accepted_ws_id,
                    ..
                },
            ) => {
                if status == 101 && websocket {
                    ledger.sometimes("ws_connected", true);
                }
                format!("done connect-ws({room}) -> HTTP {status} ws={accepted_ws_id:?}")
            }
            (OpMeta::HttpProbe { kind }, GuestResult::Http { status, .. }) => {
                let expected_ok = match *kind {
                    "health" => status == 200,
                    "options" => status == 204,
                    "short_code" | "bad_chars" => status == 400,
                    "not_found" => status == 404,
                    _ => true,
                };
                ledger.always("http_probe_expected_status", expected_ok, step, || {
                    format!("HTTP probe {kind} returned unexpected status {status}")
                });
                if expected_ok {
                    ledger.sometimes("http_probe_passed", true);
                }
                format!("done probe({kind}) -> HTTP {status}")
            }
            (
                OpMeta::WsJoin {
                    room,
                    ws_id,
                    had_seat_before: _,
                    reconnect_token,
                },
                GuestResult::WsHandled { ok, .. },
            ) => {
                if ok && !meta.had_do_error {
                    let frames = self.last_frames_for_ws(room, *ws_id);
                    for f in &frames {
                        if let Ok(ServerMsg::Welcome {
                            slot, token, lobby, ..
                        }) = serde_json::from_str::<ServerMsg>(f)
                        {
                            match (slot, token) {
                                (Some(s), Some(tok)) => {
                                    ledger.sometimes("human_joined_room", true);
                                    if reconnect_token.as_deref() == Some(tok.as_str()) {
                                        ledger.sometimes("player_reconnected_by_token", true);
                                    }
                                    self.client.active_rooms.insert(room.clone());
                                    self.client
                                        .saved_tokens
                                        .entry(room.clone())
                                        .or_default()
                                        .insert(tok.clone(), lobby.code.clone());
                                    self.client
                                        .socket_tokens
                                        .insert(*ws_id, (room.clone(), tok));

                                    // Check duplicate join did not allocate a second seat for the same socket.
                                    if let (Some(prev_slot), None, Some(pre_len)) =
                                        (meta.pre_sender_slot, reconnect_token, meta.pre_seats_len)
                                    {
                                        let now_len = self
                                            .backend
                                            .rooms
                                            .get(room)
                                            .and_then(|r| r.parsed_doc())
                                            .map(|d| d.seats.len())
                                            .unwrap_or(0);
                                        ledger.always(
                                            "single_seat_per_socket",
                                            now_len == pre_len && s == prev_slot,
                                            step,
                                            || {
                                                format!(
                                                    "socket ws{ws_id} already held slot {prev_slot} in {room}, but duplicate Join grew seats {pre_len} -> {now_len} (assigned slot {s})"
                                                )
                                            },
                                        );
                                    }
                                }
                                (None, None) => {
                                    ledger.sometimes("spectator_joined_room", true);
                                }
                                _ => {}
                            }
                        }
                    }
                }
                format!("done join({room}, ws{ws_id}) -> ok={ok}")
            }
            (
                OpMeta::WsUpdateConfig {
                    room,
                    ws_id,
                    sender_slot: _,
                    config,
                },
                GuestResult::WsHandled { ok, .. },
            ) => {
                if ok && !meta.had_do_error {
                    let broadcast_lobby = self.last_op_has_lobby_update(room);
                    if meta.pre_sender_slot.is_none() && !meta.pre_game_started {
                        ledger.always(
                            "spectator_cannot_mutate_lobby",
                            !broadcast_lobby,
                            step,
                            || {
                                format!(
                                    "unjoined/spectator socket ws{ws_id} mutated config in room {room}"
                                )
                            },
                        );
                    }
                    if broadcast_lobby {
                        ledger.sometimes("config_updated", true);
                        let valid_cfg = config.victory_cash > 0
                            && (1..=default_map().major_city_ids.len())
                                .contains(&config.victory_major_cities);
                        ledger.always("invalid_config_rejected", valid_cfg, step, || {
                            format!("UpdateConfig accepted invalid config in {room}: {config:?}")
                        });
                    }
                }
                format!("done update-config({room}, ws{ws_id}) -> ok={ok}")
            }
            (
                OpMeta::WsAddBot {
                    room,
                    ws_id,
                    sender_slot: _,
                },
                GuestResult::WsHandled { ok, .. },
            ) => {
                if ok && !meta.had_do_error {
                    let broadcast_lobby = self.last_op_has_lobby_update(room);
                    if meta.pre_sender_slot.is_none() && !meta.pre_game_started {
                        ledger.always(
                            "spectator_cannot_mutate_lobby",
                            !broadcast_lobby,
                            step,
                            || {
                                format!(
                                    "unjoined/spectator socket ws{ws_id} added a bot in room {room}"
                                )
                            },
                        );
                    }
                    if broadcast_lobby {
                        ledger.sometimes("bot_added", true);
                        self.client.active_rooms.insert(room.clone());
                    }
                }
                format!("done add-bot({room}, ws{ws_id}) -> ok={ok}")
            }
            (
                OpMeta::WsRemoveBot {
                    room,
                    ws_id,
                    sender_slot: _,
                    target_slot,
                },
                GuestResult::WsHandled { ok, .. },
            ) => {
                if ok && !meta.had_do_error {
                    let broadcast_lobby = self.last_op_has_lobby_update(room);
                    if meta.pre_sender_slot.is_none() && !meta.pre_game_started {
                        ledger.always(
                            "spectator_cannot_mutate_lobby",
                            !broadcast_lobby,
                            step,
                            || {
                                format!(
                                    "unjoined/spectator socket ws{ws_id} removed bot slot {target_slot} in room {room}"
                                )
                            },
                        );
                    }
                    if broadcast_lobby {
                        ledger.sometimes("bot_removed", true);
                    }
                }
                format!("done remove-bot({room}, slot={target_slot}) -> ok={ok}")
            }
            (
                OpMeta::WsStartGame {
                    room,
                    ws_id,
                    sender_slot: _,
                },
                GuestResult::WsHandled { ok, .. },
            ) => {
                if ok && !meta.had_do_error {
                    let started_now = self.last_op_has_state_update(room);
                    if meta.pre_sender_slot.is_none() && !meta.pre_game_started {
                        ledger.always("spectator_cannot_mutate_lobby", !started_now, step, || {
                            format!(
                                "unjoined/spectator socket ws{ws_id} started game in room {room}"
                            )
                        });
                    }
                    if started_now {
                        ledger.sometimes("game_started", true);
                        self.client.active_rooms.insert(room.clone());
                        if let Some(doc) = self.backend.rooms.get(room).and_then(|r| r.parsed_doc())
                        {
                            if let Some(g) = &doc.game {
                                if g.config.mode == GameMode::Fast {
                                    ledger.sometimes("fast_mode_game_started", true);
                                }
                                if g.config.events_enabled {
                                    ledger.sometimes("events_enabled_game_started", true);
                                }
                            }
                        }
                    }
                }
                format!("done start-game({room}, ws{ws_id}) -> ok={ok}")
            }
            (
                OpMeta::WsGameAction {
                    room,
                    ws_id,
                    sender_slot: _,
                    action_tag,
                    advertised_undo: _,
                    on_strike_city,
                },
                GuestResult::WsHandled { ok, .. },
            ) => {
                if ok && !meta.had_do_error {
                    let succeeded = self.last_op_has_state_update(room);
                    let err_msg = self.last_error_for_ws(room, *ws_id);

                    if meta.pre_can_undo_for_sender && *action_tag == "undo" {
                        ledger.always(
                            "undo_succeeds_when_advertised",
                            succeeded,
                            step,
                            || {
                                format!(
                                    "Action::Undo failed in {room} even though turn_tracker.can_undo was true: {err_msg:?}"
                                )
                            },
                        );
                    }

                    // A reversible action in the current player's turn must enable `can_undo`
                    // even across Durable Object storage round-trips.
                    let is_reversible = matches!(
                        *action_tag,
                        "place_train"
                            | "move_train"
                            | "pickup_load"
                            | "drop_load"
                            | "build_track"
                            | "upgrade_train"
                            | "end_operate"
                    );
                    if succeeded && is_reversible {
                        if let Some(doc) = self.backend.rooms.get(room).and_then(|r| r.parsed_doc())
                        {
                            if let Some(g) = &doc.game {
                                if Some(g.current_player) == meta.pre_sender_slot
                                    && g.phase != TurnPhase::Finished
                                {
                                    ledger.always(
                                        "reversible_action_enables_undo",
                                        g.turn_tracker.can_undo,
                                        step,
                                        || {
                                            format!(
                                                "reversible action {action_tag} succeeded in {room} (turn {}, phase {:?}), but turn_tracker.can_undo is false (undo_checkpoint lost across DO persistence!)",
                                                g.turn_number, g.phase
                                            )
                                        },
                                    );
                                }
                            }
                        }
                    }

                    if succeeded
                        && *action_tag == "pitch_hand"
                        && meta.pre_final_round
                        && meta.pre_is_last_in_round
                    {
                        if let Some(doc) = self.backend.rooms.get(room).and_then(|r| r.parsed_doc())
                        {
                            if let Some(g) = &doc.game {
                                ledger.always(
                                    "final_round_resolves_on_pitch_hand",
                                    !g.final_round || g.phase == TurnPhase::Finished,
                                    step,
                                    || {
                                        format!(
                                            "last player pitched hand in final_round in {room}, but final_round stayed true without resolving winner (phase={:?})",
                                            g.phase
                                        )
                                    },
                                );
                            }
                        }
                    }

                    if *on_strike_city && *action_tag == "deliver_event_bonus" {
                        ledger.always(
                            "no_delivery_on_strike_city",
                            !succeeded,
                            step,
                            || {
                                format!(
                                    "Action::DeliverEventBonus succeeded on a city currently under Strike in {room}!"
                                )
                            },
                        );
                    }

                    if *action_tag == "borrow"
                        && matches!(
                            meta.pre_phase,
                            Some(TurnPhase::InitialBuild | TurnPhase::TrimHand)
                        )
                    {
                        ledger.always("no_borrow_outside_regular_turn", !succeeded, step, || {
                            format!(
                                "Action::Borrow succeeded during {:?} phase in {room}",
                                meta.pre_phase
                            )
                        });
                    }

                    if meta.pre_sender_slot.is_none() {
                        ledger.always("spectator_cannot_act", !succeeded, step, || {
                            format!("spectator ws{ws_id} executed {action_tag} in {room}")
                        });
                    }

                    if succeeded {
                        match *action_tag {
                            "discard_initial" => ledger.sometimes("trim_hand_completed", true),
                            "place_train" => ledger.sometimes("train_placed", true),
                            "move_train" => ledger.sometimes("train_moved", true),
                            "pickup_load" => ledger.sometimes("load_picked_up", true),
                            "drop_load" => ledger.sometimes("load_dropped", true),
                            "deliver_load" => ledger.sometimes("load_delivered", true),
                            "deliver_event_bonus" => {
                                ledger.sometimes("event_bonus_delivered", true)
                            }
                            "pitch_hand" => ledger.sometimes("hand_pitched", true),
                            "build_track" => ledger.sometimes("track_built", true),
                            "upgrade_train" => ledger.sometimes("train_upgraded", true),
                            "borrow" => ledger.sometimes("loan_borrowed", true),
                            "undo" => ledger.sometimes("undo_executed", true),
                            "end_operate" => ledger.sometimes("operate_ended", true),
                            "end_turn" => ledger.sometimes("turn_ended", true),
                            _ => {}
                        }
                    }
                }
                format!("done action({room}, {action_tag}) -> ok={ok}")
            }
            (OpMeta::WsDraft { room, ws_id, .. }, GuestResult::WsHandled { ok, .. }) => {
                if ok && !meta.had_do_error {
                    let sent = self.backend.rooms.get(room).is_some_and(|r| {
                        r.last_op_frames.iter().any(|(_, txt)| {
                            matches!(
                                serde_json::from_str::<ServerMsg>(txt),
                                Ok(ServerMsg::DraftBroadcast { .. })
                            )
                        })
                    });
                    if sent {
                        ledger.sometimes("draft_broadcasted", true);
                    }
                }
                format!("done draft({room}, ws{ws_id}) -> ok={ok}")
            }
            (OpMeta::WsPing { room, ws_id }, GuestResult::WsHandled { ok, .. }) => {
                if ok && !meta.had_do_error {
                    let got_pong = self.last_frames_for_ws(room, *ws_id).iter().any(|txt| {
                        matches!(serde_json::from_str::<ServerMsg>(txt), Ok(ServerMsg::Pong))
                    });
                    ledger.always("ping_returns_pong", got_pong, step, || {
                        format!("Ping on ws{ws_id} in {room} did not return Pong")
                    });
                    if got_pong {
                        ledger.sometimes("ping_pong_succeeded", true);
                    }
                }
                format!("done ping({room}, ws{ws_id}) -> ok={ok}")
            }
            (OpMeta::WsMalformed { room, ws_id }, GuestResult::WsHandled { ok, .. }) => {
                if ok && !meta.had_do_error {
                    let got_err = self.last_error_for_ws(room, *ws_id).is_some();
                    ledger.always("malformed_msg_returns_error", got_err, step, || {
                        format!("Malformed WS message on ws{ws_id} in {room} did not return Error")
                    });
                    if got_err {
                        ledger.sometimes("malformed_msg_rejected", true);
                    }
                }
                format!("done malformed({room}, ws{ws_id}) -> ok={ok}")
            }
            (
                OpMeta::WsClose {
                    room,
                    ws_id,
                    closed_slot: _,
                },
                GuestResult::WsHandled { ok, .. },
            ) => {
                if ok && !meta.had_do_error {
                    ledger.sometimes("ws_closed", true);
                    if let Some(slot) = meta.pre_sender_slot {
                        // Check if any OTHER open socket in the DO still holds `slot`.
                        let other_holds_slot = self.backend.rooms.get(room).is_some_and(|r| {
                            let doc = r.parsed_doc();
                            r.sockets.iter().any(|(&id, s)| {
                                id != *ws_id
                                    && doc.as_ref().map_or(s.attachment().slot, |d| {
                                        s.attachment().resolve_slot(d)
                                    }) == Some(slot)
                            })
                        });
                        if !other_holds_slot {
                            // Inspect LobbyUpdate frames broadcast during handle_ws_close:
                            // the closing human seat must NOT be reported as connected: true!
                            if let Some(sim_room) = self.backend.rooms.get(room) {
                                for (_, txt) in &sim_room.last_op_frames {
                                    if let Ok(ServerMsg::LobbyUpdate { lobby }) =
                                        serde_json::from_str::<ServerMsg>(txt)
                                    {
                                        if let Some(seat) =
                                            lobby.seats.iter().find(|s| s.slot == slot && !s.is_bot)
                                        {
                                            ledger.always(
                                                "closed_socket_not_reported_connected",
                                                !seat.connected,
                                                step,
                                                || {
                                                    format!(
                                                        "handle_ws_close(ws{ws_id}) broadcast LobbyUpdate with closed slot {slot} still marked connected=true"
                                                    )
                                                },
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                self.backend.finalize_ws_close(room, *ws_id);
                self.client.socket_tokens.remove(ws_id);
                format!("done ws-close({room}, ws{ws_id}) -> ok={ok}")
            }
            (op, GuestResult::Error(e)) => format!("error ({}): {e}", meta_label(op)),
            (op, other) => format!("unexpected ({}): {other:?}", meta_label(op)),
        }
    }

    fn op_label(&self, meta: &Self::OpMeta) -> String {
        meta_label(&meta.op)
    }

    fn check_invariants(&self, step: u64, ledger: &mut PropertyLedger) {
        check_rails_server_invariants(&self.backend, &self.client, step, ledger);
    }

    fn record_tick_assertions(&self, ledger: &mut PropertyLedger) {
        ledger.sometimes("do_gate_busy_contended", self.backend.stats.gate_busy > 0);
        ledger.sometimes(
            "do_unknown_outcome_survived",
            self.backend.stats.unknown_outcomes_injected > 0,
        );
        for room in self.backend.rooms.values() {
            if let Some(doc) = room.parsed_doc() {
                if let Some(g) = &doc.game {
                    if g.phase == TurnPhase::Operate {
                        ledger.sometimes("reached_operate_phase", true);
                    }
                    if g.phase == TurnPhase::Build {
                        ledger.sometimes("reached_build_phase", true);
                    }
                    if g.phase == TurnPhase::Finished {
                        ledger.sometimes("game_finished", true);
                    }
                    if !g.active_events.is_empty() {
                        ledger.sometimes("event_triggered", true);
                    }
                    if !g.turn_tracker.paid_opponents.is_empty() {
                        ledger.sometimes("trackage_fee_paid", true);
                    }
                }
            }
        }
    }

    fn state_fingerprint(&self) -> String {
        let mut parts = Vec::new();
        for (code, r) in &self.backend.rooms {
            let doc_part = match r.parsed_doc() {
                Some(d) => match &d.game {
                    Some(g) => format!(
                        "seats={} seq={} turn={} phase={:?} cur={} tracks={}",
                        d.seats.len(),
                        d.seq,
                        g.turn_number,
                        g.phase,
                        g.current_player,
                        g.tracks.len()
                    ),
                    None => format!("seats={} seq={} lobby", d.seats.len(), d.seq),
                },
                None => "empty".to_string(),
            };
            parts.push(format!("{code}[ws={} {doc_part}]", r.sockets.len()));
        }
        format!(
            "rooms={} gets={} puts={} {}",
            self.backend.rooms.len(),
            self.backend.stats.storage_gets,
            self.backend.stats.storage_puts,
            parts.join(" ")
        )
    }
}

impl RailsServerTarget {
    fn last_frames_for_ws(&self, room: &str, ws_id: u64) -> Vec<String> {
        self.backend
            .rooms
            .get(room)
            .map(|r| {
                r.last_op_frames
                    .iter()
                    .filter(|(id, _)| *id == ws_id)
                    .map(|(_, txt)| txt.clone())
                    .collect()
            })
            .unwrap_or_default()
    }

    fn last_error_for_ws(&self, room: &str, ws_id: u64) -> Option<String> {
        self.last_frames_for_ws(room, ws_id).into_iter().find_map(
            |txt| match serde_json::from_str::<ServerMsg>(&txt) {
                Ok(ServerMsg::Error { message }) => Some(message),
                _ => None,
            },
        )
    }

    fn last_op_has_lobby_update(&self, room: &str) -> bool {
        self.backend.rooms.get(room).is_some_and(|r| {
            r.last_op_frames.iter().any(|(_, txt)| {
                matches!(
                    serde_json::from_str::<ServerMsg>(txt),
                    Ok(ServerMsg::LobbyUpdate { .. })
                )
            })
        })
    }

    fn last_op_has_state_update(&self, room: &str) -> bool {
        self.backend.rooms.get(room).is_some_and(|r| {
            r.last_op_frames.iter().any(|(_, txt)| {
                matches!(
                    serde_json::from_str::<ServerMsg>(txt),
                    Ok(ServerMsg::StateUpdate { .. })
                )
            })
        })
    }
}

// ---------------------------------------------------------------------------
// Deep room, WebSocket, and Empire Builder rules invariants
// ---------------------------------------------------------------------------

fn check_rails_server_invariants(
    backend: &SimBackend,
    client: &RailsClientModel,
    step: u64,
    ledger: &mut PropertyLedger,
) {
    let map = default_map();
    let expected_demand_cards = map.data.deck.iter().filter(|c| !c.is_event()).count();

    for (code, sim_room) in &backend.rooms {
        let Some(raw) = sim_room.doc_json.as_deref() else {
            continue;
        };
        let doc: RoomDoc = match serde_json::from_str(raw) {
            Ok(d) => d,
            Err(e) => {
                ledger.always("room_doc_valid_json", false, step, || {
                    format!("room {code} persisted invalid RoomDoc JSON: {e}")
                });
                continue;
            }
        };

        // 1. Seat integrity: <= 6 seats, contiguous 0..N slots, non-empty unique human tokens.
        let mut seat_err: Option<String> = None;
        if doc.seats.len() > 6 {
            seat_err = Some(format!("room {code} has {} seats (> 6)", doc.seats.len()));
        } else {
            let mut seen_tokens = BTreeSet::new();
            for (idx, s) in doc.seats.iter().enumerate() {
                if s.slot as usize != idx {
                    seat_err = Some(format!(
                        "room {code} seat at index {idx} has non-contiguous slot {}",
                        s.slot
                    ));
                    break;
                }
                if !s.is_bot {
                    if s.token.is_empty() {
                        seat_err = Some(format!("room {code} human seat {idx} has empty token"));
                        break;
                    }
                    if !seen_tokens.insert(s.token.as_str()) {
                        seat_err = Some(format!(
                            "room {code} duplicate token across human seats at slot {idx}"
                        ));
                        break;
                    }
                }
            }
        }
        ledger.always(
            "seat_slots_contiguous_and_unique",
            seat_err.is_none(),
            step,
            || seat_err.unwrap_or_default(),
        );

        // 2. Every open WebSocket attachment must resolve to a valid human seat and match its original token!
        for (&ws_id, sock) in &sim_room.sockets {
            if sock.closing {
                continue;
            }
            let att = sock.attachment();
            if att.slot.is_some() || att.token.is_some() {
                let resolved = att.resolve_slot(&doc);
                let seat = resolved.and_then(|slot| doc.seats.get(slot as usize));
                let valid_human = seat.is_some_and(|s| !s.is_bot);
                ledger.always("ws_attachment_valid_human_seat", valid_human, step, || {
                    format!(
                        "room {code} ws{ws_id} attachment {att:?} resolved to {resolved:?}, seats={:?}",
                        doc.seats
                            .iter()
                            .map(|s| (s.slot, &s.name, s.is_bot))
                            .collect::<Vec<_>>()
                    )
                });
                if let (Some(s), Some((tok_room, expected_tok))) =
                    (seat, client.socket_tokens.get(&ws_id))
                {
                    if tok_room == code {
                        ledger.always(
                            "ws_attachment_matches_seat_token",
                            s.token == *expected_tok,
                            step,
                            || {
                                format!(
                                    "room {code} ws{ws_id} resolved to slot {} ({}) whose token no longer matches ws{ws_id}'s Welcome token!",
                                    s.slot, s.name
                                )
                            },
                        );
                    }
                }
            }
        }

        // 3. Game engine & state invariants.
        let Some(ref game) = doc.game else {
            continue;
        };

        let eng_res = verify_invariants(map, game);
        ledger.always("engine_invariants_valid", eng_res.is_ok(), step, || {
            format!(
                "room {code} engine invariant violated: {}",
                eng_res.unwrap_err()
            )
        });

        let seats_match = game.players.len() == doc.seats.len()
            && game
                .players
                .iter()
                .zip(&doc.seats)
                .all(|(p, s)| p.id == s.slot && p.is_bot == s.is_bot);
        ledger.always("game_players_match_seats", seats_match, step, || {
            format!(
                "room {code} game.players does not match doc.seats ({} vs {})",
                game.players.len(),
                doc.seats.len()
            )
        });

        let valid_turn = (game.current_player as usize) < game.players.len()
            && (game.first_player as usize) < game.players.len();
        ledger.always("valid_turn_player", valid_turn, step, || {
            format!(
                "room {code} invalid current_player={} or first_player={} for {} players",
                game.current_player,
                game.first_player,
                game.players.len()
            )
        });

        // Demand card conservation: hands + draw_pile + discard_pile == 120 demand cards.
        let demand_in_hands: usize = game
            .players
            .iter()
            .flat_map(|p| p.hand.iter())
            .filter(|c| matches!(c, Card::Demand { .. }))
            .count();
        let demand_in_draw = game
            .draw_pile
            .iter()
            .filter(|c| matches!(c, Card::Demand { .. }))
            .count();
        let demand_in_discard = game
            .discard_pile
            .iter()
            .filter(|c| matches!(c, Card::Demand { .. }))
            .count();
        let total_demand = demand_in_hands + demand_in_draw + demand_in_discard;
        ledger.always(
            "demand_card_conservation",
            total_demand == expected_demand_cards,
            step,
            || {
                format!(
                    "room {code} demand card conservation violated: hands({demand_in_hands}) + draw({demand_in_draw}) + discard({demand_in_discard}) = {total_demand}, expected {expected_demand_cards}"
                )
            },
        );

        let valid_cfg = game.config.victory_cash > 0
            && (1..=map.major_city_ids.len()).contains(&game.config.victory_major_cities);
        ledger.always("valid_game_config", valid_cfg, step, || {
            format!(
                "room {code} started with invalid config: victory_cash={} victory_major_cities={}",
                game.config.victory_cash, game.config.victory_major_cities
            )
        });

        if matches!(game.phase, TurnPhase::InitialBuild | TurnPhase::TrimHand) {
            ledger.always(
                "no_victory_during_initial_build",
                !game.final_round && game.winner.is_none(),
                step,
                || {
                    format!(
                        "room {code} declared victory during {:?} (final_round={}, winner={:?})",
                        game.phase, game.final_round, game.winner
                    )
                },
            );
        }

        if game.phase == TurnPhase::Finished {
            let winner_ok = game.winner.is_some_and(|w| {
                game.players.get(w as usize).is_some_and(|p| {
                    p.debt == 0
                        && p.cash >= game.config.victory_cash
                        && connected_major_cities_count(map, game, w)
                            >= game.config.victory_major_cities
                })
            });
            ledger.always("winner_qualifies_when_finished", winner_ok, step, || {
                format!(
                    "room {code} finished with unqualified winner {:?} (config={:?})",
                    game.winner, game.config
                )
            });
        }

        if game.phase != TurnPhase::Finished && sim_room.gate_holder.is_none() {
            let stuck_on_bot = game
                .players
                .get(game.current_player as usize)
                .is_some_and(|p| p.is_bot);
            ledger.always("no_stuck_bot_turn", !stuck_on_bot, step, || {
                format!(
                    "room {code} left stuck on bot player {}'s turn ({:?}) after DO op completed!",
                    game.current_player, game.phase
                )
            });
        }

        ledger.always(
            "major_city_exits_bounded",
            game.turn_tracker.major_city_exits <= 2,
            step,
            || {
                format!(
                    "room {code} major_city_exits={} > 2",
                    game.turn_tracker.major_city_exits
                )
            },
        );

        let mut seen_paid = BTreeSet::new();
        let paid_ok = game
            .turn_tracker
            .paid_opponents
            .iter()
            .all(|&o| o != game.current_player && seen_paid.insert(o));
        ledger.always("no_duplicate_paid_opponents", paid_ok, step, || {
            format!(
                "room {code} invalid paid_opponents {:?} for current_player {}",
                game.turn_tracker.paid_opponents, game.current_player
            )
        });

        if let Some(cur) = game.players.get(game.current_player as usize) {
            let max_speed = cur.train_tier.speed(game.config.mode);
            ledger.always(
                "move_speed_not_exceeded",
                game.turn_tracker.moves_used <= max_speed,
                step,
                || {
                    format!(
                        "room {code} moves_used={} > max_speed={max_speed}",
                        game.turn_tracker.moves_used
                    )
                },
            );
        }
    }
}

fn op_ws_id(meta: &OpMeta) -> Option<rails_server::room::WsId> {
    match meta {
        OpMeta::CreateRoom { .. }
        | OpMeta::GetLobby { .. }
        | OpMeta::ConnectWs { .. }
        | OpMeta::HttpProbe { .. } => None,
        OpMeta::WsJoin { ws_id, .. }
        | OpMeta::WsUpdateConfig { ws_id, .. }
        | OpMeta::WsAddBot { ws_id, .. }
        | OpMeta::WsRemoveBot { ws_id, .. }
        | OpMeta::WsStartGame { ws_id, .. }
        | OpMeta::WsGameAction { ws_id, .. }
        | OpMeta::WsDraft { ws_id, .. }
        | OpMeta::WsPing { ws_id, .. }
        | OpMeta::WsMalformed { ws_id, .. }
        | OpMeta::WsClose { ws_id, .. } => Some(*ws_id),
    }
}

fn op_room(meta: &OpMeta) -> Option<&str> {
    match meta {
        OpMeta::CreateRoom { .. } | OpMeta::HttpProbe { .. } => None,
        OpMeta::GetLobby { room }
        | OpMeta::ConnectWs { room }
        | OpMeta::WsJoin { room, .. }
        | OpMeta::WsUpdateConfig { room, .. }
        | OpMeta::WsAddBot { room, .. }
        | OpMeta::WsRemoveBot { room, .. }
        | OpMeta::WsStartGame { room, .. }
        | OpMeta::WsGameAction { room, .. }
        | OpMeta::WsDraft { room, .. }
        | OpMeta::WsPing { room, .. }
        | OpMeta::WsMalformed { room, .. }
        | OpMeta::WsClose { room, .. } => Some(room.as_str()),
    }
}

fn meta_label(meta: &OpMeta) -> String {
    match meta {
        OpMeta::CreateRoom {
            forced_collision: true,
        } => "create-room(collide)".to_string(),
        OpMeta::CreateRoom { .. } => "create-room".to_string(),
        OpMeta::GetLobby { room } => format!("get-lobby({room})"),
        OpMeta::ConnectWs { room } => format!("connect-ws({room})"),
        OpMeta::HttpProbe { kind } => format!("probe({kind})"),
        OpMeta::WsJoin { room, ws_id, .. } => format!("join({room},ws{ws_id})"),
        OpMeta::WsUpdateConfig { room, ws_id, .. } => format!("cfg({room},ws{ws_id})"),
        OpMeta::WsAddBot { room, ws_id, .. } => format!("add-bot({room},ws{ws_id})"),
        OpMeta::WsRemoveBot {
            room, target_slot, ..
        } => format!("rm-bot({room},s{target_slot})"),
        OpMeta::WsStartGame { room, ws_id, .. } => format!("start({room},ws{ws_id})"),
        OpMeta::WsGameAction {
            room, action_tag, ..
        } => format!("act({room},{action_tag})"),
        OpMeta::WsDraft { room, ws_id, .. } => format!("draft({room},ws{ws_id})"),
        OpMeta::WsPing { room, ws_id } => format!("ping({room},ws{ws_id})"),
        OpMeta::WsMalformed { room, ws_id } => format!("bad-msg({room},ws{ws_id})"),
        OpMeta::WsClose { room, ws_id, .. } => format!("close({room},ws{ws_id})"),
    }
}

fn host_req_tag(req: &HostReq) -> &'static str {
    match req {
        HostReq::BeginGate { .. } => "DoBegin",
        HostReq::EndGate { .. } => "DoEnd",
        HostReq::StorageGet { .. } => "DoGet",
        HostReq::StoragePut { .. } => "DoPut",
        HostReq::AcceptWs { .. } => "DoAcceptWs",
        HostReq::ListSockets { .. } => "DoListWs",
        HostReq::SetAttachment { .. } => "DoSetAtt",
        HostReq::SendWs { .. } => "DoSendWs",
    }
}

fn host_resp_tag(resp: &HostResp) -> String {
    match resp {
        HostResp::GateAcquired => "GateOk".to_string(),
        HostResp::GateBusy => "GateBusy".to_string(),
        HostResp::OkUnit => "Ok".to_string(),
        HostResp::JsonOpt(Some(j)) => format!("Json({}B)", j.len()),
        HostResp::JsonOpt(None) => "None".to_string(),
        HostResp::WsId(id) => format!("Ws({id})"),
        HostResp::Sockets(list) => format!("Sockets({})", list.len()),
        HostResp::DoErr(_) => "Err(DO)".to_string(),
    }
}
