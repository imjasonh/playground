//! Regression tests for every bug exposed by the `uatu` deterministic
//! simulation harness across `rails-server`'s room/DO handler and rules engine.

use async_trait::async_trait;
use rails_server::engine::ebm::default_server_map;
use rails_server::engine::map::EventEffect;
use rails_server::engine::protocol::ClientMsg;
use rails_server::engine::protocol::ServerMsg;
use rails_server::engine::rules::apply_action;
use rails_server::engine::rules::new_game;
use rails_server::engine::rules::player_build_anchors;
use rails_server::engine::rules::player_owned_edges;
use rails_server::engine::rules::verify_invariants;
use rails_server::engine::rules::PlayerSpec;
use rails_server::engine::state::Action;
use rails_server::engine::state::ActiveEvent;
use rails_server::engine::state::GameConfig;
use rails_server::engine::state::TrainTier;
use rails_server::engine::state::TurnPhase;
use rails_server::room::handle_worker_http;
use rails_server::room::random_room_code;
use rails_server::room::HttpReply;
use rails_server::room::RoomBackend;
use rails_server::room::RoomDoClient;
use rails_server::room::RoomDoc;
use rails_server::room::RoomHandler;
use rails_server::room::WsAttachment;
use rails_server::room::WsId;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::collections::HashSet;
use std::future::Future;
use std::pin::Pin;
use std::task::Context;
use std::task::Poll;
use std::task::RawWaker;
use std::task::RawWakerVTable;
use std::task::Waker;

/// Minimal single-threaded executor for immediately-ready in-memory async backends.
fn block_on<F: Future>(fut: F) -> F::Output {
    fn noop(_: *const ()) {}
    fn clone_waker(p: *const ()) -> RawWaker {
        RawWaker::new(p, &VTABLE)
    }
    static VTABLE: RawWakerVTable = RawWakerVTable::new(clone_waker, noop, noop, noop);
    // SAFETY: The vtable functions are no-ops and never dereference the null pointer.
    let waker = unsafe { Waker::from_raw(RawWaker::new(std::ptr::null(), &VTABLE)) };
    let mut cx = Context::from_waker(&waker);
    let mut pinned = Pin::from(Box::new(fut));
    match pinned.as_mut().poll(&mut cx) {
        Poll::Ready(v) => v,
        Poll::Pending => panic!("in-memory test backend unexpectedly returned Pending"),
    }
}

#[derive(Default)]
struct MemRoomState {
    doc_json: Option<String>,
    next_ws: WsId,
    sockets: BTreeMap<WsId, String>,
    sent: Vec<(WsId, String)>,
    rng_state: u64,
}

struct MemRoomBackend {
    state: RefCell<MemRoomState>,
}

impl MemRoomBackend {
    fn new(seed: u64) -> Self {
        Self {
            state: RefCell::new(MemRoomState {
                doc_json: None,
                next_ws: 1,
                sockets: BTreeMap::new(),
                sent: Vec::new(),
                rng_state: seed,
            }),
        }
    }

    fn doc(&self) -> RoomDoc {
        let s = self.state.borrow();
        serde_json::from_str(s.doc_json.as_deref().expect("room doc present")).unwrap()
    }

    fn take_sent(&self) -> Vec<(WsId, ServerMsg)> {
        let mut s = self.state.borrow_mut();
        s.sent
            .drain(..)
            .map(|(ws, txt)| (ws, serde_json::from_str(&txt).expect("valid ServerMsg")))
            .collect()
    }

    fn attachment(&self, ws: WsId) -> WsAttachment {
        let s = self.state.borrow();
        serde_json::from_str(s.sockets.get(&ws).expect("socket exists")).unwrap()
    }

    fn set_raw_attachment(&self, ws: WsId, att: &WsAttachment) {
        self.state
            .borrow_mut()
            .sockets
            .insert(ws, serde_json::to_string(att).unwrap());
    }
}

#[async_trait(?Send)]
impl RoomBackend for MemRoomBackend {
    async fn load_doc(&self) -> Result<Option<RoomDoc>, String> {
        let s = self.state.borrow();
        match s.doc_json.as_deref() {
            Some(raw) => serde_json::from_str(raw)
                .map(Some)
                .map_err(|e| e.to_string()),
            None => Ok(None),
        }
    }

    async fn save_doc(&self, doc: &RoomDoc) -> Result<(), String> {
        let raw = serde_json::to_string(doc).map_err(|e| e.to_string())?;
        self.state.borrow_mut().doc_json = Some(raw);
        Ok(())
    }

    async fn accept_ws(&self, initial_attachment: WsAttachment) -> Result<WsId, String> {
        let mut s = self.state.borrow_mut();
        let id = s.next_ws;
        s.next_ws += 1;
        s.sockets
            .insert(id, serde_json::to_string(&initial_attachment).unwrap());
        Ok(id)
    }

    async fn list_sockets(&self) -> Result<Vec<(WsId, WsAttachment)>, String> {
        let s = self.state.borrow();
        Ok(s.sockets
            .iter()
            .map(|(&id, raw)| (id, serde_json::from_str(raw).unwrap()))
            .collect())
    }

    async fn set_attachment(&self, ws: WsId, attachment: WsAttachment) -> Result<(), String> {
        let mut s = self.state.borrow_mut();
        if let Some(entry) = s.sockets.get_mut(&ws) {
            *entry = serde_json::to_string(&attachment).unwrap();
        }
        Ok(())
    }

    async fn send_ws(&self, ws: WsId, text: &str) -> Result<(), String> {
        self.state.borrow_mut().sent.push((ws, text.to_string()));
        Ok(())
    }

    fn random_u64(&self) -> u64 {
        let mut s = self.state.borrow_mut();
        s.rng_state = s
            .rng_state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        s.rng_state
    }
}

fn send_msg(handler: &RoomHandler<'_, MemRoomBackend>, ws: WsId, msg: &ClientMsg) {
    let raw = serde_json::to_string(msg).unwrap();
    block_on(handler.handle_ws_message(ws, &raw)).unwrap();
}

#[test]
fn remove_bot_remaps_shifted_human_websocket_attachments_and_survives_stale_slot() {
    let backend = MemRoomBackend::new(100);
    let handler = RoomHandler::new(&backend);
    block_on(handler.handle_fetch("/init", Some("code=TEST"))).unwrap();

    let ws_alice = block_on(backend.accept_ws(WsAttachment::default())).unwrap();
    let ws_bob = block_on(backend.accept_ws(WsAttachment::default())).unwrap();

    send_msg(
        &handler,
        ws_alice,
        &ClientMsg::Join {
            name: "Alice".into(),
            color: None,
            token: None,
        },
    );
    send_msg(
        &handler,
        ws_alice,
        &ClientMsg::AddBot {
            name: Some("Bot1".into()),
        },
    );
    send_msg(
        &handler,
        ws_bob,
        &ClientMsg::Join {
            name: "Bob".into(),
            color: None,
            token: None,
        },
    );
    let bob_token = backend.doc().seats[2].token.clone();
    assert_eq!(backend.attachment(ws_bob).slot, Some(2));
    backend.take_sent();

    // Remove the bot at slot 1: Bob shifts from slot 2 -> slot 1.
    send_msg(&handler, ws_alice, &ClientMsg::RemoveBot { slot: 1 });
    let doc = backend.doc();
    assert_eq!(doc.seats.len(), 2);
    assert_eq!(doc.seats[1].name, "Bob");
    assert_eq!(doc.seats[1].slot, 1);

    // Bob's attachment must be updated to slot 1 with the same token, and Bob must receive Welcome(slot=1).
    let bob_att = backend.attachment(ws_bob);
    assert_eq!(bob_att.slot, Some(1));
    assert_eq!(bob_att.token.as_deref(), Some(bob_token.as_str()));
    let sent = backend.take_sent();
    assert!(
        sent.iter().any(|(ws, m)| *ws == ws_bob
            && matches!(m, ServerMsg::Welcome { slot: Some(1), token: Some(t), .. } if *t == bob_token)),
        "shifted human must receive updated Welcome with new slot"
    );

    // Even if a mid-op crash left Bob's cached slot stale at Some(2), token resolution
    // still maps Bob to slot 1 and self-heals on the next message!
    backend.set_raw_attachment(
        ws_bob,
        &WsAttachment {
            slot: Some(2),
            token: Some(bob_token.clone()),
        },
    );
    assert_eq!(backend.attachment(ws_bob).resolve_slot(&doc), Some(1));
    send_msg(
        &handler,
        ws_bob,
        &ClientMsg::AddBot {
            name: Some("Bot2".into()),
        },
    );
    assert_eq!(backend.attachment(ws_bob).slot, Some(1));
}

#[test]
fn duplicate_join_on_seated_socket_reuses_seat() {
    let backend = MemRoomBackend::new(200);
    let handler = RoomHandler::new(&backend);
    block_on(handler.handle_fetch("/init", Some("code=DUPE"))).unwrap();

    let ws1 = block_on(backend.accept_ws(WsAttachment::default())).unwrap();
    send_msg(
        &handler,
        ws1,
        &ClientMsg::Join {
            name: "Alice".into(),
            color: None,
            token: None,
        },
    );
    let orig_token = backend.doc().seats[0].token.clone();
    backend.take_sent();

    // Send a second Join without a token on the same socket.
    send_msg(
        &handler,
        ws1,
        &ClientMsg::Join {
            name: "Alice Renamed".into(),
            color: None,
            token: None,
        },
    );
    let doc = backend.doc();
    assert_eq!(
        doc.seats.len(),
        1,
        "duplicate Join must not allocate a second seat"
    );
    assert_eq!(doc.seats[0].token, orig_token);
    assert_eq!(doc.seats[0].name, "Alice Renamed");
}

#[test]
fn spectator_and_unjoined_sockets_cannot_mutate_lobby() {
    let backend = MemRoomBackend::new(300);
    let handler = RoomHandler::new(&backend);
    block_on(handler.handle_fetch("/init", Some("code=AUTH"))).unwrap();

    let ws_unjoined = block_on(backend.accept_ws(WsAttachment::default())).unwrap();
    send_msg(
        &handler,
        ws_unjoined,
        &ClientMsg::AddBot {
            name: Some("SneakyBot".into()),
        },
    );
    send_msg(
        &handler,
        ws_unjoined,
        &ClientMsg::UpdateConfig {
            config: GameConfig::fast(),
        },
    );
    send_msg(&handler, ws_unjoined, &ClientMsg::StartGame);

    let doc = backend.doc();
    assert!(doc.seats.is_empty(), "unjoined socket must not add bots");
    assert_eq!(doc.config, GameConfig::standard());
    assert!(doc.game.is_none());
    let sent = backend.take_sent();
    assert_eq!(sent.len(), 3);
    assert!(sent
        .iter()
        .all(|(ws, m)| *ws == ws_unjoined && matches!(m, ServerMsg::Error { .. })));
}

#[test]
fn create_room_retries_on_code_collision_without_clobbering_active_room() {
    struct MultiRoomClient {
        rooms: RefCell<BTreeMap<String, std::rc::Rc<MemRoomBackend>>>,
        seeds: RefCell<Vec<u64>>,
    }

    #[async_trait(?Send)]
    impl RoomDoClient for MultiRoomClient {
        async fn fetch_do(
            &self,
            room_code: &str,
            _method: &str,
            path: &str,
            query: Option<&str>,
        ) -> Result<HttpReply, String> {
            let backend = {
                let mut rooms = self.rooms.borrow_mut();
                rooms
                    .entry(room_code.to_string())
                    .or_insert_with(|| std::rc::Rc::new(MemRoomBackend::new(1)))
                    .clone()
            };
            let handler = RoomHandler::new(backend.as_ref());
            handler.handle_fetch(path, query).await
        }

        fn random_u64(&self) -> u64 {
            self.seeds.borrow_mut().remove(0)
        }
    }

    let colliding_seed = 0x1234_5678_9abc_def0;
    let fresh_seed = 0xfedc_ba98_7654_3210;
    let colliding_code = random_room_code(colliding_seed);
    let fresh_code = random_room_code(fresh_seed);
    assert_ne!(colliding_code, fresh_code);

    // Pre-populate an active room at `colliding_code` with a seated player.
    let existing = std::rc::Rc::new(MemRoomBackend::new(42));
    let handler = RoomHandler::new(existing.as_ref());
    block_on(handler.handle_fetch("/init", Some(&format!("code={colliding_code}")))).unwrap();
    let ws = block_on(existing.accept_ws(WsAttachment::default())).unwrap();
    send_msg(
        &handler,
        ws,
        &ClientMsg::Join {
            name: "Alice".into(),
            color: None,
            token: None,
        },
    );
    assert_eq!(existing.doc().seats.len(), 1);

    let mut rooms = BTreeMap::new();
    rooms.insert(colliding_code.clone(), existing);
    let client = MultiRoomClient {
        rooms: RefCell::new(rooms),
        seeds: RefCell::new(vec![colliding_seed, fresh_seed]),
    };

    // POST /api/rooms receives `colliding_seed` first, gets 409, retries with `fresh_seed`.
    let reply = block_on(handle_worker_http(&client, "POST", "/api/rooms", None)).unwrap();
    assert_eq!(reply.status, 200);
    let body: serde_json::Value = serde_json::from_str(&reply.body).unwrap();
    assert_eq!(body["code"].as_str(), Some(fresh_code.as_str()));

    // Original room must still have Alice intact.
    let rooms = client.rooms.borrow();
    assert_eq!(rooms[&colliding_code].doc().seats.len(), 1);
    assert_eq!(rooms[&colliding_code].doc().seats[0].name, "Alice");
}

#[test]
fn ws_close_excludes_closing_socket_from_connected_lobby() {
    let backend = MemRoomBackend::new(400);
    let handler = RoomHandler::new(&backend);
    block_on(handler.handle_fetch("/init", Some("code=CLOS"))).unwrap();

    let ws1 = block_on(backend.accept_ws(WsAttachment::default())).unwrap();
    let ws2 = block_on(backend.accept_ws(WsAttachment::default())).unwrap();
    send_msg(
        &handler,
        ws1,
        &ClientMsg::Join {
            name: "Alice".into(),
            color: None,
            token: None,
        },
    );
    send_msg(
        &handler,
        ws2,
        &ClientMsg::Join {
            name: "Bob".into(),
            color: None,
            token: None,
        },
    );
    backend.take_sent();

    // During Cloudflare DO `websocket_close`, `ws1` is STILL in `list_sockets()`.
    block_on(handler.handle_ws_close(ws1)).unwrap();
    let sent = backend.take_sent();
    assert!(
        sent.iter().all(|(ws, _)| *ws != ws1),
        "must not send frames to the closing socket"
    );
    let lobby = sent
        .iter()
        .find_map(|(ws, m)| match m {
            ServerMsg::LobbyUpdate { lobby } if *ws == ws2 => Some(lobby),
            _ => None,
        })
        .expect("remaining peer must receive LobbyUpdate");
    assert!(
        !lobby.seats[0].connected,
        "closing seat 0 must report connected=false"
    );
    assert!(
        lobby.seats[1].connected,
        "open seat 1 must report connected=true"
    );
}

#[test]
fn invalid_game_config_rejected_in_lobby_and_new_game() {
    let map = default_server_map();
    let specs = vec![
        PlayerSpec {
            name: "A".into(),
            color: None,
            is_bot: false,
        },
        PlayerSpec {
            name: "B".into(),
            color: None,
            is_bot: false,
        },
    ];

    for bad in [
        GameConfig {
            victory_cash: 0,
            ..GameConfig::standard()
        },
        GameConfig {
            victory_major_cities: 0,
            ..GameConfig::standard()
        },
        GameConfig {
            victory_major_cities: 99,
            ..GameConfig::standard()
        },
    ] {
        assert!(new_game(map, bad.clone(), &specs, 1).is_err());

        let backend = MemRoomBackend::new(500);
        let handler = RoomHandler::new(&backend);
        block_on(handler.handle_fetch("/init", Some("code=CFGB"))).unwrap();
        let ws = block_on(backend.accept_ws(WsAttachment::default())).unwrap();
        send_msg(
            &handler,
            ws,
            &ClientMsg::Join {
                name: "Alice".into(),
                color: None,
                token: None,
            },
        );
        backend.take_sent();

        send_msg(&handler, ws, &ClientMsg::UpdateConfig { config: bad });
        assert_eq!(backend.doc().config, GameConfig::standard());
        let sent = backend.take_sent();
        assert!(matches!(sent.as_slice(), [(_, ServerMsg::Error { .. })]));
    }
}

#[test]
fn undo_checkpoint_survives_room_storage_round_trip() {
    let backend = MemRoomBackend::new(600);
    let handler = RoomHandler::new(&backend);
    block_on(handler.handle_fetch("/init", Some("code=UNDO"))).unwrap();

    let ws1 = block_on(backend.accept_ws(WsAttachment::default())).unwrap();
    let ws2 = block_on(backend.accept_ws(WsAttachment::default())).unwrap();
    send_msg(
        &handler,
        ws1,
        &ClientMsg::Join {
            name: "Alice".into(),
            color: None,
            token: None,
        },
    );
    send_msg(
        &handler,
        ws2,
        &ClientMsg::Join {
            name: "Bob".into(),
            color: None,
            token: None,
        },
    );
    send_msg(&handler, ws1, &ClientMsg::StartGame);

    let g = backend.doc().game.unwrap();
    let cur_pid = g.current_player;
    let cur_ws = if cur_pid == 0 { ws1 } else { ws2 };
    let initial_cash = g.players[cur_pid as usize].cash;

    // Pick a legal 1-edge track build from Chicago.
    let map = default_server_map();
    let anchors = player_build_anchors(map, &g, cur_pid);
    let owned = player_owned_edges(&g, cur_pid);
    let st_louis = map.city("st_louis").unwrap().center_mp;
    let (edges, _cost) = map
        .shortest_build_path(
            &anchors,
            st_louis,
            &owned,
            &HashSet::new(),
            &HashSet::new(),
            |_| true,
        )
        .unwrap();
    let first_edge = vec![edges[0]];

    send_msg(
        &handler,
        cur_ws,
        &ClientMsg::GameAction {
            action: Action::BuildTrack { edges: first_edge },
        },
    );
    let after_build = backend.doc().game.unwrap();
    assert!(
        after_build.turn_tracker.can_undo,
        "can_undo must remain true after DO storage round-trip"
    );
    assert!(after_build.players[cur_pid as usize].cash < initial_cash);

    // Undo in a subsequent DO message load.
    send_msg(
        &handler,
        cur_ws,
        &ClientMsg::GameAction {
            action: Action::Undo,
        },
    );
    let after_undo = backend.doc().game.unwrap();
    assert_eq!(after_undo.players[cur_pid as usize].cash, initial_cash);
    assert!(after_undo.tracks.is_empty());
}

#[test]
fn borrow_rejected_in_initial_build_and_trim_hand_and_blocks_pitch_hand() {
    let map = default_server_map();
    let specs = vec![
        PlayerSpec {
            name: "A".into(),
            color: None,
            is_bot: false,
        },
        PlayerSpec {
            name: "B".into(),
            color: None,
            is_bot: false,
        },
    ];

    // Fast mode starts in InitialBuild and transitions into TrimHand before Operate.
    let mut fast = new_game(map, GameConfig::fast(), &specs, 1).unwrap();
    assert_eq!(fast.phase, TurnPhase::InitialBuild);
    while fast.phase == TurnPhase::InitialBuild {
        let cur = fast.current_player;
        apply_action(map, &mut fast, cur, Action::EndTurn).unwrap();
    }
    assert_eq!(fast.phase, TurnPhase::TrimHand);
    let p = fast.current_player;
    assert!(apply_action(map, &mut fast, p, Action::Borrow { amount: 10 }).is_err());

    // Standard mode starts in InitialBuild.
    let mut std_game = new_game(map, GameConfig::standard(), &specs, 1).unwrap();
    assert_eq!(std_game.phase, TurnPhase::InitialBuild);
    let p = std_game.current_player;
    assert!(apply_action(map, &mut std_game, p, Action::Borrow { amount: 10 }).is_err());

    // Advance to Operate phase: Borrow succeeds and sets has_acted_this_turn so PitchHand is rejected.
    while std_game.phase == TurnPhase::InitialBuild {
        let cur = std_game.current_player;
        apply_action(map, &mut std_game, cur, Action::EndTurn).unwrap();
    }
    assert_eq!(std_game.phase, TurnPhase::Operate);
    let cur = std_game.current_player;
    apply_action(map, &mut std_game, cur, Action::Borrow { amount: 10 }).unwrap();
    assert!(std_game.turn_tracker.has_acted_this_turn);
    assert!(apply_action(map, &mut std_game, cur, Action::PitchHand).is_err());
}

#[test]
fn victory_not_triggered_during_initial_build() {
    let map = default_server_map();
    let specs = vec![
        PlayerSpec {
            name: "A".into(),
            color: None,
            is_bot: false,
        },
        PlayerSpec {
            name: "B".into(),
            color: None,
            is_bot: false,
        },
    ];
    let cfg = GameConfig {
        victory_cash: 20,
        victory_major_cities: 1,
        ..GameConfig::standard()
    };
    let mut state = new_game(map, cfg, &specs, 1).unwrap();
    assert_eq!(state.phase, TurnPhase::InitialBuild);
    let p0 = state.current_player;

    // Build 1 edge out of a major city so p0 already has >= 1 major city and >= $20M cash.
    let anchors = player_build_anchors(map, &state, p0);
    let st_louis = map.city("st_louis").unwrap().center_mp;
    let (edges, _) = map
        .shortest_build_path(
            &anchors,
            st_louis,
            &HashSet::new(),
            &HashSet::new(),
            &HashSet::new(),
            |_| true,
        )
        .unwrap();
    apply_action(
        map,
        &mut state,
        p0,
        Action::BuildTrack {
            edges: vec![edges[0]],
        },
    )
    .unwrap();
    apply_action(map, &mut state, p0, Action::EndTurn).unwrap();
    assert!(
        !state.final_round && state.winner.is_none(),
        "victory must not trigger during InitialBuild"
    );
}

#[test]
fn crossgrade_heavy_to_fast_rejected_when_carrying_three_loads() {
    let map = default_server_map();
    let specs = vec![
        PlayerSpec {
            name: "A".into(),
            color: None,
            is_bot: false,
        },
        PlayerSpec {
            name: "B".into(),
            color: None,
            is_bot: false,
        },
    ];
    let mut state = new_game(map, GameConfig::standard(), &specs, 1).unwrap();
    let p = state.current_player;
    state.phase = TurnPhase::Build;
    state.players[p as usize].train_tier = TrainTier::HeavyFreight;
    state.players[p as usize].cash = 50;
    state.players[p as usize].cargo = vec!["coal".into(), "steel".into(), "wheat".into()];

    let res = apply_action(
        map,
        &mut state,
        p,
        Action::UpgradeTrain {
            target_tier: TrainTier::FastFreight,
        },
    );
    assert!(
        res.is_err(),
        "cannot shrink capacity below carried cargo count"
    );
    assert_eq!(
        state.players[p as usize].train_tier,
        TrainTier::HeavyFreight
    );
}

#[test]
fn deliver_event_bonus_rejected_on_strike_city() {
    let map = default_server_map();
    let specs = vec![
        PlayerSpec {
            name: "A".into(),
            color: None,
            is_bot: false,
        },
        PlayerSpec {
            name: "B".into(),
            color: None,
            is_bot: false,
        },
    ];
    let mut state = new_game(map, GameConfig::standard(), &specs, 1).unwrap();
    let p = state.current_player;
    let chicago = map.city("chicago").unwrap().center_mp;
    state.phase = TurnPhase::Operate;
    state.players[p as usize].train_pos = Some(chicago);
    state.players[p as usize].cargo = vec!["coal".into()];
    state.active_events.push(ActiveEvent {
        card_id: 900,
        title: "Heating Fuel Shortage".into(),
        description: "Deliver coal".into(),
        effect: EventEffect::HeatingFuelShortage {
            commodity: "coal".into(),
            target_cities: vec!["chicago".into()],
            bonus: 20,
        },
        drawn_by: p,
        expires_after_turn_of: None,
        drawn_this_turn: false,
    });
    state.active_events.push(ActiveEvent {
        card_id: 901,
        title: "Labor Strike".into(),
        description: "No deliveries in Chicago".into(),
        effect: EventEffect::Strike {
            cities: vec!["chicago".into()],
            radius: 2,
        },
        drawn_by: p,
        expires_after_turn_of: Some(p),
        drawn_this_turn: false,
    });

    let res = apply_action(
        map,
        &mut state,
        p,
        Action::DeliverEventBonus {
            slot: 0,
            event_card_id: 900,
        },
    );
    assert!(
        res.is_err(),
        "DeliverEventBonus must be rejected on a city under active Strike"
    );
}

#[test]
fn pitch_hand_by_last_player_resolves_final_round() {
    let map = default_server_map();
    let specs = vec![
        PlayerSpec {
            name: "A".into(),
            color: None,
            is_bot: false,
        },
        PlayerSpec {
            name: "B".into(),
            color: None,
            is_bot: false,
        },
    ];
    let cfg = GameConfig {
        victory_cash: 20,
        victory_major_cities: 1,
        ..GameConfig::standard()
    };
    let mut state = new_game(map, cfg, &specs, 1).unwrap();

    // Advance past InitialBuild into Operate.
    while state.phase == TurnPhase::InitialBuild {
        let cur = state.current_player;
        if state.tracks.is_empty() {
            let anchors = player_build_anchors(map, &state, cur);
            let st_louis = map.city("st_louis").unwrap().center_mp;
            let (edges, _) = map
                .shortest_build_path(
                    &anchors,
                    st_louis,
                    &HashSet::new(),
                    &HashSet::new(),
                    &HashSet::new(),
                    |_| true,
                )
                .unwrap();
            apply_action(
                map,
                &mut state,
                cur,
                Action::BuildTrack {
                    edges: vec![edges[0]],
                },
            )
            .unwrap();
        }
        apply_action(map, &mut state, cur, Action::EndTurn).unwrap();
    }

    // First player qualifies and ends turn, triggering final_round.
    let first = state.first_player;
    assert_eq!(state.current_player, first);
    state.players[first as usize].cash = 100;
    apply_action(map, &mut state, first, Action::EndTurn).unwrap();
    assert!(state.final_round);

    // Last player in the round pitches their hand; final_round must resolve and declare the winner!
    let last = state.current_player;
    assert_ne!(last, first);
    apply_action(map, &mut state, last, Action::PitchHand).unwrap();
    assert_eq!(state.phase, TurnPhase::Finished);
    assert_eq!(state.winner, Some(first));
    verify_invariants(map, &state).unwrap();
}

#[test]
fn http_routes_reject_extra_segments_and_handle_options_on_ws() {
    struct StubDoClient;

    #[async_trait(?Send)]
    impl RoomDoClient for StubDoClient {
        async fn fetch_do(
            &self,
            room_code: &str,
            _method: &str,
            path: &str,
            _query: Option<&str>,
        ) -> Result<HttpReply, String> {
            Ok(HttpReply::ok(format!("{room_code}:{path}")))
        }

        fn random_u64(&self) -> u64 {
            1
        }
    }

    let opt_ws = block_on(handle_worker_http(
        &StubDoClient,
        "OPTIONS",
        "/api/rooms/ABCD/ws",
        None,
    ))
    .unwrap();
    assert_eq!(opt_ws.status, 204);

    let extra = block_on(handle_worker_http(
        &StubDoClient,
        "GET",
        "/api/rooms/ABCD/extra",
        None,
    ))
    .unwrap();
    assert_eq!(extra.status, 404);

    let extra_ws = block_on(handle_worker_http(
        &StubDoClient,
        "GET",
        "/api/rooms/ABCD/extra/ws",
        None,
    ))
    .unwrap();
    assert_eq!(extra_ws.status, 404);

    let valid_lobby = block_on(handle_worker_http(
        &StubDoClient,
        "GET",
        "/api/rooms/abcd",
        None,
    ))
    .unwrap();
    assert_eq!(valid_lobby.status, 200);
    assert_eq!(valid_lobby.body, "ABCD:/api/rooms/abcd");
}

#[test]
fn join_validates_color_and_rejects_mismatched_token_on_seated_socket() {
    let backend = MemRoomBackend::new(777);
    let handler = RoomHandler::new(&backend);
    block_on(handler.handle_fetch("/init", Some("code=CLRT"))).unwrap();

    // Fresh socket with a stale token from a prior room + invalid color still joins
    // cleanly and falls back to a valid palette color.
    let ws1 = block_on(backend.accept_ws(WsAttachment::default())).unwrap();
    send_msg(
        &handler,
        ws1,
        &ClientMsg::Join {
            name: "Alice".into(),
            color: Some("not-a-color".into()),
            token: Some("stale-token-from-old-room".into()),
        },
    );
    let doc = backend.doc();
    assert_eq!(doc.seats.len(), 1);
    assert_eq!(doc.seats[0].name, "Alice");
    assert!(
        rails_server::engine::state::PLAYER_COLORS.contains(&doc.seats[0].color.as_str()),
        "seat color {:?} must be from PLAYER_COLORS",
        doc.seats[0].color
    );
    let _ = backend.take_sent();

    // Already-seated socket sending an unknown token must get Error and NOT rename its seat.
    send_msg(
        &handler,
        ws1,
        &ClientMsg::Join {
            name: "HijackedName".into(),
            color: None,
            token: Some("bogus-token".into()),
        },
    );
    let doc = backend.doc();
    assert_eq!(doc.seats.len(), 1);
    assert_eq!(doc.seats[0].name, "Alice");
    let sent = backend.take_sent();
    assert!(sent
        .iter()
        .any(|(ws, m)| *ws == ws1 && matches!(m, ServerMsg::Error { .. })));
}

#[test]
fn timed_event_drawn_on_deliver_and_pitch_survives_draw_turn_and_expires_after_next_turn() {
    let map = default_server_map();
    let specs = vec![
        PlayerSpec {
            name: "Alice".into(),
            color: None,
            is_bot: false,
        },
        PlayerSpec {
            name: "Bob".into(),
            color: None,
            is_bot: false,
        },
    ];
    let mut cfg = GameConfig::standard();
    cfg.events_enabled = true;
    let mut state = new_game(map, cfg, &specs, 17).unwrap();
    state.phase = TurnPhase::Operate;
    let p0 = state.current_player;
    let p1 = (p0 + 1) % 2;

    // Put a Storm card at the top of draw_pile (popped first on PitchHand).
    let storm_card = map
        .data
        .deck
        .iter()
        .find(|c| {
            matches!(
                c,
                rails_server::engine::map::Card::Event {
                    effect: EventEffect::Storm { .. },
                    ..
                }
            )
        })
        .expect("map has a Storm event")
        .clone();
    let storm_id = storm_card.id();
    state.draw_pile.push(storm_card);

    // PitchHand draws the Storm and immediately ends p0's turn.
    apply_action(map, &mut state, p0, Action::PitchHand).unwrap();
    assert_eq!(state.current_player, p1);
    assert!(
        state
            .active_events
            .iter()
            .any(|e| e.card_id == storm_id && !e.drawn_this_turn),
        "Storm drawn during PitchHand must remain active during p1's turn"
    );

    // After p1 ends their turn, Storm must STILL be active for p0's next turn.
    apply_action(map, &mut state, p1, Action::EndTurn).unwrap();
    assert_eq!(state.current_player, p0);
    assert!(
        state.active_events.iter().any(|e| e.card_id == storm_id),
        "Storm must remain active through p0's next turn"
    );

    // After p0 finishes their next turn, Storm expires!
    apply_action(map, &mut state, p0, Action::EndTurn).unwrap();
    assert_eq!(state.current_player, p1);
    assert!(
        !state.active_events.iter().any(|e| e.card_id == storm_id),
        "Storm must expire at the end of p0's next turn"
    );
    verify_invariants(map, &state).unwrap();
}

#[test]
fn final_round_resolves_when_remaining_players_are_skipped_by_derailment() {
    let map = default_server_map();
    let specs = vec![
        PlayerSpec {
            name: "Alice".into(),
            color: None,
            is_bot: false,
        },
        PlayerSpec {
            name: "Bob".into(),
            color: None,
            is_bot: false,
        },
    ];
    let mut cfg = GameConfig::standard();
    cfg.victory_cash = 50;
    cfg.victory_major_cities = 1;
    let mut state = new_game(map, cfg, &specs, 23).unwrap();
    state.phase = TurnPhase::Build;
    let first = state.first_player;
    let second = (first + 1) % 2;
    state.current_player = first;

    // Give `first` qualifying cash + 1 connected major city (Chicago).
    let chicago = map.city("chicago").unwrap().center_mp;
    let nb = map.adj[chicago as usize][0].0;
    state
        .tracks
        .push(rails_server::engine::state::TrackSegment {
            a: chicago,
            b: nb,
            owner: first,
        });
    state.players[first as usize].cash = 80;
    // `second` lost their turn to a derailment!
    state.players[second as usize].skip_next_turn = true;

    apply_action(map, &mut state, first, Action::EndTurn).unwrap();
    assert_eq!(
        state.phase,
        TurnPhase::Finished,
        "final_round must resolve immediately when skipping derailed player(s) completes the round"
    );
    assert_eq!(state.winner, Some(first));
    verify_invariants(map, &state).unwrap();
}

#[test]
fn storm_half_speed_persists_across_multi_step_moves_and_matches_reachable_and_routing() {
    let map = default_server_map();
    let specs = vec![
        PlayerSpec {
            name: "Alice".into(),
            color: None,
            is_bot: false,
        },
        PlayerSpec {
            name: "Bob".into(),
            color: None,
            is_bot: false,
        },
    ];
    let mut state = new_game(map, GameConfig::standard(), &specs, 31).unwrap();
    state.phase = TurnPhase::Operate;
    let p = state.current_player;

    // Build a 7-hop chain of tracks starting outside Chicago's radius-2 Storm and ending
    // at Chicago (inside the storm) using BFS from Chicago's perimeter mileposts.
    let storm_nodes = map.mileposts_within_radius("chicago", 2);
    let chicago_city = map.city("chicago").unwrap();
    let mut parent: std::collections::HashMap<u16, u16> = std::collections::HashMap::new();
    let mut dist: std::collections::HashMap<u16, usize> = std::collections::HashMap::new();
    let mut q = std::collections::VecDeque::new();
    for &mp in &chicago_city.mileposts {
        dist.insert(mp, 0);
        q.push_back(mp);
    }
    let mut far_node = None;
    while let Some(cur) = q.pop_front() {
        let d = dist[&cur];
        if d == 7 {
            far_node = Some(cur);
            break;
        }
        for &(next, _) in &map.adj[cur as usize] {
            if let std::collections::hash_map::Entry::Vacant(e) = dist.entry(next) {
                e.insert(d + 1);
                parent.insert(next, cur);
                q.push_back(next);
            }
        }
    }
    let mut chain = Vec::new();
    let mut cur = far_node.expect("found node at distance 7 from Chicago");
    chain.push(cur);
    while let Some(&p_node) = parent.get(&cur) {
        chain.push(p_node);
        cur = p_node;
    }
    assert_eq!(chain.len(), 8, "7-hop path has 8 nodes");
    assert!(
        !storm_nodes.contains(&chain[0]),
        "start must be outside storm"
    );
    assert!(
        storm_nodes.contains(chain.last().unwrap()),
        "end must be inside storm"
    );

    for win in chain.windows(2) {
        state
            .tracks
            .push(rails_server::engine::state::TrackSegment {
                a: win[0],
                b: win[1],
                owner: p,
            });
    }
    state.players[p as usize].train_pos = Some(chain[0]);
    state.active_events.push(ActiveEvent {
        card_id: 950,
        title: "Blizzard".into(),
        description: "Half speed near Chicago".into(),
        effect: EventEffect::Storm {
            city_id: "chicago".into(),
            radius: 2,
            block_terrain: None,
        },
        drawn_by: p,
        expires_after_turn_of: Some(p),
        drawn_this_turn: false,
    });

    // Standard Freight speed is 9, half-speed is ceil(9/2) = 5.
    // The 7-hop path into the storm must NOT be in reachable_mileposts or shortest_move_path_with_storm.
    let reachable = rails_server::engine::rules::reachable_mileposts(map, &state, p);
    let far_storm_mp = *chain.last().unwrap();
    assert!(
        !reachable.contains(&far_storm_mp),
        "milepost 7 hops away inside a storm must not be reported reachable"
    );

    let hazards = rails_server::engine::rules::active_hazards(map, &state);
    let owners = rails_server::engine::rules::edge_owners_map(&state);
    assert!(
        map.shortest_move_path_with_storm(
            chain[0],
            far_storm_mp,
            p,
            &owners,
            &hazards.blocked_edges,
            &hazards.blocked_nodes,
            &hazards.half_speed_nodes,
            false,
            9,
            5,
            0,
            state.players[p as usize].cash,
            state.config.trackage_fee(),
        )
        .is_none(),
        "shortest_move_path_with_storm must reject 7-hop path into storm"
    );

    // Now place train 1 hop outside the storm, move 1 hop INTO the storm, then 1 hop back OUT,
    // and verify that `entered_storm` persists so total moves cannot exceed 5!
    let entry_idx = chain
        .iter()
        .position(|mp| storm_nodes.contains(mp))
        .expect("chain enters storm");
    assert!(entry_idx >= 1);
    let just_outside = chain[entry_idx - 1];
    let just_inside = chain[entry_idx];
    state.players[p as usize].train_pos = Some(just_outside);

    // Move 1: outside -> inside -> outside (2 hops, enters storm).
    apply_action(
        map,
        &mut state,
        p,
        Action::MoveTrain {
            path: vec![just_outside, just_inside, just_outside],
        },
    )
    .unwrap();
    assert!(state.turn_tracker.entered_storm);
    assert_eq!(state.turn_tracker.moves_used, 2);
    assert_eq!(
        rails_server::engine::rules::effective_move_limit(map, &state, p),
        5
    );

    // Move 2: trying to bounce 4 more hops outside the storm (total 6 > 5) must be rejected!
    let outer_nb = chain[entry_idx - 2];
    let bounce_4 = vec![just_outside, outer_nb, just_outside, outer_nb, just_outside];
    assert!(
        apply_action(map, &mut state, p, Action::MoveTrain { path: bounce_4 }).is_err(),
        "entering a storm earlier in the turn must cap total turn movement to half speed"
    );
    verify_invariants(map, &state).unwrap();
}

#[test]
fn room_doc_json_round_trip_preserves_full_u64_rng_seed() {
    let backend = MemRoomBackend::new(u64::MAX);
    let handler = RoomHandler::new(&backend);
    block_on(handler.handle_fetch("/init", Some("code=U64X"))).unwrap();

    let ws1 = block_on(backend.accept_ws(WsAttachment::default())).unwrap();
    let ws2 = block_on(backend.accept_ws(WsAttachment::default())).unwrap();
    send_msg(
        &handler,
        ws1,
        &ClientMsg::Join {
            name: "Alice".into(),
            color: None,
            token: None,
        },
    );
    send_msg(
        &handler,
        ws2,
        &ClientMsg::Join {
            name: "Bob".into(),
            color: None,
            token: None,
        },
    );
    send_msg(&handler, ws1, &ClientMsg::StartGame);

    let mut doc = backend.doc();
    let big_seed = (1u64 << 53) + 123456789;
    doc.game.as_mut().unwrap().rng_seed = big_seed;
    let json = serde_json::to_string(&doc).expect("RoomDoc serializes to JSON string");
    let decoded: RoomDoc = serde_json::from_str(&json).expect("RoomDoc deserializes from JSON");
    assert_eq!(decoded.game.unwrap().rng_seed, big_seed);
}

#[test]
fn crossgrade_fast_to_heavy_in_build_after_high_speed_operate_passes_invariants() {
    let map = default_server_map();
    let specs = vec![
        PlayerSpec {
            name: "A".into(),
            color: None,
            is_bot: false,
        },
        PlayerSpec {
            name: "B".into(),
            color: None,
            is_bot: false,
        },
    ];
    let mut state = new_game(map, GameConfig::standard(), &specs, 1).unwrap();
    let p = state.current_player;
    state.phase = TurnPhase::Build;
    state.players[p as usize].train_tier = TrainTier::FastFreight;
    state.players[p as usize].cash = 50;
    state.turn_tracker.moves_used = 16;

    // Crossgrading from FastFreight (speed 16) to HeavyFreight (speed 12) in Build phase
    // after moving 16 spaces during Operate is legal and must pass invariants.
    apply_action(
        map,
        &mut state,
        p,
        Action::UpgradeTrain {
            target_tier: TrainTier::HeavyFreight,
        },
    )
    .unwrap();
    assert_eq!(
        state.players[p as usize].train_tier,
        TrainTier::HeavyFreight
    );
    verify_invariants(map, &state).unwrap();
}
