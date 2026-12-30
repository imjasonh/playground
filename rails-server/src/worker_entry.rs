use crate::room::handle_worker_http;
use crate::room::parse_room_route;
use crate::room::valid_room_code;
use crate::room::HttpReply;
use crate::room::RoomBackend;
use crate::room::RoomDoClient;
use crate::room::RoomDoc;
use crate::room::RoomHandler;
use crate::room::WsAttachment;
use crate::room::WsId;
use crate::room::ROOM_KEY;
use async_trait::async_trait;
use serde::Deserialize;
use serde::Serialize;
use std::cell::RefCell;
use wasm_bindgen::JsCast;
use wasm_bindgen::JsValue;
use worker::durable_object;
use worker::event;
use worker::Context;
use worker::DurableObject;
use worker::Env;
use worker::Headers;
use worker::Method;
use worker::Request;
use worker::Response;
use worker::Result;
use worker::State;
use worker::WebSocket;
use worker::WebSocketIncomingMessage;
use worker::WebSocketPair;

const DO_BINDING: &str = "GAME_ROOMS";

fn cors_headers() -> Headers {
    let h = Headers::new();
    let _ = h.set("Access-Control-Allow-Origin", "*");
    let _ = h.set("Access-Control-Allow-Methods", "GET, POST, OPTIONS");
    let _ = h.set("Access-Control-Allow-Headers", "Content-Type");
    h
}

fn with_cors(resp: Response) -> Response {
    resp.with_headers(cors_headers())
}

fn crypto_random_u64() -> Option<u64> {
    let global = js_sys::global();
    let crypto = js_sys::Reflect::get(&global, &JsValue::from_str("crypto")).ok()?;
    let get_random = js_sys::Reflect::get(&crypto, &JsValue::from_str("getRandomValues")).ok()?;
    let func: js_sys::Function = get_random.dyn_into().ok()?;
    let arr = js_sys::Uint8Array::new_with_length(8);
    func.call1(&crypto, &arr).ok()?;
    let mut bytes = [0u8; 8];
    arr.copy_to(&mut bytes);
    Some(u64::from_le_bytes(bytes))
}

fn random_u64() -> u64 {
    if let Some(v) = crypto_random_u64() {
        return v;
    }
    let f = js_sys::Math::random();
    let t = js_sys::Date::now() as u64;
    t.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ f.to_bits()
}

fn method_str(m: &Method) -> &'static str {
    match m {
        Method::Options => "OPTIONS",
        Method::Get => "GET",
        Method::Post => "POST",
        Method::Put => "PUT",
        Method::Delete => "DELETE",
        Method::Head => "HEAD",
        Method::Patch => "PATCH",
        _ => "OTHER",
    }
}

fn reply_to_response(reply: HttpReply) -> Result<Response> {
    if reply.status == 204 {
        return Ok(with_cors(Response::empty()?.with_status(204)));
    }
    if reply.status >= 400 {
        return Ok(with_cors(Response::error(reply.body, reply.status)?));
    }
    Ok(with_cors(
        Response::ok(reply.body)?.with_status(reply.status),
    ))
}

struct CfDoClient<'a> {
    env: &'a Env,
    original_req: RefCell<Option<Request>>,
}

#[async_trait(?Send)]
impl RoomDoClient for CfDoClient<'_> {
    async fn fetch_do(
        &self,
        room_code: &str,
        method: &str,
        path: &str,
        query: Option<&str>,
    ) -> std::result::Result<HttpReply, String> {
        let ns = self
            .env
            .durable_object(DO_BINDING)
            .map_err(|e| e.to_string())?;
        let stub = ns
            .id_from_name(room_code)
            .and_then(|id| id.get_stub())
            .map_err(|e| e.to_string())?;
        let req = if path == "/init" {
            let full = match query {
                Some(q) => format!("https://do.internal{path}?{q}"),
                None => format!("https://do.internal{path}"),
            };
            let m = if method == "POST" {
                Method::Post
            } else {
                Method::Get
            };
            Request::new(&full, m).map_err(|e| e.to_string())?
        } else {
            self.original_req
                .borrow_mut()
                .take()
                .ok_or_else(|| "missing original request".to_string())?
        };
        let mut resp = stub
            .fetch_with_request(req)
            .await
            .map_err(|e| e.to_string())?;
        let status = resp.status_code();
        if status == 101 {
            return Ok(HttpReply::ws_accepted());
        }
        let body = resp.text().await.unwrap_or_default();
        Ok(HttpReply {
            status,
            body,
            websocket: false,
        })
    }

    fn random_u64(&self) -> u64 {
        random_u64()
    }
}

#[event(fetch)]
pub async fn main(req: Request, env: Env, _ctx: Context) -> Result<Response> {
    let url = req.url()?;
    let method = method_str(&req.method());
    let path = url.path().to_string();
    let query = url.query().map(str::to_string);

    // WebSocket upgrade responses must be forwarded verbatim from the DO stub;
    // OPTIONS preflight still goes through handle_worker_http for 204 + CORS.
    if method != "OPTIONS" {
        if let Some((raw_code, true)) = parse_room_route(&path) {
            let code = raw_code.to_ascii_uppercase();
            if !valid_room_code(&code) {
                return Ok(with_cors(Response::error("Invalid room code", 400)?));
            }
            let ns = env.durable_object(DO_BINDING)?;
            let stub = ns.id_from_name(&code)?.get_stub()?;
            return stub.fetch_with_request(req).await;
        }
    }

    let client = CfDoClient {
        env: &env,
        original_req: RefCell::new(Some(req)),
    };
    let reply = handle_worker_http(&client, method, &path, query.as_deref())
        .await
        .map_err(worker::Error::RustError)?;
    reply_to_response(reply)
}

/// Cloudflare Hibernatable WebSocket attachment wrapper that persists a stable
/// `ws_id` alongside `WsAttachment` so `CfRoomBackend` can always query fresh
/// `state.get_websockets()` across `.await` points without stale snapshots.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
struct CfWsAttachment {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    ws_id: Option<WsId>,
    #[serde(flatten)]
    inner: WsAttachment,
}

/// Largest integer representable losslessly as a JavaScript `Number` (`2^53 - 1`).
/// `serde_wasm_bindgen` rejects `u64` values above this limit.
const MAX_JS_SAFE_INT: u64 = (1u64 << 53) - 1;

fn random_ws_id() -> WsId {
    (random_u64() & MAX_JS_SAFE_INT).max(1)
}

fn read_cf_attachment(ws: &WebSocket) -> CfWsAttachment {
    ws.deserialize_attachment::<CfWsAttachment>()
        .ok()
        .flatten()
        .unwrap_or_default()
}

fn ensure_ws_id(ws: &WebSocket) -> (WsId, WsAttachment) {
    let att = read_cf_attachment(ws);
    if let Some(id) = att.ws_id {
        return (id, att.inner);
    }
    let id = random_ws_id();
    let _ = ws.serialize_attachment(CfWsAttachment {
        ws_id: Some(id),
        inner: att.inner.clone(),
    });
    (id, att.inner)
}

struct CfRoomBackend<'a> {
    state: &'a State,
    sender: Option<(WsId, WebSocket)>,
    accepted_client: RefCell<Option<WebSocket>>,
}

impl<'a> CfRoomBackend<'a> {
    fn new(state: &'a State, sender: Option<&WebSocket>) -> (Self, Option<WsId>) {
        let sender_entry = sender.map(|ws| {
            let (id, _) = ensure_ws_id(ws);
            (id, ws.clone())
        });
        let sender_id = sender_entry.as_ref().map(|(id, _)| *id);
        (
            Self {
                state,
                sender: sender_entry,
                accepted_client: RefCell::new(None),
            },
            sender_id,
        )
    }

    fn find_socket(&self, ws_id: WsId) -> Option<WebSocket> {
        for sock in self.state.get_websockets() {
            if read_cf_attachment(&sock).ws_id == Some(ws_id) {
                return Some(sock);
            }
        }
        self.sender
            .as_ref()
            .filter(|(id, _)| *id == ws_id)
            .map(|(_, ws)| ws.clone())
    }

    fn take_accepted_client(&self) -> Option<WebSocket> {
        self.accepted_client.borrow_mut().take()
    }
}

#[async_trait(?Send)]
impl RoomBackend for CfRoomBackend<'_> {
    async fn load_doc(&self) -> std::result::Result<Option<RoomDoc>, String> {
        match self.state.storage().get::<String>(ROOM_KEY).await {
            Ok(Some(raw)) => serde_json::from_str(&raw)
                .map(Some)
                .map_err(|e| e.to_string()),
            Ok(None) => Ok(None),
            Err(_) => {
                // Backward compatibility for rooms persisted as structured JS objects.
                self.state
                    .storage()
                    .get::<RoomDoc>(ROOM_KEY)
                    .await
                    .map_err(|e| e.to_string())
            }
        }
    }

    async fn save_doc(&self, doc: &RoomDoc) -> std::result::Result<(), String> {
        // Store as JSON string so 64-bit fields like `GameState.rng_seed` never hit
        // `serde_wasm_bindgen`'s JS `MAX_SAFE_INTEGER` (2^53 - 1) limit.
        let raw = serde_json::to_string(doc).map_err(|e| e.to_string())?;
        self.state
            .storage()
            .put(ROOM_KEY, raw)
            .await
            .map_err(|e| e.to_string())
    }

    async fn accept_ws(
        &self,
        initial_attachment: WsAttachment,
    ) -> std::result::Result<WsId, String> {
        let pair = WebSocketPair::new().map_err(|e| e.to_string())?;
        self.state.accept_web_socket(&pair.server);
        let id = random_ws_id();
        pair.server
            .serialize_attachment(CfWsAttachment {
                ws_id: Some(id),
                inner: initial_attachment,
            })
            .map_err(|e| e.to_string())?;
        *self.accepted_client.borrow_mut() = Some(pair.client);
        Ok(id)
    }

    async fn list_sockets(&self) -> std::result::Result<Vec<(WsId, WsAttachment)>, String> {
        Ok(self
            .state
            .get_websockets()
            .into_iter()
            .map(|ws| ensure_ws_id(&ws))
            .collect())
    }

    async fn set_attachment(
        &self,
        ws: WsId,
        attachment: WsAttachment,
    ) -> std::result::Result<(), String> {
        if let Some(sock) = self.find_socket(ws) {
            sock.serialize_attachment(CfWsAttachment {
                ws_id: Some(ws),
                inner: attachment,
            })
            .map_err(|e| e.to_string())?;
        }
        Ok(())
    }

    async fn send_ws(&self, ws: WsId, text: &str) -> std::result::Result<(), String> {
        if let Some(sock) = self.find_socket(ws) {
            let _ = sock.send_with_str(text);
        }
        Ok(())
    }

    fn random_u64(&self) -> u64 {
        random_u64()
    }
}

#[durable_object]
pub struct GameRoomDo {
    state: State,
    #[allow(dead_code)]
    env: Env,
}

impl DurableObject for GameRoomDo {
    fn new(state: State, env: Env) -> Self {
        Self { state, env }
    }

    async fn fetch(&self, req: Request) -> Result<Response> {
        let url = req.url()?;
        let path = url.path().to_string();
        let query = url.query().map(str::to_string);

        let (backend, _) = CfRoomBackend::new(&self.state, None);
        let handler = RoomHandler::new(&backend);
        let reply = handler
            .handle_fetch(&path, query.as_deref())
            .await
            .map_err(worker::Error::RustError)?;

        if reply.websocket {
            let client = backend
                .take_accepted_client()
                .ok_or_else(|| worker::Error::RustError("missing accepted websocket".into()))?;
            return Response::from_websocket(client);
        }

        reply_to_response(reply)
    }

    async fn websocket_message(
        &self,
        ws: WebSocket,
        message: WebSocketIncomingMessage,
    ) -> Result<()> {
        let text = match message {
            WebSocketIncomingMessage::String(s) => s,
            WebSocketIncomingMessage::Binary(b) => String::from_utf8_lossy(&b).to_string(),
        };

        let (backend, sender_id) = CfRoomBackend::new(&self.state, Some(&ws));
        let ws_id = sender_id.unwrap_or(0);
        let handler = RoomHandler::new(&backend);
        handler
            .handle_ws_message(ws_id, &text)
            .await
            .map_err(worker::Error::RustError)
    }

    async fn websocket_close(
        &self,
        ws: WebSocket,
        _code: usize,
        _reason: String,
        _was_clean: bool,
    ) -> Result<()> {
        let (backend, sender_id) = CfRoomBackend::new(&self.state, Some(&ws));
        let ws_id = sender_id.unwrap_or(0);
        let handler = RoomHandler::new(&backend);
        handler
            .handle_ws_close(ws_id)
            .await
            .map_err(worker::Error::RustError)
    }
}
