use crate::room::handle_worker_http;
use crate::room::HttpReply;
use crate::room::RoomBackend;
use crate::room::RoomDoClient;
use crate::room::RoomDoc;
use crate::room::RoomHandler;
use crate::room::WsAttachment;
use crate::room::WsId;
use crate::room::ROOM_KEY;
use async_trait::async_trait;
use std::cell::RefCell;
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

fn random_u64() -> u64 {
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

    // WebSocket upgrade responses must be forwarded verbatim from the DO stub.
    if let Some(rest) = path.strip_prefix("/api/rooms/") {
        if path.ends_with("/ws") {
            let code = rest.split('/').next().unwrap_or("").to_uppercase();
            if code.len() < 3 || code.len() > 8 || !code.chars().all(|c| c.is_ascii_alphanumeric())
            {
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

struct CfRoomBackend<'a> {
    state: &'a State,
    sockets: RefCell<Vec<WebSocket>>,
    accepted_client: RefCell<Option<WebSocket>>,
}

impl<'a> CfRoomBackend<'a> {
    fn new(state: &'a State, sender: Option<&WebSocket>) -> (Self, Option<WsId>) {
        let mut sockets = state.get_websockets();
        let sender_id = sender.map(|s| {
            if let Some(pos) = sockets
                .iter()
                .position(|w| js_sys::Object::is(w.as_ref(), s.as_ref()))
            {
                pos as WsId
            } else {
                sockets.push(s.clone());
                (sockets.len() - 1) as WsId
            }
        });
        (
            Self {
                state,
                sockets: RefCell::new(sockets),
                accepted_client: RefCell::new(None),
            },
            sender_id,
        )
    }

    fn take_accepted_client(&self) -> Option<WebSocket> {
        self.accepted_client.borrow_mut().take()
    }
}

#[async_trait(?Send)]
impl RoomBackend for CfRoomBackend<'_> {
    async fn load_doc(&self) -> std::result::Result<Option<RoomDoc>, String> {
        self.state
            .storage()
            .get::<RoomDoc>(ROOM_KEY)
            .await
            .map_err(|e| e.to_string())
    }

    async fn save_doc(&self, doc: &RoomDoc) -> std::result::Result<(), String> {
        self.state
            .storage()
            .put(ROOM_KEY, doc)
            .await
            .map_err(|e| e.to_string())
    }

    async fn accept_ws(
        &self,
        initial_attachment: WsAttachment,
    ) -> std::result::Result<WsId, String> {
        let pair = WebSocketPair::new().map_err(|e| e.to_string())?;
        self.state.accept_web_socket(&pair.server);
        let _ = pair.server.serialize_attachment(initial_attachment);
        *self.accepted_client.borrow_mut() = Some(pair.client);
        let mut sockets = self.sockets.borrow_mut();
        sockets.push(pair.server);
        Ok((sockets.len() - 1) as WsId)
    }

    async fn list_sockets(&self) -> std::result::Result<Vec<(WsId, WsAttachment)>, String> {
        let sockets = self.sockets.borrow();
        Ok(sockets
            .iter()
            .enumerate()
            .map(|(i, ws)| {
                let att = ws
                    .deserialize_attachment::<WsAttachment>()
                    .ok()
                    .flatten()
                    .unwrap_or_default();
                (i as WsId, att)
            })
            .collect())
    }

    async fn set_attachment(
        &self,
        ws: WsId,
        attachment: WsAttachment,
    ) -> std::result::Result<(), String> {
        let sockets = self.sockets.borrow();
        if let Some(sock) = sockets.get(ws as usize) {
            let _ = sock.serialize_attachment(attachment);
        }
        Ok(())
    }

    async fn send_ws(&self, ws: WsId, text: &str) -> std::result::Result<(), String> {
        let sockets = self.sockets.borrow();
        if let Some(sock) = sockets.get(ws as usize) {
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
