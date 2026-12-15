//! Tests that need a browser: OPFS, Web Locks, `fetch()`, and `Database`.
//! Run them with `wasm-bindgen-test-runner` and headless Chrome, as
//! `scripts/ci.sh` does.

use crate::auth::HttpMethod;
use crate::auth::SignableRequest;
use crate::browser::fetch::FetchTransport;
use crate::browser::http::HttpTransport;
use crate::browser::mock_s3::MockS3;
use crate::browser::opfs::OpfsRangeCache;
use crate::browser::tier2::RangeCache;
use crate::browser::web_lock::acquire_exclusive;
use crate::browser::Database;
use futures_util::FutureExt;
use js_sys::Array;
use js_sys::Function;
use js_sys::Object;
use js_sys::Promise;
use js_sys::Reflect;
use js_sys::Uint8Array;
use std::cell::Cell;
use std::cell::RefCell;
use std::rc::Rc;
use wasm_bindgen::closure::Closure;
use wasm_bindgen::JsCast;
use wasm_bindgen::JsValue;
use wasm_bindgen_futures::future_to_promise;
use wasm_bindgen_futures::JsFuture;
use wasm_bindgen_test::wasm_bindgen_test;
use wasm_bindgen_test::wasm_bindgen_test_configure;
use web_sys::Headers;

wasm_bindgen_test_configure!(run_in_browser);

fn unique(name: &str) -> String {
    format!(
        "{name}-{:010x}",
        (js_sys::Math::random() * (1u64 << 40) as f64) as u64
    )
}

fn set_timeout(callback: &JsValue, ms: i32, arg: &JsValue) {
    let set_timeout: Function = Reflect::get(&js_sys::global(), &"setTimeout".into())
        .unwrap()
        .unchecked_into();
    set_timeout
        .call3(&JsValue::NULL, callback, &ms.into(), arg)
        .unwrap();
}

async fn sleep(ms: i32) {
    let timer = Promise::new(&mut |resolve, _| set_timeout(&resolve, ms, &JsValue::UNDEFINED));
    JsFuture::from(timer).await.unwrap();
}

/// Awaits `promise`, failing if it takes longer than `ms`.
async fn within(ms: i32, promise: Promise) -> Result<JsValue, JsValue> {
    let timeout = Promise::new(&mut |_, reject| set_timeout(&reject, ms, &"timed out".into()));
    JsFuture::from(Promise::race(&Array::of2(&promise, &timeout))).await
}

fn get(target: &JsValue, name: &str) -> JsValue {
    Reflect::get(target, &name.into()).unwrap()
}

fn json(value: &JsValue) -> String {
    js_sys::JSON::stringify(value).unwrap().as_string().unwrap()
}

#[wasm_bindgen_test]
async fn web_locks_serialize_holders_and_release_on_drop() {
    let name = unique("ltx-vfs-test-lock");
    let first = acquire_exclusive(&name).await.unwrap();
    let second_held = Rc::new(Cell::new(false));
    let flag = Rc::clone(&second_held);
    let lock_name = name.clone();
    let second = future_to_promise(async move {
        let guard = acquire_exclusive(&lock_name)
            .await
            .map_err(|e| JsValue::from_str(&e.to_string()))?;
        flag.set(true);
        drop(guard);
        Ok(JsValue::UNDEFINED)
    });
    sleep(50).await;
    assert!(!second_held.get());
    drop(first);
    within(2_000, second).await.unwrap();
    assert!(second_held.get());
}

#[wasm_bindgen_test]
async fn an_abandoned_lock_request_gives_the_lock_back() {
    let name = unique("ltx-vfs-test-lock");
    let first = acquire_exclusive(&name).await.unwrap();
    assert!(acquire_exclusive(&name).now_or_never().is_none());
    drop(first);
    let lock_name = name.clone();
    let third = future_to_promise(async move {
        drop(
            acquire_exclusive(&lock_name)
                .await
                .map_err(|e| JsValue::from_str(&e.to_string()))?,
        );
        Ok(JsValue::UNDEFINED)
    });
    within(2_000, third).await.unwrap();
}

#[wasm_bindgen_test]
async fn a_refused_lock_request_fails_instead_of_waiting() {
    // Web Lock names that start with "-" are reserved.
    let request = future_to_promise(async {
        acquire_exclusive("-reserved")
            .await
            .map(|_| JsValue::UNDEFINED)
            .map_err(|e| JsValue::from_str(&e.to_string()))
    });
    let err = within(2_000, request).await.unwrap_err();
    assert!(err.as_string().unwrap().contains("-reserved"));
}

#[wasm_bindgen_test]
async fn opfs_cache_reads_writes_lists_and_removes() {
    let dir = unique("ltx-vfs-test-opfs");
    let cache = OpfsRangeCache::open(&dir).await.unwrap();
    assert_eq!(cache.read("missing").await.unwrap(), None);
    cache.remove("missing").await.unwrap();
    cache.write("a", b"first").await.unwrap();
    cache.write("a", b"second!").await.unwrap();
    cache.write("b", &[7; 1000]).await.unwrap();
    assert_eq!(
        cache.read("a").await.unwrap().as_deref(),
        Some(&b"second!"[..])
    );

    let other_tab = OpfsRangeCache::open(&dir).await.unwrap();
    let mut listed = other_tab.list().await.unwrap();
    listed.sort();
    assert_eq!(listed, vec![("a".to_string(), 7), ("b".to_string(), 1000)]);
    other_tab.remove("a").await.unwrap();
    assert_eq!(cache.read("a").await.unwrap(), None);
}

/// Returns a `fetch`-compatible function that answers from `s3`.
fn fetch_stub(s3: MockS3) -> Function {
    let respond = move |url: JsValue, init: JsValue| -> Result<JsValue, JsValue> {
        let method = match get(&init, "method").as_string().as_deref() {
            Some("GET") => HttpMethod::Get,
            Some("HEAD") => HttpMethod::Head,
            Some("PUT") => HttpMethod::Put,
            Some("DELETE") => HttpMethod::Delete,
            other => return Err(format!("unexpected method {other:?}").into()),
        };
        if get(&init, "cache").as_string().as_deref() != Some("no-store") {
            return Err("the HTTP cache could answer this request".into());
        }
        let mut req = SignableRequest::new(method, url.as_string().unwrap());
        let entries = get(&init, "headers").unchecked_into::<Headers>().entries();
        while let Ok(step) = entries.next() {
            if step.done() {
                break;
            }
            let pair = Array::from(&step.value());
            req.set_header(
                pair.get(0).as_string().unwrap(),
                pair.get(1).as_string().unwrap(),
            );
        }
        if let Some(body) = get(&init, "body").dyn_ref::<Uint8Array>() {
            req.body = body.to_vec();
        }
        let resp = s3.handle(&req);
        let headers = Headers::new()?;
        for (name, value) in &resp.headers {
            headers.set(name, value)?;
        }
        let response_init = Object::new();
        Reflect::set(&response_init, &"status".into(), &resp.status.into())?;
        Reflect::set(&response_init, &"headers".into(), &headers)?;
        let body = if resp.body.is_empty() {
            JsValue::NULL
        } else {
            Uint8Array::from(resp.body.as_slice()).into()
        };
        let response_class: Function = get(&js_sys::global(), "Response").unchecked_into();
        let response = Reflect::construct(&response_class, &Array::of2(&body, &response_init))?;
        Ok(Promise::resolve(&response).into())
    };
    Closure::<dyn Fn(JsValue, JsValue) -> Result<JsValue, JsValue>>::new(respond)
        .into_js_value()
        .unchecked_into()
}

#[wasm_bindgen_test]
async fn requests_skip_the_http_cache() {
    let transport = FetchTransport::with_function(fetch_stub(MockS3::new("bucket")));
    let resp = transport
        .send(SignableRequest::new(
            HttpMethod::Get,
            "http://s3.test/bucket/key",
        ))
        .await
        .unwrap();
    assert_eq!(resp.status, 404);
}

fn config(s3: &MockS3, db_id: &str, extra: &[(&str, JsValue)]) -> JsValue {
    let cfg = Object::new();
    for (name, value) in [
        ("endpoint", JsValue::from_str("http://s3.test")),
        ("bucket", JsValue::from_str("bucket")),
        ("prefix", JsValue::from_str("tenant")),
        ("dbId", JsValue::from_str(db_id)),
        ("fetch", fetch_stub(s3.clone()).into()),
    ]
    .iter()
    .chain(extra)
    {
        Reflect::set(&cfg, &(*name).into(), value).unwrap();
    }
    cfg.into()
}

async fn query(db: &Database, sql: &str) -> Result<JsValue, JsValue> {
    JsFuture::from(db.query(sql.to_string(), None)).await
}

#[wasm_bindgen_test]
async fn databases_share_writes_across_tabs_and_fence_other_writers() {
    let s3 = MockS3::new("bucket");
    let db_id = unique("app");
    let no_opfs = [("opfsBytes", JsValue::from(0))];
    let tab_a = Database::open(config(&s3, &db_id, &no_opfs)).await.unwrap();
    let tab_b = Database::open(config(&s3, &db_id, &no_opfs)).await.unwrap();

    query(&tab_a, "CREATE TABLE t (v INTEGER)").await.unwrap();
    // Both inserts race for the branch; the Web Lock makes them take turns.
    let both = Array::of2(
        &tab_a.query("INSERT INTO t VALUES (1)".to_string(), None),
        &tab_b.query("INSERT INTO t VALUES (2)".to_string(), None),
    );
    within(10_000, Promise::all(&both)).await.unwrap();
    let read = query(&tab_a, "SELECT sum(v), 9007199254740993, x'beef' FROM t")
        .await
        .unwrap();
    assert_eq!(
        json(&get(&read, "rows")),
        r#"[[3,{"$int":"9007199254740993"},{"$hex":"beef"}]]"#
    );
    assert_eq!(get(&read, "branch").as_string().as_deref(), Some("main"));
    assert!(s3
        .keys()
        .iter()
        .all(|k| k.starts_with(&format!("tenant/{db_id}/"))));

    let phone = Database::open(config(
        &s3,
        &db_id,
        &[
            ("opfsBytes", JsValue::from(0)),
            ("writerId", "phone".into()),
        ],
    ))
    .await
    .unwrap();
    let err = query(&phone, "INSERT INTO t VALUES (3)").await.unwrap_err();
    assert_eq!(get(&err, "code").as_string().as_deref(), Some("not_leader"));
    assert!(err.is_instance_of::<js_sys::Error>());

    let err = query(&tab_b, "SELEC 1").await.unwrap_err();
    assert_eq!(
        get(&err, "code").as_string().as_deref(),
        Some("bad_request")
    );
    assert_eq!(get(&err, "retryable"), JsValue::FALSE);

    let metrics = tab_a.metrics().unwrap();
    assert!(get(&metrics, "engine").is_object());
    assert!(get(&metrics, "opfs").is_null());
}

#[wasm_bindgen_test]
async fn tabs_create_the_origin_writer_id_one_at_a_time() {
    let storage = get(&js_sys::global(), "localStorage");
    let call = |method: &str, args: &[&str]| {
        let f: Function = get(&storage, method).unchecked_into();
        let args: Array = args.iter().map(|a| JsValue::from_str(a)).collect();
        f.apply(&storage, &args).unwrap();
    };
    call("removeItem", &["ltx-vfs:writer-id"]);
    let held = acquire_exclusive("ltx-vfs:writer-id").await.unwrap();

    let s3 = MockS3::new("bucket");
    let db_id = unique("app");
    let no_opfs = [("opfsBytes", JsValue::from(0))];
    let opened = Rc::new(RefCell::new(None));
    let slot = Rc::clone(&opened);
    let cfg = config(&s3, &db_id, &no_opfs);
    let open = future_to_promise(async move {
        *slot.borrow_mut() = Some(Database::open(cfg).await?);
        Ok(JsValue::UNDEFINED)
    });
    sleep(50).await;
    assert!(opened.borrow().is_none());
    // Another tab creates the ID while this one waits for the lock.
    call("setItem", &["ltx-vfs:writer-id", "browser-other-tab"]);
    drop(held);
    within(2_000, open).await.unwrap();
    let tab = opened.take().unwrap();
    query(&tab, "CREATE TABLE t (v)").await.unwrap();
    let other_tab = Database::open(config(
        &s3,
        &db_id,
        &[
            ("opfsBytes", JsValue::from(0)),
            ("writerId", "browser-other-tab".into()),
        ],
    ))
    .await
    .unwrap();
    query(&other_tab, "INSERT INTO t VALUES (1)").await.unwrap();
}

#[wasm_bindgen_test]
async fn a_new_tab_reads_segments_from_opfs() {
    let s3 = MockS3::new("bucket");
    let db_id = unique("app");
    let writer = Database::open(config(&s3, &db_id, &[("opfsBytes", JsValue::from(0))]))
        .await
        .unwrap();
    query(&writer, "CREATE TABLE t (v BLOB)").await.unwrap();
    query(
        &writer,
        "WITH RECURSIVE n(i) AS (SELECT 1 UNION ALL SELECT i + 1 FROM n WHERE i < 200)
         INSERT INTO t SELECT randomblob(500) FROM n",
    )
    .await
    .unwrap();

    let count = "SELECT count(*), sum(length(v)) FROM t";
    let cold = Database::open(config(&s3, &db_id, &[])).await.unwrap();
    let rows = json(&get(&query(&cold, count).await.unwrap(), "rows"));
    assert_eq!(rows, "[[200,100000]]");
    let opfs = get(&cold.metrics().unwrap(), "opfs");
    assert!(get(&opfs, "misses").as_f64().unwrap() > 0.0);
    assert!(get(&opfs, "entries").as_f64().unwrap() > 0.0);

    let ranges = s3.range_requests();
    let warm = Database::open(config(&s3, &db_id, &[])).await.unwrap();
    assert_eq!(
        json(&get(&query(&warm, count).await.unwrap(), "rows")),
        rows
    );
    assert_eq!(s3.range_requests(), ranges);
    let opfs = get(&warm.metrics().unwrap(), "opfs");
    assert!(get(&opfs, "hits").as_f64().unwrap() > 0.0);
}

#[wasm_bindgen_test]
async fn the_sign_callback_rewrites_every_request() {
    let s3 = MockS3::new("bucket");
    s3.require_query("sig=ok");
    let sign = Closure::<dyn Fn(JsValue) -> JsValue>::new(|req: JsValue| {
        let url = get(&req, "url").as_string().unwrap();
        let sep = if url.contains('?') { '&' } else { '?' };
        let signed = Object::new();
        Reflect::set(&signed, &"url".into(), &format!("{url}{sep}sig=ok").into()).unwrap();
        Promise::resolve(&signed).into()
    })
    .into_js_value();
    let cfg = config(
        &s3,
        &unique("app"),
        &[("opfsBytes", JsValue::from(0)), ("sign", sign)],
    );
    let db = Database::open(cfg).await.unwrap();
    query(&db, "CREATE TABLE t (v)").await.unwrap();
    let read = query(&db, "SELECT count(*) FROM t").await.unwrap();
    assert_eq!(json(&get(&read, "rows")), "[[0]]");

    let unsigned = Database::open(config(
        &s3,
        &unique("app"),
        &[("opfsBytes", JsValue::from(0))],
    ))
    .await
    .unwrap();
    assert!(query(&unsigned, "CREATE TABLE t (v)").await.is_err());
}
