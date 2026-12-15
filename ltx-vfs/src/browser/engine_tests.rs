//! The engine over [`FetchStore`] and [`Tier2Store`], with tabs simulated as
//! databases that share a writer ID.

use crate::browser::api::error_response;
use crate::browser::api::BrowserConfig;
use crate::browser::http::FetchStore;
use crate::browser::http::PathStyleUrls;
use crate::browser::http::Unsigned;
use crate::browser::mock_s3::MockS3;
use crate::browser::tier2::MemRangeCache;
use crate::browser::tier2::Tier2Store;
use crate::engine::LtxDatabase;
use crate::engine::SqlValue;
use crate::protocol::ErrorCode;
use crate::store::poll_immediate;
use crate::store::AsyncObjectStore;
use std::sync::atomic::AtomicU64;
use std::sync::atomic::Ordering;

type Store = FetchStore<MockS3, PathStyleUrls, Unsigned>;

fn fetch_store(s3: &MockS3) -> Store {
    FetchStore::new(
        s3.clone(),
        PathStyleUrls::new("http://s3.test", "bucket", "tenant"),
        Unsigned,
    )
}

fn open(writer: &str) -> LtxDatabase {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let cfg = BrowserConfig::parse(r#"{"endpoint":"e","bucket":"bucket","dbId":"app"}"#)
        .unwrap()
        .node_config(writer);
    let n = NEXT.fetch_add(1, Ordering::Relaxed);
    LtxDatabase::new_sans_io(format!("browser-test-{n}.db"), cfg, 1_000)
}

fn run(
    db: &mut LtxDatabase,
    store: &dyn AsyncObjectStore,
    sql: &str,
    now_ms: i64,
) -> Vec<Vec<SqlValue>> {
    poll_immediate(db.execute_async(store, Some("main"), None, sql, now_ms))
        .unwrap_or_else(|e| panic!("{sql}: {e}"))
        .rows
}

#[test]
fn tabs_sharing_a_writer_id_take_turns_and_other_writers_are_fenced() {
    let s3 = MockS3::new("bucket");
    let store = fetch_store(&s3);
    let mut tab_a = open("browser-origin");
    let mut tab_b = open("browser-origin");

    run(&mut tab_a, &store, "CREATE TABLE t (v TEXT)", 1_000);
    run(&mut tab_a, &store, "INSERT INTO t VALUES ('a')", 1_001);
    run(&mut tab_b, &store, "INSERT INTO t VALUES ('b')", 1_002);
    run(&mut tab_a, &store, "INSERT INTO t VALUES ('c')", 1_003);
    assert_eq!(
        run(
            &mut tab_b,
            &store,
            "SELECT group_concat(v, '') FROM t",
            1_004
        ),
        vec![vec![SqlValue::Text("abc".to_string())]]
    );
    assert!(s3.keys().iter().all(|k| k.starts_with("tenant/app/")));

    let mut phone = open("phone");
    let err = poll_immediate(phone.execute_async(
        &store,
        Some("main"),
        None,
        "INSERT INTO t VALUES ('p')",
        1_005,
    ))
    .unwrap_err();
    assert_eq!(error_response(&err).code, ErrorCode::NotLeader, "{err}");
    assert_eq!(
        run(&mut phone, &store, "SELECT count(*) FROM t", 1_006),
        vec![vec![SqlValue::Integer(3)]]
    );
}

#[test]
fn a_cold_database_reads_segments_from_the_tier2_cache() {
    let s3 = MockS3::new("bucket");
    let direct = fetch_store(&s3);
    let mut writer = open("browser-origin");
    run(&mut writer, &direct, "CREATE TABLE t (v BLOB)", 1_000);
    run(
        &mut writer,
        &direct,
        "WITH RECURSIVE n(i) AS (SELECT 1 UNION ALL SELECT i + 1 FROM n WHERE i < 200)
         INSERT INTO t SELECT randomblob(500) FROM n",
        1_001,
    );

    let cache = MemRangeCache::default();
    let count = "SELECT count(*), sum(length(v)) FROM t";
    let want = vec![vec![SqlValue::Integer(200), SqlValue::Integer(100_000)]];
    let cold = poll_immediate(Tier2Store::open(fetch_store(&s3), &cache, 1 << 24)).unwrap();
    assert_eq!(run(&mut open("reader-1"), &cold, count, 2_000), want);
    let first = cold.stats();
    assert!(first.misses > 0 && first.entries > 0, "{first:?}");

    let ranges_before = s3.range_requests();
    let warm = poll_immediate(Tier2Store::open(fetch_store(&s3), &cache, 1 << 24)).unwrap();
    assert_eq!(run(&mut open("reader-2"), &warm, count, 3_000), want);
    assert_eq!(s3.range_requests(), ranges_before);
    assert!(warm.stats().hits > 0);
}
