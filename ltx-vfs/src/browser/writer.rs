//! Which queries take the per-branch Web Lock, and what the lock is named.
//!
//! Every tab of an origin shares one writer identity, so the object-store
//! lease treats the tabs as one node. The Web Lock is what keeps two tabs from
//! committing to a branch at the same time.

/// Returns the Web Lock name for writes to `branch` of `db_id`.
pub fn lock_name(db_id: &str, branch: &str) -> String {
    format!("ltx-vfs:{db_id}:{branch}")
}

/// Reports whether `sql` may write and so must hold the writer lock.
///
/// The answer errs toward `true`: a read that takes the lock only waits, but a
/// write without it can race another tab. Only one statement that starts with
/// `SELECT`, `VALUES`, or `EXPLAIN` and calls no `ltx_` function, or a `PRAGMA`
/// that sets nothing, counts as a read.
pub fn needs_writer_lock(sql: &str) -> bool {
    let body = strip_leading_comments(sql);
    let body = body.trim_end().trim_end_matches(';');
    if body.contains(';') {
        return true;
    }
    let first: String = body
        .chars()
        .take_while(char::is_ascii_alphabetic)
        .collect::<String>()
        .to_ascii_uppercase();
    let lower = body.to_ascii_lowercase();
    match first.as_str() {
        "SELECT" | "VALUES" | "EXPLAIN" => lower.contains("ltx_"),
        "PRAGMA" => body.contains('=') || body.contains('('),
        _ => true,
    }
}

fn strip_leading_comments(sql: &str) -> &str {
    let mut rest = sql.trim_start();
    loop {
        if let Some(after) = rest.strip_prefix("--") {
            rest = after.split_once('\n').map_or("", |x| x.1).trim_start();
        } else if let Some(after) = rest.strip_prefix("/*") {
            rest = after.split_once("*/").map_or("", |x| x.1).trim_start();
        } else {
            return rest;
        }
    }
}

/// Returns the time to commit at: `now_ms`, or one past the last commit time
/// recorded for this database if the clock hasn't passed it.
///
/// Segment and manifest keys include the writer ID and the commit time, and
/// tabs share the writer ID, so two tabs must never commit at the same
/// millisecond.
pub fn commit_time_ms(now_ms: i64, last_commit_ms: Option<i64>) -> i64 {
    last_commit_ms.map_or(now_ms, |last| now_ms.max(last.saturating_add(1)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_skip_the_lock_and_everything_else_takes_it() {
        for read in [
            "SELECT * FROM t",
            "  select count(*) from t;  ",
            "-- note\n/* block */ SELECT 1",
            "VALUES (1), (2)",
            "EXPLAIN QUERY PLAN SELECT * FROM t",
            "PRAGMA ltx_branch",
            "pragma page_count;",
        ] {
            assert!(!needs_writer_lock(read), "{read}");
        }
        for write in [
            "INSERT INTO t VALUES (1)",
            "update t set a = 1",
            "DELETE FROM t",
            "CREATE TABLE t (a)",
            "BEGIN; INSERT INTO t VALUES (1); COMMIT;",
            "SELECT 1; DELETE FROM t",
            "WITH x AS (SELECT 1) INSERT INTO t SELECT * FROM x",
            "SELECT ltx_create_branch('dev', 'main')",
            "SELECT LTX_DEPLOY_BRANCH('dev', 'main')",
            "PRAGMA user_version = 3",
            "PRAGMA ltx_branch = 'dev'",
            "PRAGMA table_info(t)",
            "VACUUM",
            "",
            "-- only a comment",
        ] {
            assert!(needs_writer_lock(write), "{write}");
        }
    }

    #[test]
    fn lock_names_and_commit_times() {
        assert_eq!(lock_name("app", "main"), "ltx-vfs:app:main");
        assert_eq!(commit_time_ms(100, None), 100);
        assert_eq!(commit_time_ms(100, Some(50)), 100);
        assert_eq!(commit_time_ms(100, Some(100)), 101);
        assert_eq!(commit_time_ms(100, Some(200)), 201);
        assert_eq!(commit_time_ms(0, Some(i64::MAX)), i64::MAX);
    }
}
