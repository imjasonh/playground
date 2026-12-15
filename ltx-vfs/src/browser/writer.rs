//! The per-branch Web Lock's name and the commit clock it guards.
//!
//! Every tab of an origin shares one writer identity, so the object-store
//! lease treats the tabs as one node. The Web Lock is what keeps two tabs from
//! committing to a branch at the same time.

/// Returns the Web Lock name for writes to `branch` of `db_id`.
pub fn lock_name(db_id: &str, branch: &str) -> String {
    format!("ltx-vfs:{db_id}:{branch}")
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
    fn lock_names_and_commit_times() {
        assert_eq!(lock_name("app", "main"), "ltx-vfs:app:main");
        assert_eq!(commit_time_ms(100, None), 100);
        assert_eq!(commit_time_ms(100, Some(50)), 100);
        assert_eq!(commit_time_ms(100, Some(100)), 101);
        assert_eq!(commit_time_ms(100, Some(200)), 201);
        assert_eq!(commit_time_ms(0, Some(i64::MAX)), i64::MAX);
    }
}
