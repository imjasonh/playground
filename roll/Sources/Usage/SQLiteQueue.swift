import Foundation
import SQLite3

private let SQLITE_TRANSIENT = unsafeBitCast(-1, to: sqlite3_destructor_type.self)

/// Lightweight local SQLite3 ring buffer & outbound queue backed by system `libsqlite3`.
/// Zero external dependencies. Retains and flushes unsynced points up to 24 hours old.
final class SQLiteQueue: @unchecked Sendable {
    static let maxRetentionSeconds: TimeInterval = 24 * 60 * 60
    static let maxRowCount: Int = 10_000

    private let dbURL: URL
    private let queue = DispatchQueue(label: "com.antigravity.monitor.sqlite")
    private var db: OpaquePointer?

    init(databaseURL: URL? = nil) throws {
        if let databaseURL {
            self.dbURL = databaseURL
        } else {
            let appSupport = FileManager.default.urls(for: .applicationSupportDirectory, in: .userDomainMask).first
                ?? URL(fileURLWithPath: NSHomeDirectory()).appendingPathComponent("Library/Application Support")
            let dir = appSupport.appendingPathComponent("AntigravityMonitor", isDirectory: true)
            try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
            self.dbURL = dir.appendingPathComponent("usage_queue.sqlite")
        }
        try openAndMigrate()
    }

    deinit {
        if let db {
            sqlite3_close(db)
        }
    }

    private func openAndMigrate() throws {
        try queue.sync {
            let flags = SQLITE_OPEN_CREATE | SQLITE_OPEN_READWRITE | SQLITE_OPEN_FULLMUTEX
            let rc = sqlite3_open_v2(dbURL.path, &db, flags, nil)
            guard rc == SQLITE_OK, let db else {
                let msg = db.map { String(cString: sqlite3_errmsg($0)) } ?? "Unknown SQLite error"
                if let db {
                    sqlite3_close(db)
                    self.db = nil
                }
                throw SQLiteQueueError.openFailed(msg)
            }

            let ddl = """
            PRAGMA journal_mode = WAL;
            CREATE TABLE IF NOT EXISTS usage_samples (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                ts REAL NOT NULL,
                model_group TEXT NOT NULL,
                window TEXT NOT NULL,
                remaining_ratio REAL NOT NULL,
                reset_at REAL,
                synced INTEGER NOT NULL DEFAULT 0
            );
            CREATE INDEX IF NOT EXISTS idx_usage_samples_synced_ts
                ON usage_samples (synced, ts);
            """
            var errMsg: UnsafeMutablePointer<CChar>?
            if sqlite3_exec(db, ddl, nil, nil, &errMsg) != SQLITE_OK {
                let message = errMsg.map { String(cString: $0) } ?? "DDL failed"
                sqlite3_free(errMsg)
                throw SQLiteQueueError.executionFailed(message)
            }
        }
    }

    /// Inserts a snapshot's buckets and prunes stale/overflow rows.
    func enqueue(buckets: [QuotaBucket], timestamp: Date = Date()) throws {
        try queue.sync {
            guard let db else { throw SQLiteQueueError.notOpen }

            let sql = """
            INSERT INTO usage_samples (ts, model_group, window, remaining_ratio, reset_at, synced)
            VALUES (?, ?, ?, ?, ?, 0);
            """
            var stmt: OpaquePointer?
            guard sqlite3_prepare_v2(db, sql, -1, &stmt, nil) == SQLITE_OK, let stmt else {
                throw SQLiteQueueError.executionFailed(String(cString: sqlite3_errmsg(db)))
            }
            defer { sqlite3_finalize(stmt) }

            let tsEpoch = timestamp.timeIntervalSince1970
            guard sqlite3_exec(db, "BEGIN TRANSACTION;", nil, nil, nil) == SQLITE_OK else {
                throw SQLiteQueueError.executionFailed(String(cString: sqlite3_errmsg(db)))
            }
            for bucket in buckets {
                sqlite3_reset(stmt)
                sqlite3_clear_bindings(stmt)
                sqlite3_bind_double(stmt, 1, tsEpoch)
                sqlite3_bind_text(stmt, 2, bucket.modelGroup, -1, SQLITE_TRANSIENT)
                sqlite3_bind_text(stmt, 3, bucket.window, -1, SQLITE_TRANSIENT)
                sqlite3_bind_double(stmt, 4, bucket.remainingRatio)
                if let resetAt = bucket.resetAt {
                    sqlite3_bind_double(stmt, 5, resetAt.timeIntervalSince1970)
                } else {
                    sqlite3_bind_null(stmt, 5)
                }
                if sqlite3_step(stmt) != SQLITE_DONE {
                    sqlite3_exec(db, "ROLLBACK;", nil, nil, nil)
                    throw SQLiteQueueError.executionFailed(String(cString: sqlite3_errmsg(db)))
                }
            }
            guard sqlite3_exec(db, "COMMIT;", nil, nil, nil) == SQLITE_OK else {
                sqlite3_exec(db, "ROLLBACK;", nil, nil, nil)
                throw SQLiteQueueError.executionFailed(String(cString: sqlite3_errmsg(db)))
            }

            try pruneUnlocked(db: db, now: timestamp)
        }
    }

    /// Returns up to `limit` unsynced samples that are within the 24h retention window.
    func fetchPendingBatch(limit: Int = 200, now: Date = Date()) throws -> [UsageSample] {
        try queue.sync {
            guard let db else { throw SQLiteQueueError.notOpen }
            try pruneUnlocked(db: db, now: now)

            let cutoff = now.timeIntervalSince1970 - Self.maxRetentionSeconds
            let sql = """
            SELECT id, ts, model_group, window, remaining_ratio, reset_at, synced
            FROM usage_samples
            WHERE synced = 0 AND ts >= ?
            ORDER BY ts ASC
            LIMIT ?;
            """
            var stmt: OpaquePointer?
            guard sqlite3_prepare_v2(db, sql, -1, &stmt, nil) == SQLITE_OK, let stmt else {
                throw SQLiteQueueError.executionFailed(String(cString: sqlite3_errmsg(db)))
            }
            defer { sqlite3_finalize(stmt) }

            sqlite3_bind_double(stmt, 1, cutoff)
            sqlite3_bind_int(stmt, 2, Int32(max(1, min(limit, 200))))

            var rows: [UsageSample] = []
            while sqlite3_step(stmt) == SQLITE_ROW {
                let id = sqlite3_column_int64(stmt, 0)
                let ts = Date(timeIntervalSince1970: sqlite3_column_double(stmt, 1))
                let modelGroup = sqlite3_column_text(stmt, 2).map { String(cString: $0) } ?? ""
                let window = sqlite3_column_text(stmt, 3).map { String(cString: $0) } ?? ""
                let remaining = sqlite3_column_double(stmt, 4)
                let resetAt: Date? = sqlite3_column_type(stmt, 5) == SQLITE_NULL
                    ? nil
                    : Date(timeIntervalSince1970: sqlite3_column_double(stmt, 5))
                let synced = sqlite3_column_int(stmt, 6) != 0

                rows.append(
                    UsageSample(
                        id: id,
                        ts: ts,
                        modelGroup: modelGroup,
                        window: window,
                        remainingRatio: remaining,
                        resetAt: resetAt,
                        synced: synced
                    )
                )
            }
            return rows
        }
    }

    func markSynced(ids: [Int64]) throws {
        guard !ids.isEmpty else { return }
        try queue.sync {
            guard let db else { throw SQLiteQueueError.notOpen }
            let placeholders = ids.map { _ in "?" }.joined(separator: ",")
            let sql = "UPDATE usage_samples SET synced = 1 WHERE id IN (\(placeholders));"
            var stmt: OpaquePointer?
            guard sqlite3_prepare_v2(db, sql, -1, &stmt, nil) == SQLITE_OK, let stmt else {
                throw SQLiteQueueError.executionFailed(String(cString: sqlite3_errmsg(db)))
            }
            defer { sqlite3_finalize(stmt) }

            for (index, id) in ids.enumerated() {
                sqlite3_bind_int64(stmt, Int32(index + 1), id)
            }
            guard sqlite3_step(stmt) == SQLITE_DONE else {
                throw SQLiteQueueError.executionFailed(String(cString: sqlite3_errmsg(db)))
            }
        }
    }

    func pendingCount(now: Date = Date()) -> Int {
        (try? queue.sync {
            guard let db else { return 0 }
            let cutoff = now.timeIntervalSince1970 - Self.maxRetentionSeconds
            let sql = "SELECT COUNT(*) FROM usage_samples WHERE synced = 0 AND ts >= ?;"
            var stmt: OpaquePointer?
            guard sqlite3_prepare_v2(db, sql, -1, &stmt, nil) == SQLITE_OK, let stmt else {
                return 0
            }
            defer { sqlite3_finalize(stmt) }
            sqlite3_bind_double(stmt, 1, cutoff)
            if sqlite3_step(stmt) == SQLITE_ROW {
                return Int(sqlite3_column_int64(stmt, 0))
            }
            return 0
        }) ?? 0
    }

    private func pruneUnlocked(db: OpaquePointer, now: Date) throws {
        let cutoff = now.timeIntervalSince1970 - Self.maxRetentionSeconds
        var stmt: OpaquePointer?
        if sqlite3_prepare_v2(db, "DELETE FROM usage_samples WHERE ts < ?;", -1, &stmt, nil) == SQLITE_OK, let stmt {
            defer { sqlite3_finalize(stmt) }
            sqlite3_bind_double(stmt, 1, cutoff)
            sqlite3_step(stmt)
        }

        // Enforce ring buffer row cap (delete oldest rows first).
        let capSQL = """
        DELETE FROM usage_samples
        WHERE id NOT IN (
            SELECT id FROM usage_samples ORDER BY ts DESC LIMIT ?
        );
        """
        var capStmt: OpaquePointer?
        if sqlite3_prepare_v2(db, capSQL, -1, &capStmt, nil) == SQLITE_OK, let capStmt {
            defer { sqlite3_finalize(capStmt) }
            sqlite3_bind_int(capStmt, 1, Int32(Self.maxRowCount))
            sqlite3_step(capStmt)
        }
    }
}

enum SQLiteQueueError: LocalizedError {
    case openFailed(String)
    case executionFailed(String)
    case notOpen

    var errorDescription: String? {
        switch self {
        case .openFailed(let msg): return "SQLite open failed: \(msg)"
        case .executionFailed(let msg): return "SQLite error: \(msg)"
        case .notOpen: return "SQLite database is not open."
        }
    }
}
