import Foundation

enum ModelGroup: String, CaseIterable, Codable, Sendable {
    case gemini = "gemini"
    case claudeGPT = "claude_gpt"

    var displayName: String {
        switch self {
        case .gemini:
            return "Gemini"
        case .claudeGPT:
            return "Claude / GPT"
        }
    }
}

enum QuotaWindow: String, CaseIterable, Codable, Sendable {
    case fiveHour = "5h"
    case weekly = "weekly"

    var displayName: String {
        switch self {
        case .fiveHour:
            return "5h"
        case .weekly:
            return "Weekly"
        }
    }
}

struct BucketKey: Hashable, Sendable {
    let modelGroup: String
    let window: String
}

/// Normalized quota bucket used internally across UI, notifier, SQLite, and GCP exporter.
struct QuotaBucket: Identifiable, Codable, Equatable, Sendable {
    var id: String { "\(modelGroup):\(window)" }

    let modelGroup: String
    let window: String
    /// Remaining quota ratio in range [0.0, 1.0].
    let remainingRatio: Double
    /// Expected reset timestamp if reported by `agy usage --json`.
    let resetAt: Date?

    var isExhausted: Bool {
        remainingRatio <= 0.0001
    }

    var percentageString: String {
        String(format: "%.0f%%", max(0, min(1, remainingRatio)) * 100)
    }

    var displayTitle: String {
        let group = ModelGroup(rawValue: modelGroup)?.displayName ?? modelGroup
        let win = QuotaWindow(rawValue: window)?.displayName ?? window
        return "\(group) · \(win)"
    }

    enum CodingKeys: String, CodingKey {
        case modelGroup = "model_group"
        case window
        case remainingRatio = "remaining_ratio"
        case resetAt = "reset_at"
    }
}

/// Payload expected from `agy usage --json` (see HANDOFF.md to verify against live CLI output).
///
/// TODO(verify-schema): Confirm exact top-level keys, nesting, enum strings (`model_group`, `window`),
/// whether remaining quota is a ratio (0..1) or percentage (0..100), and timestamp format (ISO8601 vs epoch).
struct UsagePayload: Codable, Sendable {
    let collectedAt: Date?
    let source: String?
    let buckets: [QuotaBucket]

    enum CodingKeys: String, CodingKey {
        case collectedAt = "collected_at"
        case source
        case buckets
    }
}

struct UsageSample: Sendable, Equatable {
    let id: Int64?
    let ts: Date
    let modelGroup: String
    let window: String
    let remainingRatio: Double
    let resetAt: Date?
    let synced: Bool
}

enum ResetEventKind: String, Sendable {
    case exhaustedToAvailable = "exhausted_to_available"
    case earlyReset = "early_reset"
}

struct ResetEvent: Sendable {
    let modelGroup: String
    let window: String
    let kind: ResetEventKind
    let previousRatio: Double
    let newRatio: Double
    let previousResetAt: Date?
    let detectedAt: Date
}

enum CollectorError: LocalizedError, Sendable {
    case cliNotFound(path: String)
    case notAuthenticated(details: String)
    case nonZeroExit(code: Int32, stderr: String)
    case invalidJSON(details: String)
    case fixtureNotFound(path: String)
    case timeout(seconds: TimeInterval)

    var errorDescription: String? {
        switch self {
        case .cliNotFound(let path):
            return "agy CLI not found at '\(path)'. Configure the path in Settings."
        case .notAuthenticated(let details):
            return "agy CLI appears signed out: \(details)"
        case .nonZeroExit(let code, let stderr):
            let trimmed = stderr.trimmingCharacters(in: .whitespacesAndNewlines)
            return trimmed.isEmpty
                ? "agy exited with status \(code)."
                : "agy exited with status \(code): \(trimmed)"
        case .invalidJSON(let details):
            return "Failed to parse agy usage JSON: \(details)"
        case .fixtureNotFound(let path):
            return "Mock fixture not found at '\(path)'."
        case .timeout(let seconds):
            return "agy usage --json timed out after \(Int(seconds))s."
        }
    }
}

enum PollStatus: Equatable, Sendable {
    case idle
    case polling
    case success(Date)
    case failure(String, Date)

    var summaryText: String {
        switch self {
        case .idle:
            return "Not polled yet"
        case .polling:
            return "Polling…"
        case .success(let date):
            return "Last poll: \(Self.timeFormatter.string(from: date))"
        case .failure(let message, let date):
            return "Error (\(Self.timeFormatter.string(from: date))): \(message)"
        }
    }

    private static let timeFormatter: DateFormatter = {
        let df = DateFormatter()
        df.dateStyle = .none
        df.timeStyle = .medium
        return df
    }()
}
