import Foundation
import Combine

@MainActor
final class AppSettings: ObservableObject {
    private enum Keys {
        static let gcpProjectID = "gcp_project_id"
        static let gcpLocation = "gcp_location"
        static let gcpExportEnabled = "gcp_export_enabled"
        static let agyPath = "agy_path"
        static let gcloudPath = "gcloud_path"
        static let pollIntervalMinutes = "poll_interval_minutes"
        static let notificationsEnabled = "notifications_enabled"
        static let notifyExhaustedRecovery = "notify_exhausted_recovery"
        static let notifyEarlyReset = "notify_early_reset"
        static let useMockFixture = "use_mock_fixture"
        static let mockFixturePath = "mock_fixture_path"
    }

    private let defaults: UserDefaults

    @Published var gcpProjectID: String {
        didSet { defaults.set(gcpProjectID, forKey: Keys.gcpProjectID) }
    }

    @Published var gcpLocation: String {
        didSet { defaults.set(gcpLocation, forKey: Keys.gcpLocation) }
    }

    @Published var gcpExportEnabled: Bool {
        didSet { defaults.set(gcpExportEnabled, forKey: Keys.gcpExportEnabled) }
    }

    @Published var agyPath: String {
        didSet { defaults.set(agyPath, forKey: Keys.agyPath) }
    }

    @Published var gcloudPath: String {
        didSet { defaults.set(gcloudPath, forKey: Keys.gcloudPath) }
    }

    /// Default polling interval in minutes when no bucket is exhausted & near reset.
    @Published var pollIntervalMinutes: Double {
        didSet {
            let clamped = max(1.0, min(60.0, pollIntervalMinutes))
            if clamped != pollIntervalMinutes {
                pollIntervalMinutes = clamped
            } else {
                defaults.set(pollIntervalMinutes, forKey: Keys.pollIntervalMinutes)
            }
        }
    }

    @Published var notificationsEnabled: Bool {
        didSet { defaults.set(notificationsEnabled, forKey: Keys.notificationsEnabled) }
    }

    @Published var notifyExhaustedRecovery: Bool {
        didSet { defaults.set(notifyExhaustedRecovery, forKey: Keys.notifyExhaustedRecovery) }
    }

    @Published var notifyEarlyReset: Bool {
        didSet { defaults.set(notifyEarlyReset, forKey: Keys.notifyEarlyReset) }
    }

    @Published var useMockFixture: Bool {
        didSet { defaults.set(useMockFixture, forKey: Keys.useMockFixture) }
    }

    @Published var mockFixturePath: String {
        didSet { defaults.set(mockFixturePath, forKey: Keys.mockFixturePath) }
    }

    init(defaults: UserDefaults = .standard) {
        self.defaults = defaults
        defaults.register(defaults: [
            Keys.gcpProjectID: "",
            Keys.gcpLocation: "global",
            Keys.gcpExportEnabled: false,
            Keys.agyPath: "agy",
            Keys.gcloudPath: "gcloud",
            Keys.pollIntervalMinutes: 5.0,
            Keys.notificationsEnabled: true,
            Keys.notifyExhaustedRecovery: true,
            Keys.notifyEarlyReset: true,
            Keys.useMockFixture: false,
            Keys.mockFixturePath: "fixtures/sample_usage.json"
        ])

        self.gcpProjectID = defaults.string(forKey: Keys.gcpProjectID) ?? ""
        self.gcpLocation = defaults.string(forKey: Keys.gcpLocation) ?? "global"
        self.gcpExportEnabled = defaults.bool(forKey: Keys.gcpExportEnabled)
        self.agyPath = defaults.string(forKey: Keys.agyPath) ?? "agy"
        self.gcloudPath = defaults.string(forKey: Keys.gcloudPath) ?? "gcloud"
        self.pollIntervalMinutes = max(1.0, defaults.double(forKey: Keys.pollIntervalMinutes))
        self.notificationsEnabled = defaults.bool(forKey: Keys.notificationsEnabled)
        self.notifyExhaustedRecovery = defaults.bool(forKey: Keys.notifyExhaustedRecovery)
        self.notifyEarlyReset = defaults.bool(forKey: Keys.notifyEarlyReset)
        self.useMockFixture = defaults.bool(forKey: Keys.useMockFixture)
        self.mockFixturePath = defaults.string(forKey: Keys.mockFixturePath) ?? "fixtures/sample_usage.json"
    }

    /// Computes next poll interval in seconds.
    /// Uses 1 minute when any bucket is at 0% and within 5 minutes of its `reset_at`.
    func effectivePollIntervalSeconds(for buckets: [QuotaBucket], now: Date = Date()) -> TimeInterval {
        let fastPollWindow: TimeInterval = 5 * 60
        let needsFastPoll = buckets.contains { bucket in
            guard bucket.isExhausted, let resetAt = bucket.resetAt else { return false }
            let secondsUntilReset = resetAt.timeIntervalSince(now)
            return secondsUntilReset <= fastPollWindow && secondsUntilReset >= -120
        }
        return needsFastPoll ? 60 : max(60, pollIntervalMinutes * 60)
    }
}
