import Foundation
import Combine

@MainActor
final class MonitorViewModel: ObservableObject {
    @Published private(set) var buckets: [QuotaBucket] = []
    @Published private(set) var pollStatus: PollStatus = .idle
    @Published private(set) var pendingQueueCount: Int = 0
    @Published private(set) var lastExportStatus: String = "Export disabled"
    @Published private(set) var isRefreshing: Bool = false

    let settings: AppSettings
    private let collector = UsageCollector()
    private let notifier = ResetNotifier()
    private let exporter = GCPMetricsExporter()
    private let sqliteQueue: SQLiteQueue?
    private var pollTask: Task<Void, Never>?

    init(settings: AppSettings) {
        self.settings = settings
        do {
            self.sqliteQueue = try SQLiteQueue()
            self.pendingQueueCount = self.sqliteQueue?.pendingCount() ?? 0
        } catch {
            self.sqliteQueue = nil
            self.lastExportStatus = "SQLite unavailable: \(error.localizedDescription)"
        }
    }

    func start() {
        guard pollTask == nil else { return }
        pollTask = Task { [weak self] in
            guard let self else { return }
            await self.notifier.requestAuthorizationIfNeeded()
            while !Task.isCancelled {
                await self.refreshNow()
                let sleepSeconds = self.settings.effectivePollIntervalSeconds(for: self.buckets)
                try? await Task.sleep(nanoseconds: UInt64(sleepSeconds * 1_000_000_000))
            }
        }
    }

    func stop() {
        pollTask?.cancel()
        pollTask = nil
    }

    func refreshNow() async {
        guard !isRefreshing else { return }
        isRefreshing = true
        pollStatus = .polling
        defer { isRefreshing = false }

        let now = Date()
        do {
            let payload = try await collector.collect(
                agyPath: settings.agyPath,
                useMockFixture: settings.useMockFixture,
                mockFixturePath: settings.mockFixturePath
            )

            // Keep canonical ordering: gemini (5h, weekly), claude_gpt (5h, weekly).
            let sorted = Self.sortBuckets(payload.buckets)
            self.buckets = sorted
            self.pollStatus = .success(now)

            // 1. Evaluate edge-triggered notifications.
            let resetEvents = notifier.evaluate(
                buckets: sorted,
                now: now,
                notificationsEnabled: settings.notificationsEnabled,
                notifyExhaustedRecovery: settings.notifyExhaustedRecovery,
                notifyEarlyReset: settings.notifyEarlyReset
            )

            // 2. Buffer snapshot locally in SQLite3 ring buffer.
            if let sqliteQueue {
                do {
                    try sqliteQueue.enqueue(buckets: sorted, timestamp: payload.collectedAt ?? now)
                    pendingQueueCount = sqliteQueue.pendingCount(now: now)
                } catch {
                    lastExportStatus = "Queue write error: \(error.localizedDescription)"
                }
            }

            // 3. Flush buffered samples & reset events to GCP if configured.
            await flushToGCP(resetEvents: resetEvents, now: now)
        } catch {
            // Never overwrite existing UI buckets with fake 0% / 100% values.
            pollStatus = .failure(error.localizedDescription, now)
            print("[MonitorViewModel] Poll failed: \(error.localizedDescription)")
        }
    }

    private func flushToGCP(resetEvents: [ResetEvent], now: Date) async {
        guard settings.gcpExportEnabled else {
            lastExportStatus = "Export disabled"
            return
        }
        guard !settings.gcpProjectID.trimmingCharacters(in: .whitespacesAndNewlines).isEmpty else {
            lastExportStatus = "Set GCP Project ID in Settings"
            return
        }

        do {
            if let sqliteQueue {
                while true {
                    let batch = try sqliteQueue.fetchPendingBatch(limit: GCPMetricsExporter.maxBatchSize, now: now)
                    if batch.isEmpty { break }
                    let syncedIDs = try await exporter.exportSamples(
                        batch,
                        projectID: settings.gcpProjectID,
                        location: settings.gcpLocation,
                        gcloudPath: settings.gcloudPath,
                        now: now
                    )
                    try sqliteQueue.markSynced(ids: syncedIDs)
                    pendingQueueCount = sqliteQueue.pendingCount(now: now)
                    if batch.count < GCPMetricsExporter.maxBatchSize { break }
                }
            }

            if !resetEvents.isEmpty {
                try await exporter.exportResetEvents(
                    resetEvents,
                    projectID: settings.gcpProjectID,
                    location: settings.gcpLocation,
                    gcloudPath: settings.gcloudPath
                )
            }

            lastExportStatus = "Synced (\(pendingQueueCount) queued)"
        } catch {
            lastExportStatus = "Export error: \(error.localizedDescription)"
            pendingQueueCount = sqliteQueue?.pendingCount(now: now) ?? 0
            print("[MonitorViewModel] GCP export failed: \(error.localizedDescription)")
        }
    }

    var menuBarLabel: String {
        guard !buckets.isEmpty else { return "AGY" }
        if let lowest = buckets.min(by: { $0.remainingRatio < $1.remainingRatio }) {
            return lowest.percentageString
        }
        return "AGY"
    }

    var menuBarIconName: String {
        if case .failure = pollStatus {
            return "exclamationmark.triangle"
        }
        if buckets.contains(where: \.isExhausted) {
            return "gauge.low"
        }
        return "gauge.medium"
    }

    private static func sortBuckets(_ buckets: [QuotaBucket]) -> [QuotaBucket] {
        let groupRank: [String: Int] = [
            ModelGroup.gemini.rawValue: 0,
            ModelGroup.claudeGPT.rawValue: 1
        ]
        let windowRank: [String: Int] = [
            QuotaWindow.fiveHour.rawValue: 0,
            QuotaWindow.weekly.rawValue: 1
        ]
        return buckets.sorted { lhs, rhs in
            let lg = groupRank[lhs.modelGroup] ?? 99
            let rg = groupRank[rhs.modelGroup] ?? 99
            if lg != rg { return lg < rg }
            let lw = windowRank[lhs.window] ?? 99
            let rw = windowRank[rhs.window] ?? 99
            if lw != rw { return lw < rw }
            return lhs.id < rhs.id
        }
    }
}
