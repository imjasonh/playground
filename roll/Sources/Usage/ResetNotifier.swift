import Foundation
import UserNotifications

/// Edge-triggered notification manager.
/// Fires ONLY when a bucket:
///   1. Transitions from exhausted (0%) to available (> 0%), OR
///   2. Jumps upward meaningfully before its previously expected `reset_at`
///      (catching unexpected global or holiday resets).
@MainActor
final class ResetNotifier {
    private var previousState: [BucketKey: QuotaBucket] = [:]
    private var scheduledResetDates: [BucketKey: Date] = [:]
    private let epsilon = 0.0001
    private let earlyJumpThreshold = 0.05
    private let earlyWindowMarginSeconds: TimeInterval = 60

    private var canUseUserNotifications: Bool {
        Bundle.main.bundleURL.pathExtension == "app" && Bundle.main.bundleIdentifier != nil
    }

    func requestAuthorizationIfNeeded() async {
        guard canUseUserNotifications else {
            print("[ResetNotifier] Running outside an .app bundle; local notifications disabled (reset events still logged).")
            return
        }
        do {
            _ = try await UNUserNotificationCenter.current().requestAuthorization(options: [.alert, .sound])
        } catch {
            print("[ResetNotifier] Notification authorization failed: \(error.localizedDescription)")
        }
    }

    /// Evaluates new buckets against previous state and returns all detected `ResetEvent`s.
    /// Sends macOS notifications according to user settings.
    @discardableResult
    func evaluate(
        buckets: [QuotaBucket],
        now: Date = Date(),
        notificationsEnabled: Bool,
        notifyExhaustedRecovery: Bool,
        notifyEarlyReset: Bool
    ) -> [ResetEvent] {
        var events: [ResetEvent] = []

        for bucket in buckets {
            let key = BucketKey(modelGroup: bucket.modelGroup, window: bucket.window)
            defer {
                previousState[key] = bucket
                syncScheduledResetNotification(
                    for: bucket,
                    key: key,
                    now: now,
                    enabled: notificationsEnabled && notifyExhaustedRecovery
                )
            }

            guard let prev = previousState[key] else {
                // First observation establishes baseline; never fire on startup.
                continue
            }

            let wasExhausted = prev.remainingRatio <= epsilon
            let isNowAvailable = bucket.remainingRatio > epsilon
            let jumpedUp = (bucket.remainingRatio - prev.remainingRatio) > earlyJumpThreshold
            let isBeforeExpectedReset: Bool = {
                guard let prevResetAt = prev.resetAt else { return false }
                return now.timeIntervalSince(prevResetAt) < -earlyWindowMarginSeconds
            }()

            let detectedKind: ResetEventKind?
            if wasExhausted && isNowAvailable {
                detectedKind = isBeforeExpectedReset ? .earlyReset : .exhaustedToAvailable
            } else if jumpedUp && isBeforeExpectedReset {
                detectedKind = .earlyReset
            } else {
                detectedKind = nil
            }

            guard let kind = detectedKind else { continue }

            let event = ResetEvent(
                modelGroup: bucket.modelGroup,
                window: bucket.window,
                kind: kind,
                previousRatio: prev.remainingRatio,
                newRatio: bucket.remainingRatio,
                previousResetAt: prev.resetAt,
                detectedAt: now
            )
            events.append(event)

            guard notificationsEnabled else { continue }
            switch kind {
            case .exhaustedToAvailable where notifyExhaustedRecovery:
                postNotification(
                    title: "Antigravity Quota Available",
                    body: "\(bucket.displayTitle) recovered from 0% to \(bucket.percentageString).",
                    identifier: "reset-\(bucket.id)-\(Int(now.timeIntervalSince1970))"
                )
            case .earlyReset where notifyEarlyReset:
                postNotification(
                    title: "Antigravity Early Reset Detected",
                    body: "\(bucket.displayTitle) jumped from \(prev.percentageString) to \(bucket.percentageString) before expected reset.",
                    identifier: "early-\(bucket.id)-\(Int(now.timeIntervalSince1970))"
                )
            default:
                break
            }
        }

        return events
    }

    private func syncScheduledResetNotification(
        for bucket: QuotaBucket,
        key: BucketKey,
        now: Date,
        enabled: Bool
    ) {
        let identifier = "scheduled-reset-\(bucket.id)"
        guard enabled,
              bucket.isExhausted,
              let resetAt = bucket.resetAt,
              resetAt.timeIntervalSince(now) > 1 else {
            if scheduledResetDates.removeValue(forKey: key) != nil, canUseUserNotifications {
                UNUserNotificationCenter.current().removePendingNotificationRequests(withIdentifiers: [identifier])
            }
            return
        }

        if let existing = scheduledResetDates[key], abs(existing.timeIntervalSince(resetAt)) < 1 {
            return
        }

        scheduledResetDates[key] = resetAt
        guard canUseUserNotifications else { return }

        let center = UNUserNotificationCenter.current()
        center.removePendingNotificationRequests(withIdentifiers: [identifier])

        let content = UNMutableNotificationContent()
        content.title = "Antigravity Quota Reset"
        content.body = "\(bucket.displayTitle) should be reset now."
        content.sound = .default

        let trigger = UNTimeIntervalNotificationTrigger(
            timeInterval: resetAt.timeIntervalSince(now),
            repeats: false
        )
        let request = UNNotificationRequest(identifier: identifier, content: content, trigger: trigger)
        center.add(request) { error in
            if let error {
                print("[ResetNotifier] Failed to schedule reset notification: \(error.localizedDescription)")
            }
        }
    }

    private func postNotification(title: String, body: String, identifier: String) {
        print("[ResetNotifier] \(title): \(body)")
        guard canUseUserNotifications else { return }

        let content = UNMutableNotificationContent()
        content.title = title
        content.body = body
        content.sound = .default

        let request = UNNotificationRequest(identifier: identifier, content: content, trigger: nil)
        UNUserNotificationCenter.current().add(request) { error in
            if let error {
                print("[ResetNotifier] Failed to deliver notification: \(error.localizedDescription)")
            }
        }
    }
}
