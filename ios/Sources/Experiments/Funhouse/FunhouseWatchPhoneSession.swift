import Foundation

/// Pure validator that rejects stale or out-of-order Watch commands so queued
/// `WCSession` deliveries can never trigger surprise delayed captures.
struct FunhouseWatchCommandValidator: Sendable {
    let maxAgeSeconds: TimeInterval
    private(set) var lastAcceptedSentAt: Date = .distantPast

    init(maxAgeSeconds: TimeInterval = 15) {
        self.maxAgeSeconds = maxAgeSeconds
    }

    mutating func shouldAccept(_ command: FunhouseWatchCommand, now: Date = Date()) -> Bool {
        let age = now.timeIntervalSince(command.sentAt)
        guard age <= maxAgeSeconds else { return false }
        guard command.sentAt >= lastAcceptedSentAt else { return false }
        lastAcceptedSentAt = command.sentAt
        return true
    }
}

/// Phone-side WatchConnectivity bridge for Funhouse.
/// Pushes active/filter/timer state to the Playground Watch companion and
/// forwards remote filter switches & photo shutter commands back to `FunhouseSession`.
@MainActor
final class FunhouseWatchPhoneSession {
    static let shared = FunhouseWatchPhoneSession()

    var onCommand: ((FunhouseWatchCommand) -> Void)?

    private let connectivity = PlaygroundWatchConnectivity.shared
    private var latestState: FunhouseWatchState = .inactive
    private var commandValidator = FunhouseWatchCommandValidator()

    private init() {
        connectivity.register(
            id: "funhouse",
            observer: .init(
                onActivation: { [weak self] _ in
                    self?.flushLatestState()
                },
                onReachabilityChanged: { [weak self] _ in
                    self?.flushLatestState()
                },
                onPayload: { [weak self] payload in
                    self?.handleIncoming(payload)
                }
            )
        )
    }

    var isWatchReachable: Bool {
        connectivity.isReachable
    }

    func send(_ state: FunhouseWatchState) {
        latestState = state
        flushLatestState()
    }

    private func flushLatestState() {
        guard connectivity.isActivated, connectivity.isPaired else { return }
        guard let data = try? JSONEncoder().encode(latestState),
              let json = try? JSONSerialization.jsonObject(with: data) as? [String: Any] else {
            return
        }
        connectivity.send(
            entries: [FunhouseWatchKeys.state: json],
            alsoTransferUserInfo: !latestState.isActive
        )
    }

    private func handleIncoming(_ payload: [String: Any]) {
        guard let json = payload[FunhouseWatchKeys.command],
              JSONSerialization.isValidJSONObject(json),
              let data = try? JSONSerialization.data(withJSONObject: json),
              let command = try? JSONDecoder().decode(FunhouseWatchCommand.self, from: data) else {
            return
        }
        guard commandValidator.shouldAccept(command) else { return }
        onCommand?(command)
    }
}
