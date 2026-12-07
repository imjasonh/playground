import Foundation
import WatchConnectivity

/// Shared iPhone-side `WCSession` hub so multiple experiments (Ride Monitor,
/// Funhouse, and future companions) can communicate with the single embedded
/// Apple Watch app without overwriting each other's delegate or
/// `applicationContext` dictionary.
@MainActor
final class PlaygroundWatchConnectivity: NSObject {
    static let shared = PlaygroundWatchConnectivity()

    struct Observer {
        var onActivation: (@MainActor (WCSession) -> Void)?
        var onReachabilityChanged: (@MainActor (Bool) -> Void)?
        var onPayload: (@MainActor ([String: Any]) -> Void)?
    }

    private var session: WCSession?
    private var observers: [String: Observer] = [:]
    /// Merged latest applicationContext keys across all experiments so an
    /// update from Funhouse never erases Ride Monitor's snapshot (and vice versa).
    private var mergedContext: [String: Any] = [:]

    private override init() {
        super.init()
        guard WCSession.isSupported() else { return }
        let session = WCSession.default
        self.session = session
        session.delegate = self
        session.activate()
    }

    var isPaired: Bool {
        session?.isPaired ?? false
    }

    var isReachable: Bool {
        session?.isReachable ?? false
    }

    var isActivated: Bool {
        session?.activationState == .activated
    }

    func register(id: String, observer: Observer) {
        observers[id] = observer
        if let session, session.activationState == .activated {
            observer.onActivation?(session)
            if !session.receivedApplicationContext.isEmpty {
                observer.onPayload?(session.receivedApplicationContext)
            }
        }
    }

    /// Merge `entries` into the shared application context and push to Watch.
    /// Also sends an immediate `sendMessage` when reachable, and optionally
    /// queues a `transferUserInfo` for guaranteed delivery.
    @discardableResult
    func send(
        entries: [String: Any],
        alsoTransferUserInfo: Bool = false,
        onError: ((Error) -> Void)? = nil
    ) -> Bool {
        guard let session, session.activationState == .activated, session.isPaired else {
            return false
        }
        for (key, value) in entries {
            mergedContext[key] = value
        }
        do {
            try session.updateApplicationContext(mergedContext)
        } catch {
            onError?(error)
        }
        if session.isReachable {
            session.sendMessage(entries, replyHandler: nil, errorHandler: { error in
                onError?(error)
            })
        }
        if alsoTransferUserInfo {
            session.transferUserInfo(entries)
        }
        return true
    }
}

extension PlaygroundWatchConnectivity: WCSessionDelegate {
    nonisolated func session(
        _ session: WCSession,
        activationDidCompleteWith activationState: WCSessionActivationState,
        error: Error?
    ) {
        Task { @MainActor in
            guard activationState == .activated else { return }
            let context = session.receivedApplicationContext
            for observer in self.observers.values {
                observer.onActivation?(session)
                if !context.isEmpty {
                    observer.onPayload?(context)
                }
            }
        }
    }

    nonisolated func sessionDidBecomeInactive(_ session: WCSession) {}

    nonisolated func sessionDidDeactivate(_ session: WCSession) {
        session.activate()
    }

    nonisolated func sessionReachabilityDidChange(_ session: WCSession) {
        let reachable = session.isReachable
        Task { @MainActor in
            for observer in self.observers.values {
                observer.onReachabilityChanged?(reachable)
            }
        }
    }

    nonisolated func session(_ session: WCSession, didReceiveApplicationContext applicationContext: [String: Any]) {
        Task { @MainActor in
            for observer in self.observers.values {
                observer.onPayload?(applicationContext)
            }
        }
    }

    nonisolated func session(_ session: WCSession, didReceiveMessage message: [String: Any]) {
        Task { @MainActor in
            for observer in self.observers.values {
                observer.onPayload?(message)
            }
        }
    }

    nonisolated func session(_ session: WCSession, didReceiveUserInfo userInfo: [String: Any] = [:]) {
        Task { @MainActor in
            for observer in self.observers.values {
                observer.onPayload?(userInfo)
            }
        }
    }
}
