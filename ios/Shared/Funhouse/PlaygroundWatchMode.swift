import Foundation

/// Active experience displayed by the Playground Apple Watch companion.
/// Only shows Ride Monitor while a ride is active, Funhouse while Funhouse is
/// active, and an idle Playground screen otherwise.
enum PlaygroundWatchMode: Equatable, Sendable {
    case idle
    case rideMonitor
    case funhouse

    static func resolve(
        rideIsActive: Bool,
        rideStartedAt: Date,
        funhouseIsActive: Bool,
        funhouseUpdatedAt: Date
    ) -> PlaygroundWatchMode {
        switch (rideIsActive, funhouseIsActive) {
        case (false, false):
            return .idle
        case (true, false):
            return .rideMonitor
        case (false, true):
            return .funhouse
        case (true, true):
            return funhouseUpdatedAt >= rideStartedAt ? .funhouse : .rideMonitor
        }
    }
}
