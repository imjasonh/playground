import Foundation

/// WatchConnectivity payload keys shared between the iPhone host and Watch companion.
enum FunhouseWatchKeys {
    static let state = "funhouseState"
    static let command = "funhouseCommand"
}

/// Phone-to-Watch state snapshot for Funhouse.
struct FunhouseWatchState: Codable, Equatable, Sendable {
    var isActive: Bool
    var selectedFilterID: String
    var countdownSeconds: Int
    var savedPhotoCount: Int
    var lastEventMessage: String?
    var isExternalDisplayConnected: Bool
    var updatedAt: Date

    static let inactive = FunhouseWatchState(
        isActive: false,
        selectedFilterID: FunhouseFilter.wavy.rawValue,
        countdownSeconds: 0,
        savedPhotoCount: 0,
        lastEventMessage: nil,
        isExternalDisplayConnected: false,
        updatedAt: .distantPast
    )

    var selectedFilter: FunhouseFilter {
        FunhouseFilter(rawValue: selectedFilterID) ?? .normal
    }
}

/// Watch-to-Phone remote control command for Funhouse.
struct FunhouseWatchCommand: Codable, Equatable, Sendable {
    enum Action: String, Codable, Sendable {
        case selectFilter
        case capturePhoto
        case toggleCountdown
    }

    var action: Action
    var filterID: String?
    var sentAt: Date

    static func selectFilter(_ filter: FunhouseFilter, sentAt: Date = Date()) -> FunhouseWatchCommand {
        FunhouseWatchCommand(action: .selectFilter, filterID: filter.rawValue, sentAt: sentAt)
    }

    static func capturePhoto(sentAt: Date = Date()) -> FunhouseWatchCommand {
        FunhouseWatchCommand(action: .capturePhoto, filterID: nil, sentAt: sentAt)
    }

    static func toggleCountdown(sentAt: Date = Date()) -> FunhouseWatchCommand {
        FunhouseWatchCommand(action: .toggleCountdown, filterID: nil, sentAt: sentAt)
    }
}
