import SwiftUI
import WatchKit

/// Apple Watch remote control for Funhouse: spin the Digital Crown (or tap
/// arrows) to switch filters on iPhone / AirPlay TV, and tap the shutter button
/// (or Double Tap on Series 9 / Ultra 2+) to save a photo.
struct FunhouseWatchView: View {
    @EnvironmentObject private var receiver: RideWatchReceiver

    private let filters = FunhouseFilter.allCases
    @State private var crownIndex: Double = 0
    @State private var selectedIndex: Int = 0
    @State private var lastLocalSelectionAt: Date = .distantPast
    @State private var feedbackText: String?
    @State private var feedbackTask: Task<Void, Never>?

    private var currentFilter: FunhouseFilter {
        guard filters.indices.contains(selectedIndex) else { return .normal }
        return filters[selectedIndex]
    }

    var body: some View {
        VStack(spacing: 8) {
            HStack(spacing: 4) {
                if receiver.funhouseState.isExternalDisplayConnected {
                    Image(systemName: "tv.fill")
                        .font(.caption2)
                        .foregroundStyle(.green)
                        .accessibilityHidden(true)
                }
                Text(feedbackText ?? currentFilter.category.title)
                    .font(.caption2.weight(.semibold))
                    .foregroundStyle(feedbackText != nil ? .green : .secondary)
                    .lineLimit(1)
            }

            HStack(spacing: 4) {
                Button {
                    stepFilter(by: -1)
                } label: {
                    Image(systemName: "chevron.left")
                        .font(.body.weight(.semibold))
                        .frame(minWidth: 36, minHeight: 44)
                        .contentShape(Rectangle())
                }
                .buttonStyle(.plain)
                .accessibilityLabel("Previous filter")
                .accessibilityIdentifier("watchFunhousePrevFilter")

                VStack(spacing: 2) {
                    Image(systemName: currentFilter.symbolName)
                        .font(.title3)
                        .foregroundStyle(.yellow)
                        .accessibilityHidden(true)
                    Text(currentFilter.shortTitle)
                        .font(.headline)
                        .lineLimit(1)
                        .minimumScaleFactor(0.75)
                }
                .frame(maxWidth: .infinity)
                .accessibilityElement(children: .combine)
                .accessibilityLabel("Filter: \(currentFilter.title)")
                .accessibilityIdentifier("watchFunhouseFilterName")

                Button {
                    stepFilter(by: 1)
                } label: {
                    Image(systemName: "chevron.right")
                        .font(.body.weight(.semibold))
                        .frame(minWidth: 36, minHeight: 44)
                        .contentShape(Rectangle())
                }
                .buttonStyle(.plain)
                .accessibilityLabel("Next filter")
                .accessibilityIdentifier("watchFunhouseNextFilter")
            }

            HStack(spacing: 8) {
                shutterButton

                Button {
                    WKInterfaceDevice.current().play(.click)
                    receiver.sendFunhouseCommand(.toggleCountdown())
                } label: {
                    VStack(spacing: 1) {
                        Image(systemName: "timer")
                            .font(.caption)
                            .accessibilityHidden(true)
                        Text(receiver.funhouseState.countdownSeconds > 0 ? "3s" : "Off")
                            .font(.caption2.weight(.semibold))
                    }
                    .frame(width: 44, height: 44)
                }
                .buttonStyle(.bordered)
                .tint(receiver.funhouseState.countdownSeconds > 0 ? .yellow : .gray)
                .accessibilityLabel(
                    receiver.funhouseState.countdownSeconds > 0
                        ? "Turn off 3 second timer"
                        : "Turn on 3 second timer"
                )
                .accessibilityIdentifier("watchFunhouseTimerButton")
            }
        }
        .padding(.horizontal, 4)
        .focusable(true)
        .digitalCrownRotation(
            $crownIndex,
            from: 0,
            through: Double(max(0, filters.count - 1)),
            by: 1.0,
            sensitivity: .medium,
            isContinuous: true,
            isHapticFeedbackEnabled: true
        )
        .onAppear {
            syncSelectionFromPhone(receiver.funhouseState.selectedFilter, force: true)
        }
        .onChange(of: crownIndex) { _, newValue in
            let wrapped = normalizedIndex(Int(newValue.rounded()))
            guard wrapped != selectedIndex else { return }
            selectedIndex = wrapped
            lastLocalSelectionAt = Date()
            receiver.sendFunhouseCommand(.selectFilter(filters[wrapped]))
        }
        .onChange(of: receiver.funhouseState.selectedFilterID) { _, _ in
            syncSelectionFromPhone(receiver.funhouseState.selectedFilter, force: false)
        }
        .onChange(of: receiver.funhouseState.savedPhotoCount) { oldCount, newCount in
            guard newCount > oldCount else { return }
            WKInterfaceDevice.current().play(.success)
            showFeedback(receiver.funhouseState.lastEventMessage ?? "Saved!")
        }
        .accessibilityIdentifier("watchFunhouseView")
    }

    @ViewBuilder
    private var shutterButton: some View {
        let button = Button {
            if receiver.sendFunhouseCommand(.capturePhoto()) {
                WKInterfaceDevice.current().play(.click)
                showFeedback(receiver.funhouseState.countdownSeconds > 0 ? "3… 2… 1…" : "Snapping…")
            } else {
                WKInterfaceDevice.current().play(.failure)
                showFeedback("Open iPhone")
            }
        } label: {
            Label("Snap", systemImage: "camera.fill")
                .font(.headline)
                .frame(maxWidth: .infinity, minHeight: 44)
        }
        .buttonStyle(.borderedProminent)
        .tint(.yellow)
        .foregroundStyle(.black)
        .accessibilityLabel("Save photo")
        .accessibilityIdentifier("watchFunhouseShutterButton")

        if #available(watchOS 11.0, *) {
            button.handGestureShortcut(.primaryAction)
        } else {
            button
        }
    }

    private func stepFilter(by delta: Int) {
        let next = normalizedIndex(selectedIndex + delta)
        selectedIndex = next
        lastLocalSelectionAt = Date()
        crownIndex = Double(next)
        WKInterfaceDevice.current().play(.click)
        receiver.sendFunhouseCommand(.selectFilter(filters[next]))
    }

    private func syncSelectionFromPhone(_ filter: FunhouseFilter, force: Bool) {
        // Ignore brief echo bounces while the user is actively spinning the Crown.
        if !force, Date().timeIntervalSince(lastLocalSelectionAt) < 0.7 {
            return
        }
        guard let idx = filters.firstIndex(of: filter), idx != selectedIndex else { return }
        selectedIndex = idx
        crownIndex = Double(idx)
    }

    private func normalizedIndex(_ raw: Int) -> Int {
        let count = filters.count
        guard count > 0 else { return 0 }
        let mod = raw % count
        return mod >= 0 ? mod : mod + count
    }

    private func showFeedback(_ text: String) {
        feedbackTask?.cancel()
        feedbackText = text
        feedbackTask = Task {
            try? await Task.sleep(nanoseconds: 2_000_000_000)
            guard !Task.isCancelled else { return }
            feedbackText = nil
        }
    }
}
