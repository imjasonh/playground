import SwiftUI

/// Root view for the Playground Apple Watch companion.
/// Only displays the Ride Monitor UI when a ride is active, the Funhouse UI
/// when Funhouse is active on iPhone, and a compact Playground idle screen otherwise.
struct PlaygroundWatchRootView: View {
    @EnvironmentObject private var receiver: RideWatchReceiver
    @EnvironmentObject private var workout: RideWatchWorkoutController
    @Environment(\.scenePhase) private var scenePhase

    private var activeMode: PlaygroundWatchMode {
        PlaygroundWatchMode.resolve(
            rideIsActive: receiver.snapshot.isRiding,
            rideStartedAt: receiver.snapshot.startedAt,
            funhouseIsActive: receiver.funhouseState.isActive,
            funhouseUpdatedAt: receiver.funhouseState.updatedAt
        )
    }

    var body: some View {
        Group {
            switch activeMode {
            case .rideMonitor:
                RideMonitorWatchView()
            case .funhouse:
                FunhouseWatchView()
            case .idle:
                idleView
            }
        }
        .onChange(of: scenePhase) { _, phase in
            if phase == .active {
                workout.reassertIfNeeded()
                workout.prepareHealthAccessIfNeeded()
            }
        }
        .onAppear {
            workout.prepareHealthAccessIfNeeded()
        }
    }

    private var idleView: some View {
        VStack(spacing: 6) {
            Image(systemName: "sparkles")
                .font(.title2)
                .foregroundStyle(.yellow)
                .accessibilityHidden(true)
            Text("Playground")
                .font(.headline)
            Text("Start a ride or open Funhouse on iPhone")
                .font(.caption2)
                .foregroundStyle(.secondary)
                .multilineTextAlignment(.center)
        }
        .padding(.horizontal, 8)
        .accessibilityIdentifier("watchPlaygroundIdle")
    }
}
