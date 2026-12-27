import SwiftUI

struct MenuBarPopoverView: View {
    @ObservedObject var viewModel: MonitorViewModel
    @ObservedObject var settings: AppSettings
    var onSettings: () -> Void = {}

    var body: some View {
        VStack(alignment: .leading, spacing: 12) {
            header

            Divider()

            if viewModel.buckets.isEmpty {
                emptyState
            } else {
                TimelineView(.periodic(from: .now, by: 30)) { context in
                    VStack(spacing: 10) {
                        ForEach(viewModel.buckets) { bucket in
                            BucketRowView(bucket: bucket, now: context.date)
                        }
                    }
                }
            }

            Divider()

            statusFooter

            HStack(spacing: 8) {
                Button {
                    Task { await viewModel.refreshNow() }
                } label: {
                    Label(
                        viewModel.isRefreshing ? "Refreshing…" : "Refresh Now",
                        systemImage: "arrow.clockwise"
                    )
                }
                .disabled(viewModel.isRefreshing)

                Spacer()

                Button("Settings…") {
                    onSettings()
                }

                Button("Quit") {
                    NSApplication.shared.terminate(nil)
                }
            }
            .buttonStyle(.bordered)
            .controlSize(.small)
        }
        .padding(14)
        .frame(width: 320)
    }

    private var header: some View {
        HStack {
            Label("Antigravity Quota", systemImage: viewModel.menuBarIconName)
                .font(.headline)
            Spacer()
            if settings.useMockFixture {
                Text("MOCK")
                    .font(.caption2.bold())
                    .padding(.horizontal, 6)
                    .padding(.vertical, 2)
                    .background(Color.orange.opacity(0.2))
                    .foregroundColor(.orange)
                    .clipShape(Capsule())
            }
        }
    }

    private var emptyState: some View {
        VStack(alignment: .leading, spacing: 4) {
            Text("No quota data loaded.")
                .font(.subheadline.weight(.medium))
            Text("Ensure `agy` is installed and signed in, or enable the mock fixture in Settings.")
                .font(.caption)
                .foregroundColor(.secondary)
        }
        .padding(.vertical, 8)
    }

    private var statusFooter: some View {
        VStack(alignment: .leading, spacing: 3) {
            Text(viewModel.pollStatus.summaryText)
                .font(.caption)
                .foregroundColor(isFailure ? .red : .secondary)
                .lineLimit(2)

            HStack {
                Text("GCP: \(viewModel.lastExportStatus)")
                    .font(.caption2)
                    .foregroundColor(.secondary)
                    .lineLimit(1)
                Spacer()
                if viewModel.pendingQueueCount > 0 {
                    Text("\(viewModel.pendingQueueCount) buffered")
                        .font(.caption2)
                        .foregroundColor(.orange)
                }
            }
        }
    }

    private var isFailure: Bool {
        if case .failure = viewModel.pollStatus { return true }
        return false
    }
}

private struct BucketRowView: View {
    let bucket: QuotaBucket
    let now: Date

    var body: some View {
        VStack(alignment: .leading, spacing: 4) {
            HStack {
                Text(bucket.displayTitle)
                    .font(.subheadline.weight(.medium))
                Spacer()
                Text(bucket.percentageString)
                    .font(.subheadline.monospacedDigit().bold())
                    .foregroundColor(barColor)
            }

            ProgressView(value: max(0, min(1, bucket.remainingRatio)), total: 1.0)
                .tint(barColor)

            HStack {
                Text(resetCountdownText)
                    .font(.caption2)
                    .foregroundColor(.secondary)
                Spacer()
                if bucket.isExhausted {
                    Text("EXHAUSTED")
                        .font(.caption2.bold())
                        .foregroundColor(.red)
                }
            }
        }
    }

    private var barColor: Color {
        if bucket.isExhausted { return .red }
        if bucket.remainingRatio < 0.25 { return .orange }
        return .green
    }

    private var resetCountdownText: String {
        guard let resetAt = bucket.resetAt else { return "Reset time unknown" }
        let seconds = resetAt.timeIntervalSince(now)
        if seconds <= 0 {
            return "Reset due now"
        }
        let totalMinutes = Int(ceil(seconds / 60))
        let days = totalMinutes / (24 * 60)
        let hours = (totalMinutes % (24 * 60)) / 60
        let minutes = totalMinutes % 60
        if days > 0 {
            return "Resets in \(days)d \(hours)h"
        } else if hours > 0 {
            return "Resets in \(hours)h \(minutes)m"
        } else {
            return "Resets in \(minutes)m"
        }
    }
}

struct SettingsView: View {
    @ObservedObject var settings: AppSettings

    var body: some View {
        Form {
            Section("CLI & Polling") {
                TextField("agy executable path", text: $settings.agyPath)
                HStack {
                    Text("Poll interval")
                    Slider(value: $settings.pollIntervalMinutes, in: 1...30, step: 1)
                    Text("\(Int(settings.pollIntervalMinutes)) min")
                        .monospacedDigit()
                        .frame(width: 52, alignment: .trailing)
                }
                Text("Automatically drops to 1 min when a bucket is at 0% and within 5 min of reset_at.")
                    .font(.caption)
                    .foregroundColor(.secondary)

                Toggle("Use mock fixture (offline testing)", isOn: $settings.useMockFixture)
                if settings.useMockFixture {
                    TextField("Fixture JSON path", text: $settings.mockFixturePath)
                }
            }

            Section("Notifications (edge-triggered)") {
                Toggle("Enable notifications", isOn: $settings.notificationsEnabled)
                Toggle("Notify on 0% → >0% recovery", isOn: $settings.notifyExhaustedRecovery)
                    .disabled(!settings.notificationsEnabled)
                Toggle("Notify on early/unexpected reset", isOn: $settings.notifyEarlyReset)
                    .disabled(!settings.notificationsEnabled)
            }

            Section("Google Cloud Monitoring") {
                Toggle("Enable GCP export", isOn: $settings.gcpExportEnabled)
                TextField("GCP Project ID", text: $settings.gcpProjectID)
                    .disabled(!settings.gcpExportEnabled)
                TextField("generic_node location", text: $settings.gcpLocation)
                    .disabled(!settings.gcpExportEnabled)
                TextField("gcloud executable path", text: $settings.gcloudPath)
                    .disabled(!settings.gcpExportEnabled)
                Text("Uses cached ADC tokens from `gcloud auth application-default print-access-token`.")
                    .font(.caption)
                    .foregroundColor(.secondary)
            }
        }
        .formStyle(.grouped)
        .padding(12)
        .frame(width: 440)
    }
}
