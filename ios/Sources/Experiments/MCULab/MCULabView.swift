import SwiftUI

/// Entry screen for the MCU Lab experiment: scans BLE for all reachable MCU Lab boards,
/// forwards OTel metrics and traces in the background for every reachable board, and lets
/// you select a specific board to inspect its metrics, installed app, controls, and OTA updates.
struct MCULabView: View {
    @StateObject private var controller = MCULabController()
    @State private var isShowingOtelSettings = false

    var body: some View {
        List {
            if !controller.isBluetoothUsable {
                Section {
                    HStack(spacing: 10) {
                        Image(systemName: "antenna.radiowaves.left.and.right.slash")
                            .foregroundStyle(.orange)
                        Text(controller.availabilitySummary)
                            .font(.subheadline)
                            .foregroundStyle(.secondary)
                    }
                    .accessibilityIdentifier("mcuLabAvailabilityBanner")
                }
            }

            Section {
                if controller.sortedDevices.isEmpty {
                    emptyDevicesRow
                } else {
                    ForEach(controller.sortedDevices) { device in
                        NavigationLink {
                            MCULabDeviceDetailView(controller: controller, deviceId: device.id)
                        } label: {
                            deviceRow(device)
                        }
                        .accessibilityIdentifier("mcuLabDeviceRow-\(device.board.rawValue)-\(device.shortID)")
                    }
                }
            } header: {
                HStack(spacing: 8) {
                    Text("Reachable Boards")
                    if controller.isScanning {
                        ProgressView()
                            .controlSize(.mini)
                    }
                    Spacer()
                    if !controller.sortedDevices.isEmpty {
                        Text("\(controller.sortedDevices.count)")
                            .font(.caption.monospacedDigit())
                            .foregroundStyle(.secondary)
                    }
                }
            } footer: {
                if !controller.sortedDevices.isEmpty {
                    Text("Select a board to view its metrics, controls, current app, and OTA updates.")
                }
            }

            Section("Background Telemetry") {
                Button {
                    isShowingOtelSettings = true
                } label: {
                    HStack(spacing: 12) {
                        Image(
                            systemName: controller.forwardingEnabled
                                ? "antenna.radiowaves.left.and.right"
                                : "antenna.radiowaves.left.and.right.slash"
                        )
                        .foregroundStyle(controller.forwardingEnabled ? .green : .secondary)
                        .frame(width: 24)

                        VStack(alignment: .leading, spacing: 2) {
                            Text(controller.forwardingEnabled ? "OTel Forwarding Active" : "OTel Forwarding Paused")
                                .font(.subheadline.weight(.medium))
                                .foregroundStyle(.primary)
                            Text(controller.lastForwardStatus)
                                .font(.caption)
                                .foregroundStyle(.secondary)
                                .lineLimit(2)
                        }

                        Spacer()

                        Text("\(controller.forwardedCount)")
                            .font(.caption.monospacedDigit())
                            .foregroundStyle(.secondary)
                            .padding(.horizontal, 8)
                            .padding(.vertical, 3)
                            .background(Color.secondary.opacity(0.14), in: Capsule())
                            .accessibilityIdentifier("mcuLabOtelExportedCount")
                    }
                }
                .accessibilityIdentifier("mcuLabOtelSummaryRow")
            }
        }
        .listStyle(.insetGrouped)
        .navigationTitle("MCU Lab")
        .toolbar {
            ToolbarItemGroup(placement: .topBarTrailing) {
                if controller.isBluetoothUsable {
                    Button {
                        controller.toggleScan()
                    } label: {
                        Image(systemName: controller.isScanning ? "pause.circle" : "play.circle")
                    }
                    .accessibilityLabel(controller.isScanning ? "Pause BLE scan" : "Resume BLE scan")
                    .accessibilityIdentifier("mcuLabListenButton")
                } else {
                    Button {
                        controller.injectSimulatedWake()
                    } label: {
                        Label("Simulate", systemImage: "waveform.path.ecg")
                    }
                    .accessibilityIdentifier("mcuLabSimulateWakeButton")
                }

                Button {
                    isShowingOtelSettings = true
                } label: {
                    Image(systemName: "slider.horizontal.3")
                }
                .accessibilityLabel("OTel forwarding settings")
                .accessibilityIdentifier("mcuLabOtelSettingsButton")
            }
        }
        .sheet(isPresented: $isShowingOtelSettings) {
            MCULabOtelSettingsSheet(controller: controller)
        }
        .onAppear {
            controller.retainSession()
        }
        .onDisappear {
            controller.releaseSession()
        }
    }

    private var emptyDevicesRow: some View {
        VStack(spacing: 12) {
            ContentUnavailableView(
                controller.isScanning ? "Scanning for boards…" : "No boards found",
                systemImage: "cpu",
                description: Text(
                    "Wake a nearby XIAO ESP32-C3, Waveshare EPD-75, or XIAO ESP32-S3 Sense running mcu-lab."
                )
            )
            if !controller.isBluetoothUsable {
                Button {
                    controller.injectSimulatedWake()
                } label: {
                    Label("Simulate Board Wake", systemImage: "waveform.path.ecg")
                }
                .buttonStyle(.borderedProminent)
                .accessibilityIdentifier("mcuLabEmptySimulateButton")
            }
        }
        .frame(maxWidth: .infinity)
        .padding(.vertical, 12)
        .accessibilityIdentifier("mcuLabEmptyDevices")
    }

    private func deviceRow(_ device: MCULabDevice) -> some View {
        HStack(spacing: 12) {
            Image(systemName: device.board.symbolName)
                .font(.title3)
                .foregroundStyle(.tint)
                .frame(width: 34, height: 34)
                .background(Color.accentColor.opacity(0.12), in: RoundedRectangle(cornerRadius: 8))

            VStack(alignment: .leading, spacing: 3) {
                HStack(spacing: 6) {
                    Text(device.name)
                        .font(.headline)
                    Text(device.shortID)
                        .font(.caption2.monospaced())
                        .foregroundStyle(.secondary)
                        .padding(.horizontal, 5)
                        .padding(.vertical, 1)
                        .background(Color.secondary.opacity(0.14), in: Capsule())

                    if controller.isOTAActive(for: device.id) {
                        Text("OTA")
                            .font(.caption2.bold())
                            .foregroundStyle(.white)
                            .padding(.horizontal, 6)
                            .padding(.vertical, 1)
                            .background(Color.accentColor, in: Capsule())
                    }
                }

                Text(device.board.displayName)
                    .font(.subheadline)
                    .foregroundStyle(.secondary)

                if let appName = device.installedAppDisplayName {
                    Text(appName)
                        .font(.caption)
                        .foregroundStyle(.tertiary)
                }
            }

            Spacer()

            VStack(alignment: .trailing, spacing: 3) {
                Text("\(device.rssi) dBm")
                    .font(.caption.monospacedDigit())
                    .foregroundStyle(.secondary)
                if device.latestSample.metrics.batteryMv > 0 {
                    Text("\(device.latestSample.metrics.batteryMv) mV")
                        .font(.caption2.monospacedDigit())
                        .foregroundStyle(.secondary)
                }
                Text("Wake #\(device.latestSample.metrics.wakeCount)")
                    .font(.caption2.monospacedDigit())
                    .foregroundStyle(.tertiary)
            }
        }
        .padding(.vertical, 2)
    }
}
