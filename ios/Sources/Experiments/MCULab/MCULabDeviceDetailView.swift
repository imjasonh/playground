import SwiftUI
import UniformTypeIdentifiers

/// Focused per-board detail screen showing the selected device's currently installed app,
/// BLE OTA app updater, board/app-specific controls, live metrics, and detailed trace profile.
struct MCULabDeviceDetailView: View {
    @ObservedObject var controller: MCULabController
    let deviceId: UUID

    @State private var targetApp: MCULabApp = .base
    @State private var hasUserPickedTargetApp = false
    @State private var isPullingFirmware = false
    @State private var isImportingFirmware = false
    @State private var isShowingOtelSettings = false
    @State private var showProfileDetails = false
    @State private var showHistory = false
    @State private var showLastOTAReport = false
    @State private var commandCounts: [String: Int] = [:]

    private var device: MCULabDevice? {
        controller.device(for: deviceId)
    }

    var body: some View {
        Group {
            if let device {
                ScrollView {
                    VStack(spacing: 16) {
                        headerCard(device)
                        appControlsSection(device)
                        boardSpecificControls(device)
                        metricsCard(device)
                        firmwareOTACard(device)
                        detailsSection(device)
                    }
                    .padding()
                }
                .navigationTitle(device.name)
                .navigationBarTitleDisplayMode(.inline)
                .onAppear {
                    syncTargetAppIfNeeded(for: device)
                }
                .onChange(of: device.installedApp) { _, _ in
                    syncTargetAppIfNeeded(for: device)
                }
            } else {
                ContentUnavailableView(
                    "Board unavailable",
                    systemImage: "cpu",
                    description: Text("Waiting for telemetry advertisements from this board.")
                )
            }
        }
        .toolbar {
            ToolbarItemGroup(placement: .topBarTrailing) {
                if !controller.isBluetoothUsable {
                    Button {
                        controller.injectSimulatedWake(for: deviceId)
                    } label: {
                        Image(systemName: "waveform.path.ecg")
                    }
                    .accessibilityLabel("Simulate Wake")
                    .accessibilityIdentifier("mcuLabDeviceSimulateWakeButton")
                }

                Button {
                    isShowingOtelSettings = true
                } label: {
                    HStack(spacing: 4) {
                        Image(systemName: controller.forwardingEnabled ? "antenna.radiowaves.left.and.right" : "antenna.radiowaves.left.and.right.slash")
                            .foregroundStyle(controller.forwardingEnabled ? .green : .secondary)
                        Text("\(controller.forwardedCount)")
                            .font(.caption.monospacedDigit())
                    }
                }
                .accessibilityLabel("OpenTelemetry forwarding settings")
                .accessibilityIdentifier("mcuLabDeviceOtelButton")
            }
        }
        .sheet(isPresented: $isShowingOtelSettings) {
            MCULabOtelSettingsSheet(controller: controller)
        }
        .fileImporter(
            isPresented: $isImportingFirmware,
            allowedContentTypes: [.data]
        ) { result in
            switch result {
            case .success(let url):
                let scoped = url.startAccessingSecurityScopedResource()
                defer {
                    if scoped { url.stopAccessingSecurityScopedResource() }
                }
                if let data = try? Data(contentsOf: url) {
                    controller.stageFirmware(
                        data: data,
                        name: url.lastPathComponent,
                        board: device?.board
                    )
                }
            case .failure(let error):
                controller.otaStatusText = "File import failed: \(error.localizedDescription)"
            }
        }
        .onAppear {
            controller.retainSession()
        }
        .onDisappear {
            controller.releaseSession()
        }
    }

    private func syncTargetAppIfNeeded(for device: MCULabDevice) {
        let compatible = device.board.compatibleApps
        if !compatible.contains(targetApp) {
            targetApp = device.installedApp ?? compatible.first ?? .base
            return
        }
        if !hasUserPickedTargetApp, let installed = device.installedApp, compatible.contains(installed) {
            targetApp = installed
        }
    }

    // MARK: - Header

    private func headerCard(_ device: MCULabDevice) -> some View {
        VStack(alignment: .leading, spacing: 10) {
            HStack(spacing: 12) {
                Image(systemName: device.board.symbolName)
                    .font(.title2)
                    .foregroundStyle(.tint)
                    .frame(width: 40, height: 40)
                    .background(Color.accentColor.opacity(0.12), in: RoundedRectangle(cornerRadius: 10))

                VStack(alignment: .leading, spacing: 2) {
                    HStack(spacing: 6) {
                        Text(device.board.displayName)
                            .font(.headline)
                        Text(device.shortID)
                            .font(.caption2.monospaced())
                            .padding(.horizontal, 6)
                            .padding(.vertical, 2)
                            .background(Color.secondary.opacity(0.16), in: Capsule())
                    }
                    Text(device.board.chip.uppercased() + " · Wake #\(device.latestSample.metrics.wakeCount)")
                        .font(.caption)
                        .foregroundStyle(.secondary)
                }

                Spacer()

                VStack(alignment: .trailing, spacing: 2) {
                    Text("\(device.rssi) dBm")
                        .font(.caption.monospacedDigit())
                        .foregroundStyle(.secondary)
                    if device.latestSample.metrics.batteryMv > 0 {
                        Text("\(device.latestSample.metrics.batteryMv) mV")
                            .font(.caption.monospacedDigit())
                            .foregroundStyle(.secondary)
                    }
                }
            }

            Divider()

            HStack {
                Text("Installed app")
                    .font(.subheadline)
                    .foregroundStyle(.secondary)
                Spacer()
                if let appLabel = device.installedAppDisplayName {
                    HStack(spacing: 6) {
                        Text(appLabel)
                            .font(.subheadline.weight(.medium))
                            .accessibilityIdentifier("mcuLabDeviceInstalledApp")
                        if let sha = device.latestProfile?.gitSha, !sha.isEmpty {
                            Text(String(sha.prefix(7)))
                                .font(.caption2.monospaced())
                                .foregroundStyle(.secondary)
                        }
                    }
                } else {
                    Text(controller.collectDetailedProfile ? "Waiting for profile…" : "Unknown")
                        .font(.subheadline)
                        .foregroundStyle(.secondary)
                        .accessibilityIdentifier("mcuLabDeviceInstalledApp")
                }
            }
        }
        .padding(14)
        .background(Color.secondary.opacity(0.08), in: RoundedRectangle(cornerRadius: 14))
        .accessibilityIdentifier("mcuLabDeviceHeader")
    }

    // MARK: - Board & App Controls

    @ViewBuilder
    private func appControlsSection(_ device: MCULabDevice) -> some View {
        let hasPendingForDevice = controller.pendingAppCommand?.deviceId == device.id
        if !device.commands.isEmpty || hasPendingForDevice {
            VStack(alignment: .leading, spacing: 10) {
                Text("App Controls")
                    .font(.subheadline.bold())

                ForEach(device.commands) { cmd in
                    let countKey = "\(device.id.uuidString):\(cmd.id)"
                    let defaultRuns = Int(max(1, cmd.defaultCount))
                    let runsBinding = Binding<Int>(
                        get: { commandCounts[countKey] ?? defaultRuns },
                        set: { commandCounts[countKey] = $0 }
                    )
                    let currentRuns = runsBinding.wrappedValue

                    VStack(alignment: .leading, spacing: 6) {
                        if cmd.defaultCount > 1 {
                            Stepper(
                                "Runs: \(currentRuns)",
                                value: runsBinding,
                                in: 1...Int(MCULabProtocol.maxAppCommandCount)
                            )
                            .font(.subheadline)
                            .accessibilityIdentifier("mcuLabAppCmdStepper-\(cmd.id)")
                        }
                        HStack(spacing: 10) {
                            Button {
                                controller.armAppCommand(
                                    cmd,
                                    count: UInt16(currentRuns),
                                    deviceId: device.id
                                )
                            } label: {
                                Label(
                                    currentRuns > 1 ? "\(cmd.label) (×\(currentRuns))" : cmd.label,
                                    systemImage: "play.circle.fill"
                                )
                                .frame(maxWidth: .infinity, minHeight: 40)
                            }
                            .buttonStyle(.borderedProminent)
                            .disabled(controller.otaPhase.isActive)
                            .accessibilityIdentifier("mcuLabAppCmdButton-\(cmd.id)")

                            if controller.pendingAppCommand?.deviceId == device.id,
                               controller.pendingAppCommand?.id == cmd.id
                            {
                                Button("Cancel", role: .cancel) {
                                    controller.cancelAppCommand()
                                }
                                .buttonStyle(.bordered)
                                .accessibilityIdentifier("mcuLabAppCmdCancel-\(cmd.id)")
                            }
                        }
                    }
                }

                if !controller.appCommandStatus.isEmpty {
                    Text(controller.appCommandStatus)
                        .font(.caption)
                        .foregroundStyle(.secondary)
                        .accessibilityIdentifier("mcuLabAppCmdStatus")
                }
            }
            .padding(14)
            .background(Color.secondary.opacity(0.08), in: RoundedRectangle(cornerRadius: 14))
            .frame(maxWidth: .infinity, alignment: .leading)
            .accessibilityIdentifier("mcuLabAppControlsPanel")
        }
    }

    @ViewBuilder
    private func boardSpecificControls(_ device: MCULabDevice) -> some View {
        if device.board == .waveshareEPD75, device.installedApp == .photo {
            MCULabPhotoFramePanel(controller: controller, deviceId: device.id)
        }

        if device.board == .xiaoESP32S3Sense,
           device.installedApp == .recorder || device.senseHTTPURL != nil || device.installedApp == nil
        {
            MCULabSensePanel(controller: controller, deviceId: device.id)
        }
    }

    // MARK: - Metrics

    private func metricsCard(_ device: MCULabDevice) -> some View {
        let sample = device.latestSample
        let m = sample.metrics
        let total = max(Double(m.totalActiveUs), 1)
        let showEpd = device.board.capabilities.contains(.epd75) || m.isEpdAttached || m.epdRefreshUs > 0

        return VStack(alignment: .leading, spacing: 12) {
            HStack {
                Text("Metrics")
                    .font(.subheadline.bold())
                Spacer()
                Text("seq \(m.seq)")
                    .font(.caption.monospaced())
                    .padding(.horizontal, 8)
                    .padding(.vertical, 3)
                    .background(Color.secondary.opacity(0.15), in: Capsule())
                    .accessibilityIdentifier("mcuLabLatestSeq")
            }

            VStack(alignment: .leading, spacing: 6) {
                LabeledContent(
                    "Active awake time",
                    value: String(format: "%.1f ms", Double(m.totalActiveUs) / 1_000.0)
                )
                .accessibilityIdentifier("mcuLabTotalActiveTime")

                LabeledContent("Estimated energy", value: "\(m.estimatedEnergyUj) µJ")
                    .accessibilityIdentifier("mcuLabEstimatedEnergy")

                LabeledContent("Battery", value: "\(m.batteryMv) mV")
                    .accessibilityIdentifier("mcuLabBatteryMv")

                if let tempC = device.latestProfile?.siliconTempCelsius {
                    LabeledContent("Silicon temperature") {
                        Label(String(format: "%.1f °C", tempC), systemImage: "thermometer.medium")
                            .monospacedDigit()
                    }
                    .accessibilityIdentifier("mcuLabSiliconTemp")
                }

                if showEpd {
                    LabeledContent("E-paper refresh", value: m.epdRefreshModeLabel)
                        .accessibilityIdentifier("mcuLabEpdMode")
                }

                LabeledContent(
                    "Wake source",
                    value: m.isDeepSleepWake ? "Deep sleep timer" : "Cold boot / reset"
                )
            }
            .font(.subheadline)

            Divider()

            VStack(alignment: .leading, spacing: 8) {
                Text("Phase breakdown")
                    .font(.caption.bold())
                    .foregroundStyle(.secondary)

                phaseRow(
                    title: "Sensor",
                    us: m.sensorUs,
                    fraction: Double(m.sensorUs) / total,
                    tint: .teal,
                    id: "mcuLabPhaseSensor"
                )
                phaseRow(
                    title: "Compute",
                    us: m.computeUs,
                    fraction: Double(m.computeUs) / total,
                    tint: .blue,
                    id: "mcuLabPhaseCompute"
                )
                if showEpd {
                    phaseRow(
                        title: "E-paper (\(m.epdRefreshModeLabel))",
                        us: m.epdRefreshUs,
                        fraction: Double(m.epdRefreshUs) / total,
                        tint: .purple,
                        id: "mcuLabPhaseEpd"
                    )
                }
                phaseRow(
                    title: "BLE radio (prev wake)",
                    us: m.radioUs,
                    fraction: Double(m.radioUs) / total,
                    tint: .orange,
                    id: "mcuLabPhaseRadio"
                )
            }

            if let appMetrics = device.latestProfile?.metrics, !appMetrics.isEmpty {
                Divider()
                VStack(alignment: .leading, spacing: 6) {
                    Text("App metrics")
                        .font(.caption.bold())
                        .foregroundStyle(.secondary)
                    ForEach(appMetrics.prefix(10)) { metric in
                        HStack {
                            Text(metric.id)
                                .font(.caption.monospaced())
                                .lineLimit(1)
                            Spacer()
                            Text(
                                metric.unit.map { $0.isEmpty ? "\(metric.value)" : "\(metric.value) \($0)" }
                                    ?? "\(metric.value)"
                            )
                            .font(.caption.monospacedDigit())
                            .foregroundStyle(.secondary)
                        }
                    }
                }
            }
        }
        .padding(14)
        .background(Color.secondary.opacity(0.08), in: RoundedRectangle(cornerRadius: 14))
        .frame(maxWidth: .infinity, alignment: .leading)
        .accessibilityIdentifier("mcuLabMetricsDashboard")
    }

    private func phaseRow(
        title: String,
        us: UInt32,
        fraction: Double,
        tint: Color,
        id: String
    ) -> some View {
        let pct = Int((fraction * 100).rounded())
        let formatted = MCULabProtocol.formatDurationUs(us)
        return VStack(alignment: .leading, spacing: 3) {
            HStack {
                Text(title)
                    .font(.caption)
                Spacer()
                Text("\(formatted) (\(pct)%)")
                    .font(.caption.monospacedDigit())
                    .foregroundStyle(.secondary)
            }
            ProgressView(value: min(max(fraction, 0), 1))
                .tint(tint)
        }
        .accessibilityElement(children: .combine)
        .accessibilityLabel(title)
        .accessibilityValue("\(formatted), \(pct) percent")
        .accessibilityIdentifier(id)
    }

    // MARK: - Firmware OTA Update

    private func firmwareOTACard(_ device: MCULabDevice) -> some View {
        let target = MCULabFirmwareTarget(board: device.board, app: targetApp)
        let isActiveHere = controller.otaTransferKind == .firmware && controller.isOTAActive(for: device.id)
        let isActiveElsewhere = controller.isOTAActiveForOtherDevice(device.id)
        let stagedMatchesBoard = controller.otaTransferKind == .firmware
            && controller.stagedFirmwareData != nil
            && (controller.stagedFirmwareBoard == nil || controller.stagedFirmwareBoard == device.board)

        return VStack(alignment: .leading, spacing: 10) {
            HStack {
                Text("OTA Update")
                    .font(.subheadline.bold())
                Spacer()
                if isActiveHere {
                    Text("Active")
                        .font(.caption2.bold())
                        .foregroundStyle(.white)
                        .padding(.horizontal, 8)
                        .padding(.vertical, 2)
                        .background(Color.accentColor, in: Capsule())
                }
            }

            Picker("App", selection: Binding(
                get: { targetApp },
                set: { newApp in
                    hasUserPickedTargetApp = true
                    targetApp = newApp
                }
            )) {
                ForEach(device.board.compatibleApps) { app in
                    Text(app.displayName).tag(app)
                }
            }
            .pickerStyle(.menu)
            .disabled(isActiveHere || isActiveElsewhere)
            .accessibilityIdentifier("mcuLabAppPicker")

            HStack(spacing: 8) {
                Button {
                    Task {
                        isPullingFirmware = true
                        defer { isPullingFirmware = false }
                        await controller.pullLatestFirmwareFromGHCR(target: target)
                    }
                } label: {
                    if isPullingFirmware {
                        ProgressView()
                            .frame(maxWidth: .infinity, minHeight: 40)
                    } else {
                        Label("Pull from GHCR", systemImage: "arrow.down.circle")
                            .frame(maxWidth: .infinity, minHeight: 40)
                    }
                }
                .buttonStyle(.bordered)
                .disabled(isPullingFirmware || isActiveHere || isActiveElsewhere)
                .accessibilityIdentifier("mcuLabOtaPullGhcrButton")

                Button {
                    isImportingFirmware = true
                } label: {
                    Label("Choose .bin", systemImage: "folder")
                        .frame(maxWidth: .infinity, minHeight: 40)
                }
                .buttonStyle(.bordered)
                .disabled(isActiveHere || isActiveElsewhere)
                .accessibilityIdentifier("mcuLabOtaChooseBinButton")
            }

            if stagedMatchesBoard, let staged = controller.stagedFirmwareData {
                VStack(alignment: .leading, spacing: 4) {
                    LabeledContent("Staged", value: "\(controller.stagedFirmwareName) (\(staged.count) B)")
                        .accessibilityIdentifier("mcuLabOtaStagedName")
                    LabeledContent("SHA-256", value: String(controller.stagedFirmwareSHA256.prefix(16)) + "…")
                        .accessibilityIdentifier("mcuLabOtaStagedSha")
                }
                .font(.caption.monospaced())
            }

            if isActiveHere, case .streaming(let written, let total) = controller.otaPhase, total > 0 {
                let fraction = Double(written) / Double(total)
                ProgressView(value: min(max(fraction, 0), 1))
                    .accessibilityLabel("OTA transfer progress")
                    .accessibilityValue("\(Int((fraction * 100).rounded())) percent")
                    .accessibilityIdentifier("mcuLabOtaProgressView")
            }

            if isActiveHere {
                Button(role: .destructive) {
                    controller.cancelOTAUpdate()
                } label: {
                    Label("Cancel OTA Update", systemImage: "xmark.circle.fill")
                        .frame(maxWidth: .infinity, minHeight: 44)
                }
                .buttonStyle(.borderedProminent)
                .accessibilityIdentifier("mcuLabOtaCancelButton")
            } else if isActiveElsewhere {
                Label("An OTA transfer is currently active for another board.", systemImage: "hourglass")
                    .font(.caption)
                    .foregroundStyle(.secondary)
            } else {
                Button {
                    controller.armOTAUpdate(for: device.id, board: device.board, app: targetApp)
                } label: {
                    Label("Install on Next Wake", systemImage: "bolt.horizontal.circle.fill")
                        .frame(maxWidth: .infinity, minHeight: 44)
                }
                .buttonStyle(.borderedProminent)
                .disabled(!stagedMatchesBoard || controller.otaPhase.isActive)
                .accessibilityIdentifier("mcuLabOtaArmButton")
            }

            if controller.otaTransferKind == .firmware,
               controller.isOTATargeted(to: device.id),
               !controller.otaStatusText.isEmpty
            {
                Text(controller.otaStatusText)
                    .font(.caption)
                    .foregroundStyle(.secondary)
                    .accessibilityIdentifier("mcuLabOtaStatusText")
            }

            if let report = device.lastOTAReport {
                DisclosureGroup("Last OTA performance", isExpanded: $showLastOTAReport) {
                    otaReportCard(report)
                        .padding(.top, 6)
                }
                .font(.caption.bold())
            }
        }
        .padding(14)
        .background(Color.secondary.opacity(0.08), in: RoundedRectangle(cornerRadius: 14))
        .frame(maxWidth: .infinity, alignment: .leading)
        .accessibilityIdentifier("mcuLabOtaPanel")
    }

    private func otaReportCard(_ report: MCULabOTAReport) -> some View {
        let totalSec = Double(report.totalMs) / 1_000.0
        let effKBps = Double(report.effectiveBytesPerSec) / 1_024.0
        let wireKBps = Double(report.wireBytesPerSec) / 1_024.0
        let energyJ = Double(report.estimatedMcuEnergyMj) / 1_000.0
        return VStack(alignment: .leading, spacing: 6) {
            HStack {
                Label(
                    report.isSuccess ? "Completed" : "Failed",
                    systemImage: report.isSuccess ? "speedometer" : "exclamationmark.triangle.fill"
                )
                .font(.caption.bold())
                .foregroundStyle(report.isSuccess ? Color.primary : Color.red)
                Spacer()
                Text(String(format: "%.1f s", totalSec))
                    .font(.caption.monospacedDigit().bold())
            }

            LabeledContent(
                "Throughput",
                value: String(format: "%.1f KB/s eff (%.1f KB/s wire)", effKBps, wireKBps)
            )
            .font(.caption2.monospacedDigit())

            if report.compression == .deflate {
                LabeledContent(
                    "Transfer",
                    value: "\(report.wireBytes / 1_024) KB / \(report.rawBytes / 1_024) KB (-\(report.compressionSavedPct)%, \(report.packetCount) pkts)"
                )
                .font(.caption2.monospacedDigit())
            } else {
                LabeledContent(
                    "Transfer",
                    value: "\(report.wireBytes / 1_024) KB raw (\(report.packetCount) pkts)"
                )
                .font(.caption2.monospacedDigit())
            }

            LabeledContent(
                "Phases",
                value: String(
                    format: "conn %.1fs · erase %.1fs · stream %.1fs · commit %.1fs",
                    Double(report.connectMs) / 1_000.0,
                    Double(report.eraseMs) / 1_000.0,
                    Double(report.streamMs) / 1_000.0,
                    Double(report.commitMs) / 1_000.0
                )
            )
            .font(.caption2.monospacedDigit())

            LabeledContent("BLE RTT", value: String(format: "%.1f ms/pkt", report.avgRttMs))
                .font(.caption2.monospacedDigit())

            LabeledContent("MCU energy", value: mcuBatterySummary(report, energyJ: energyJ))
                .font(.caption2.monospacedDigit())

            if let phoneSummary = phoneBatterySummary(report) {
                LabeledContent("iPhone battery", value: phoneSummary)
                    .font(.caption2.monospacedDigit())
            }
        }
        .accessibilityIdentifier("mcuLabOtaReportCard")
    }

    private func mcuBatterySummary(_ report: MCULabOTAReport, energyJ: Double) -> String {
        let energyText = String(format: "~%.1f J", energyJ)
        if let start = report.mcuBatteryStartMv, let end = report.mcuBatteryEndMv, start > 0, end > 0 {
            let delta = Int(end) - Int(start)
            let sign = delta >= 0 ? "+" : ""
            return "\(energyText) (\(start)→\(end) mV, \(sign)\(delta) mV)"
        }
        if let start = report.mcuBatteryStartMv, start > 0 {
            return "\(energyText) (start \(start) mV)"
        }
        return energyText
    }

    private func phoneBatterySummary(_ report: MCULabOTAReport) -> String? {
        guard let start = report.phoneBatteryStartPct, let end = report.phoneBatteryEndPct else {
            return nil
        }
        let delta = end - start
        let sign = delta >= 0 ? "+" : ""
        return "\(start)% → \(end)% (\(sign)\(delta)%)"
    }

    // MARK: - Collapsible Profile & History

    private func detailsSection(_ device: MCULabDevice) -> some View {
        VStack(spacing: 12) {
            DisclosureGroup("Profile & Cloud Trace", isExpanded: $showProfileDetails) {
                VStack(alignment: .leading, spacing: 8) {
                    if let traceId = device.latestTraceId {
                        LabeledContent("Last trace ID") {
                            Text(String(traceId.prefix(16)) + "…")
                                .font(.caption.monospaced())
                                .textSelection(.enabled)
                        }
                    }

                    LabeledContent("Exported to OTel", value: "\(device.forwardedCount)")
                        .font(.caption.monospacedDigit())

                    if let profile = device.latestProfile {
                        LabeledContent("Free / min heap") {
                            Text("\(profile.freeHeapBytes / 1024) KB / \(profile.minFreeHeapBytes / 1024) KB")
                                .font(.caption.monospacedDigit())
                        }
                        LabeledContent("Stack high-water") {
                            Text("\(profile.stackHighWaterBytes) B")
                                .font(.caption.monospacedDigit())
                        }
                        LabeledContent("Active CPU cycles") {
                            Text("\(profile.cpuCycles)")
                                .font(.caption.monospacedDigit())
                        }

                        if !profile.spans.isEmpty {
                            let maxEnd = max(
                                Double(profile.spans.map { $0.startUs + $0.durationUs }.max() ?? 1),
                                1
                            )
                            Text("Sub-phase spans")
                                .font(.caption.bold())
                                .foregroundStyle(.secondary)
                                .padding(.top, 4)
                            ForEach(profile.spans) { sp in
                                VStack(alignment: .leading, spacing: 3) {
                                    HStack {
                                        Text(sp.name)
                                            .font(.caption.monospaced())
                                        Spacer()
                                        Text(MCULabProtocol.formatDurationUs(sp.durationUs))
                                            .font(.caption.monospacedDigit())
                                            .foregroundStyle(.secondary)
                                    }
                                    ProgressView(value: min(max(Double(sp.durationUs) / maxEnd, 0), 1))
                                        .tint(.indigo)
                                }
                            }
                        }

                        if !profile.pcSamples.isEmpty {
                            Text("Top PC hotspots")
                                .font(.caption.bold())
                                .foregroundStyle(.secondary)
                                .padding(.top, 4)
                            ForEach(profile.pcSamples.prefix(5)) { sample in
                                VStack(alignment: .leading, spacing: 2) {
                                    HStack {
                                        Text(sample.pc)
                                            .font(.caption.monospaced())
                                        Spacer()
                                        Text("\(sample.hits) hits")
                                            .font(.caption.monospacedDigit())
                                            .foregroundStyle(.secondary)
                                    }
                                    if let sym = device.resolvedHotspots[sample.pc] ?? controller.resolvedHotspots[sample.pc],
                                       !sym.displayLabel.isEmpty
                                    {
                                        Text(sym.displayLabel)
                                            .font(.caption2.monospaced())
                                            .foregroundStyle(.secondary)
                                            .lineLimit(2)
                                    }
                                }
                            }
                        }
                    } else {
                        Text("No detailed wake profile received yet.")
                            .font(.caption)
                            .foregroundStyle(.secondary)
                    }

                    Button {
                        controller.forwardLatestSampleNow(for: device.id)
                    } label: {
                        Label("Export Latest Wake Now", systemImage: "paperplane")
                            .frame(maxWidth: .infinity, minHeight: 36)
                    }
                    .buttonStyle(.bordered)
                    .padding(.top, 4)
                    .accessibilityIdentifier("mcuLabOtelPostNowButton")
                }
                .padding(.top, 8)
            }
            .font(.subheadline.bold())
            .padding(14)
            .background(Color.secondary.opacity(0.08), in: RoundedRectangle(cornerRadius: 14))
            .accessibilityIdentifier("mcuLabProfilePanel")

            DisclosureGroup("Recent wakes (\(device.history.count))", isExpanded: $showHistory) {
                VStack(alignment: .leading, spacing: 6) {
                    ForEach(device.history) { sample in
                        Text("\(MCULabProtocol.formatStatusLine(sample.metrics)) rssi=\(sample.rssi)")
                            .font(.caption2.monospaced())
                            .textSelection(.enabled)
                            .frame(maxWidth: .infinity, alignment: .leading)
                            .padding(8)
                            .background(Color.secondary.opacity(0.1), in: RoundedRectangle(cornerRadius: 8))
                    }
                }
                .padding(.top, 8)
            }
            .font(.subheadline.bold())
            .padding(14)
            .background(Color.secondary.opacity(0.08), in: RoundedRectangle(cornerRadius: 14))
            .accessibilityIdentifier("mcuLabHistoryPanel")
        }
    }
}
