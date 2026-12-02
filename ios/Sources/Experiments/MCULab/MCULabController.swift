import Combine
@preconcurrency import CoreBluetooth
import DeviceCheck
import Foundation
#if canImport(UIKit)
import UIKit
#endif

/// A single received BLE telemetry frame from an MCU Lab board.
struct MCULabSample: Identifiable, Equatable {
    let id: UUID
    let deviceId: UUID
    let deviceName: String
    let rssi: Int
    let receivedAt: Date
    let metrics: MCULabMetrics
    var profile: MCULabWakeProfile?
}

/// Per-board live state tracked by `MCULabController`, keyed by CoreBluetooth peripheral UUID.
struct MCULabDevice: Identifiable, Equatable {
    let id: UUID
    var name: String
    var board: MCULabBoard
    var rssi: Int
    var firstSeenAt: Date
    var lastSeenAt: Date
    var latestSample: MCULabSample
    var latestProfile: MCULabWakeProfile?
    var history: [MCULabSample]
    var commands: [MCULabAppCommandSpec]
    var latestTraceId: String?
    var resolvedHotspots: [String: MCULabResolvedSymbol]
    var forwardedCount: Int
    var lastOTAReport: MCULabOTAReport?

    /// Short 4-character hex suffix of the BLE peripheral UUID to distinguish
    /// multiple boards of the same hardware type.
    var shortID: String {
        String(id.uuidString.prefix(4)).uppercased()
    }

    /// Raw `WakeProfile.app` string advertised by the firmware, when available.
    var installedAppRaw: String? {
        guard let raw = latestProfile?.app?.trimmingCharacters(in: .whitespacesAndNewlines),
              !raw.isEmpty
        else {
            return nil
        }
        return raw
    }

    /// Known `MCULabApp` resolved from `installedAppRaw`, if it matches a catalog app.
    var installedApp: MCULabApp? {
        MCULabApp.resolve(from: installedAppRaw, board: board)
    }

    /// Human-friendly name of the currently installed app, or nil if no profile has been pulled yet.
    var installedAppDisplayName: String? {
        if let app = installedApp {
            return app.displayName
        }
        return installedAppRaw
    }

    /// Local HTTP server URL advertised by a XIAO ESP32-S3 Sense recorder in `WakeProfile.attrs`.
    var senseHTTPURL: String? {
        if let url = latestProfile?.attrs?["sense.http_url"], !url.isEmpty {
            return url
        }
        return history
            .compactMap { $0.profile?.attrs?["sense.http_url"] }
            .first { !$0.isEmpty }
    }
}

/// Scans for MCU Lab BLE Manufacturer Specific Data (`0xFFFF`) bursts,
/// deduplicates frames per device by sequence number (`seq`), tracks every
/// reachable board independently, forwards OTLP/HTTP JSON payloads for all
/// reachable boards to an OpenTelemetry Collector or the `mcu-lab-backend`
/// Cloud Run service (authorized with Apple App Attest), and installs OTA
/// firmware updates over BLE GATT on the targeted board's next wake burst.
@MainActor
final class MCULabController: NSObject, ObservableObject {
    enum OTAPhase: Equatable {
        case idle
        case armed
        case connecting
        case erasing
        case streaming(written: UInt32, total: UInt32)
        case committing
        case completed(sha256: String)
        case failed(String)

        var isActive: Bool {
            switch self {
            case .armed, .connecting, .erasing, .streaming, .committing:
                return true
            case .idle, .completed, .failed:
                return false
            }
        }
    }

    // Preserve legacy UserDefaults / Keychain keys so existing installs keep their
    // registered App Attest key ID and saved collector URL across the rename.
    private static let endpointDefaultsKey = "xiao-esp32c3.otelEndpoint"
    private static let forwardingDefaultsKey = "xiao-esp32c3.forwardingEnabled"
    private static let appAttestEnabledDefaultsKey = "xiao-esp32c3.useAppAttest"
    private static let collectProfileDefaultsKey = "xiao-esp32c3.collectDetailedProfile"
    private static let registeredHostDefaultsKey = "xiao-esp32c3.attestedHost"
    private static let keychainAccount = "xiao-esp32c3.keyId"

    @Published var bluetoothState: CBManagerState = .unknown
    @Published var isScanning = false
    @Published var devices: [UUID: MCULabDevice] = [:]
    @Published var latestSample: MCULabSample?
    @Published var history: [MCULabSample] = []
    @Published var otelEndpoint: String
    @Published var forwardingEnabled: Bool
    @Published var useAppAttest: Bool
    @Published var collectDetailedProfile: Bool
    @Published var latestTraceId: String?
    @Published var resolvedHotspots: [String: MCULabResolvedSymbol] = [:]
    @Published var forwardedCount = 0
    @Published var lastForwardStatus = "Not forwarded yet."
    @Published var statusMessage = "Scanning for nearby MCU Lab boards…"

    /// All discovered boards in a stable display order (board type, name, first seen, UUID).
    var sortedDevices: [MCULabDevice] {
        devices.values.sorted {
            if $0.board.rawValue != $1.board.rawValue { return $0.board.rawValue < $1.board.rawValue }
            if $0.name != $1.name { return $0.name < $1.name }
            if $0.firstSeenAt != $1.firstSeenAt { return $0.firstSeenAt < $1.firstSeenAt }
            return $0.id.uuidString < $1.id.uuidString
        }
    }

    func device(for id: UUID) -> MCULabDevice? {
        devices[id]
    }

    // BLE GATT OTA state
    @Published var selectedBoard: MCULabBoard = .xiaoESP32C3 {
        didSet {
            if !selectedBoard.compatibleApps.contains(selectedApp) {
                selectedApp = selectedBoard.compatibleApps.first ?? .base
            }
        }
    }
    @Published var selectedApp: MCULabApp = .base
    var selectedFirmwareTarget: MCULabFirmwareTarget {
        MCULabFirmwareTarget(board: selectedBoard, app: selectedApp)
    }
    enum TransferKind: Equatable {
        case firmware
        case dataBlob
    }

    @Published var otaPhase: OTAPhase = .idle
    @Published var otaTransferKind: TransferKind = .firmware
    @Published var stagedFirmwareData: Data?
    @Published var stagedFirmwareName = ""
    @Published var stagedFirmwareSHA256 = ""
    @Published private(set) var stagedFirmwareBoard: MCULabBoard?
    @Published private(set) var otaTargetDeviceId: UUID?
    @Published var otaStatusText = "Choose an app to pull from GHCR (or pick a .bin) to arm an update."
    @Published var lastOTAReport: MCULabOTAReport?
    private var otaTargetBoard: MCULabBoard?

    var activeTransferBoard: MCULabBoard {
        otaTargetBoard ?? selectedBoard
    }

    func isOTAActive(for deviceId: UUID) -> Bool {
        otaPhase.isActive && (otaTargetDeviceId == nil || otaTargetDeviceId == deviceId)
    }

    func isOTAActiveForOtherDevice(_ deviceId: UUID) -> Bool {
        otaPhase.isActive && otaTargetDeviceId != nil && otaTargetDeviceId != deviceId
    }

    func isOTATargeted(to deviceId: UUID) -> Bool {
        otaTargetDeviceId == nil || otaTargetDeviceId == deviceId
    }

    // Declarative app command state (zero app-specific hardcoding)
    struct PendingAppCommand: Equatable {
        let deviceId: UUID
        let id: String
        let label: String
        let count: UInt16
    }
    struct DeviceCommands: Equatable, Identifiable {
        let deviceId: UUID
        let deviceName: String
        let app: String
        let commands: [MCULabAppCommandSpec]
        var id: UUID { deviceId }
    }
    @Published var pendingAppCommand: PendingAppCommand?
    @Published var appCommandStatus = ""
    @Published var deviceCommands: [UUID: DeviceCommands] = [:]

    var sortedDeviceCommands: [DeviceCommands] {
        deviceCommands.values.sorted {
            if $0.deviceName != $1.deviceName { return $0.deviceName < $1.deviceName }
            if $0.app != $1.app { return $0.app < $1.app }
            return $0.deviceId.uuidString < $1.deviceId.uuidString
        }
    }

    private struct OTASessionTracker {
        let deviceId: UUID
        let board: MCULabBoard
        let app: MCULabApp
        let imageName: String
        let sha256: String
        let startedAt: Date
        var beginSentAt: Date?
        var streamStartedAt: Date?
        var commitSentAt: Date?
        var rawBytes: Int = 0
        var wireBytes: Int = 0
        var packetCount: Int = 0
        var chunkSize: Int = 0
        var compression: MCULabOTACompression = .none
        var mcuBatteryStartMv: UInt16?
        var phoneBatteryStartPct: Int?
        var previousBatteryMonitoringEnabled: Bool = false
    }

    private var central: CBCentralManager?
    private var activeViewCount = 0
    private var deferredStopTask: Task<Void, Never>?
    private var peripherals: [UUID: CBPeripheral] = [:]
    private var otaPeripheral: CBPeripheral?
    private var otaControlChar: CBCharacteristic?
    private var otaDataChar: CBCharacteristic?
    private var otaStatusChar: CBCharacteristic?
    private var otaStatusSubscribed = false
    private var otaStreamTask: Task<Void, Never>?
    private var otaWriteAckContinuation: CheckedContinuation<Error?, Never>?
    private var otaWriteAckToken: UInt64 = 0
    private var otaWriteAckTimeoutTask: Task<Void, Never>?
    private var otaPhaseTimeoutTask: Task<Void, Never>?
    private var otaAutoResumeCount = 0
    private static let maxOTAAutoResumes = 2
    private var otaWirePayload: Data?
    private var otaWireCompression: MCULabOTACompression = .none
    private var otaSession: OTASessionTracker?
    private var pendingPostOTABatteryDeviceId: UUID?
    private var profilePeripheral: CBPeripheral?
    private var profileTargetDeviceId: UUID?
    private var profileTargetSampleId: UUID?
    private var profileConnectionTimeoutTask: Task<Void, Never>?
    private var awaitingProfileRead = false
    private var pendingCommandWritePeripheralId: UUID?
    private var inFlightAppCommand: PendingAppCommand?
    private var profileReassembler = MCULabBlobReassembler()
    private var coredumpReassembler = MCULabBlobReassembler()
    private var coredumpChar: CBCharacteristic?

    /// Google Cloud Monitoring rejects custom metric points written more often than once every 5 s per series.
    static let minAutoForwardInterval: TimeInterval = 5.5

    private var lastSeqByDevice: [UUID: UInt8] = [:]
    private var lastAutoForwardByDevice: [UUID: Date] = [:]
    private var simulatedSeq: UInt8 = 0
    private var simulatedWakeCount: UInt32 = 0
    private let defaults: UserDefaults
    private let attestKeys: any AppAttestKeyGenerating
    private let attestStore: any AppAttestStoring
    private let http: any AppAttestHTTPClient
    private let simulatedDeviceId = UUID()

    private let otaServiceUUID = CBUUID(string: MCULabProtocol.otaServiceUUIDString)
    private let otaControlUUID = CBUUID(string: MCULabProtocol.otaControlUUIDString)
    private let otaDataUUID = CBUUID(string: MCULabProtocol.otaDataUUIDString)
    private let otaStatusUUID = CBUUID(string: MCULabProtocol.otaStatusUUIDString)
    private let profileCharUUID = CBUUID(string: MCULabProtocol.profileCharUUIDString)
    private let coredumpCharUUID = CBUUID(string: MCULabProtocol.coredumpCharUUIDString)
    private let appCommandCharUUID = CBUUID(string: MCULabProtocol.appCommandCharUUIDString)

    init(
        defaults: UserDefaults = .standard,
        attestKeys: any AppAttestKeyGenerating = SystemAppAttestKeys(),
        attestStore: (any AppAttestStoring)? = nil,
        http: any AppAttestHTTPClient = URLSession.shared
    ) {
        self.defaults = defaults
        self.attestKeys = attestKeys
        self.attestStore = attestStore
            ?? AppAttestUserDefaultsStore(defaults: defaults, keychainAccount: Self.keychainAccount)
        self.http = http
        if let savedEndpoint = defaults.string(forKey: Self.endpointDefaultsKey), !savedEndpoint.isEmpty {
            self.otelEndpoint = savedEndpoint
        } else {
            self.otelEndpoint = MCULabProtocol.defaultOtelEndpoint
        }
        if defaults.object(forKey: Self.forwardingDefaultsKey) != nil {
            self.forwardingEnabled = defaults.bool(forKey: Self.forwardingDefaultsKey)
        } else {
            self.forwardingEnabled = true
        }
        if defaults.object(forKey: Self.appAttestEnabledDefaultsKey) != nil {
            self.useAppAttest = defaults.bool(forKey: Self.appAttestEnabledDefaultsKey)
        } else {
            self.useAppAttest = true
        }
        if defaults.object(forKey: Self.collectProfileDefaultsKey) != nil {
            self.collectDetailedProfile = defaults.bool(forKey: Self.collectProfileDefaultsKey)
        } else {
            self.collectDetailedProfile = true
        }
        super.init()
    }

    var isBluetoothUsable: Bool {
        bluetoothState == .poweredOn
    }

    var availabilitySummary: String {
        switch bluetoothState {
        case .poweredOn:
            return "Bluetooth is on."
        case .poweredOff:
            return "Turn on Bluetooth to scan for MCU Lab advertisements."
        case .unauthorized:
            return "Allow Bluetooth in Settings to scan for MCU Lab boards."
        case .unsupported:
            return "BLE needs a physical iPhone. Use Simulate Board on the Simulator."
        case .resetting:
            return "Bluetooth is resetting."
        case .unknown:
            return "Waiting for Bluetooth."
        @unknown default:
            return "Bluetooth is unavailable."
        }
    }

    /// Retain the BLE scanning & OTel forwarding session across MCU Lab views
    /// (device list and device detail) so pushing a detail screen never stops BLE.
    func retainSession() {
        deferredStopTask?.cancel()
        deferredStopTask = nil
        activeViewCount += 1
        if central == nil || !isScanning {
            start()
        }
    }

    /// Release a view's hold on the BLE session. Stops scanning once all MCU Lab
    /// views have disappeared (i.e. after leaving MCU Lab back to the launcher).
    func releaseSession() {
        activeViewCount = max(0, activeViewCount - 1)
        guard activeViewCount == 0 else {
            return
        }
        deferredStopTask?.cancel()
        deferredStopTask = Task { @MainActor [weak self] in
            try? await Task.sleep(for: .milliseconds(250))
            guard let self, !Task.isCancelled, self.activeViewCount == 0 else {
                return
            }
            self.deferredStopTask = nil
            self.stop()
        }
    }

    func start() {
        if central == nil {
            central = CBCentralManager(delegate: self, queue: nil)
        }
        applyBluetoothState(central?.state ?? .unknown)
    }

    func stop() {
        deferredStopTask?.cancel()
        deferredStopTask = nil
        otaStreamTask?.cancel()
        central?.stopScan()
        isScanning = false
        peripherals.removeAll()
    }

    func toggleScan() {
        if isScanning {
            stop()
            statusMessage = "Stopped scanning."
        } else {
            startScan()
        }
    }

    func startScan() {
        guard let central, central.state == .poweredOn else {
            statusMessage = availabilitySummary
            return
        }
        isScanning = true
        statusMessage = "Listening for MCU Lab BLE manufacturer bursts (0xFFFF)."
        // Allow duplicates so every new `seq` broadcast is delivered immediately.
        central.scanForPeripherals(
            withServices: nil,
            options: [CBCentralManagerScanOptionAllowDuplicatesKey: true]
        )
    }

    func updateEndpoint(_ value: String) {
        otelEndpoint = value
        defaults.set(value, forKey: Self.endpointDefaultsKey)
    }

    func updateForwardingEnabled(_ enabled: Bool) {
        forwardingEnabled = enabled
        defaults.set(enabled, forKey: Self.forwardingDefaultsKey)
    }

    func updateUseAppAttest(_ enabled: Bool) {
        useAppAttest = enabled
        defaults.set(enabled, forKey: Self.appAttestEnabledDefaultsKey)
    }

    // MARK: - BLE GATT OTA Update

    /// Stage a firmware binary for BLE OTA installation.
    func stageFirmware(data: Data, name: String, board: MCULabBoard? = nil) {
        guard !data.isEmpty, UInt32(data.count) <= MCULabProtocol.otaSlotBytes else {
            otaPhase = .failed("Firmware size (\(data.count) B) exceeds OTA slot (\(MCULabProtocol.otaSlotBytes) B).")
            otaStatusText = "Firmware size is out of bounds."
            return
        }
        let sha = MCULabProtocol.sha256Hex(data)
        stagedFirmwareData = data
        stagedFirmwareName = name
        stagedFirmwareSHA256 = sha
        stagedFirmwareBoard = board ?? selectedBoard
        otaTransferKind = .firmware
        otaTargetBoard = nil
        otaTargetDeviceId = nil
        otaPhase = .idle
        otaStatusText = "Staged \(name) (\(data.count) B, sha256 \(sha.prefix(12))…)."
    }

    /// Stage a synthetic test firmware binary on Simulator or when testing the OTA flow without GHCR.
    func stageSimulatedFirmware(board: MCULabBoard? = nil, app: MCULabApp? = nil) {
        let targetBoard = board ?? selectedBoard
        let targetApp = app ?? (targetBoard.compatibleApps.contains(selectedApp) ? selectedApp : (targetBoard.compatibleApps.first ?? .base))
        let target = MCULabFirmwareTarget(board: targetBoard, app: targetApp)
        var fake = Data(repeating: 0x00, count: 24)
        fake[0] = 0xE9 // ESP_IMAGE_HEADER_MAGIC
        let chipID = target.chipID
        fake[12] = UInt8(truncatingIfNeeded: chipID)
        fake[13] = UInt8(truncatingIfNeeded: chipID >> 8)
        fake.append(Data(repeating: 0xA5, count: 4096))
        stageFirmware(data: fake, name: "\(target.binName)-sim.bin", board: targetBoard)
    }

    /// Pull the latest published `mcu-lab` firmware layer from GHCR anonymously.
    /// When `tag` is nil, resolves recent `main` commits touching `mcu-lab` via the GitHub API
    /// and picks the newest 40-char commit SHA with a published GHCR manifest (never uses `:latest`).
    func pullLatestFirmwareFromGHCR(
        target: MCULabFirmwareTarget? = nil,
        tag: String? = nil
    ) async {
        let resolvedTarget = target ?? selectedFirmwareTarget
        let repo = resolvedTarget.ghcrRepo
        guard let tokenURL = URL(string: "https://ghcr.io/token?scope=repository:\(repo):pull") else {
            otaStatusText = "Invalid GHCR repository name."
            return
        }
        do {
            let candidateTags: [String]
            if let explicitTag = tag {
                candidateTags = [explicitTag]
            } else {
                otaStatusText = "Resolving latest \(resolvedTarget.binName) commit on main…"
                candidateTags = try await resolveRecentFirmwareCommitSHAs()
                guard !candidateTags.isEmpty else {
                    otaPhase = .failed("Could not resolve recent mcu-lab commits from GitHub.")
                    otaStatusText = "GitHub commit lookup returned no SHAs."
                    return
                }
            }

            otaStatusText = "Fetching anonymous GHCR token for \(repo)…"
            let (tokData, tokResp) = try await http.data(for: URLRequest(url: tokenURL))
            guard (tokResp as? HTTPURLResponse)?.statusCode == 200,
                  let tokJSON = try JSONSerialization.jsonObject(with: tokData) as? [String: Any],
                  let token = tokJSON["token"] as? String
            else {
                otaPhase = .failed("Could not fetch GHCR anonymous pull token.")
                otaStatusText = "GHCR token fetch failed."
                return
            }

            var resolvedTag: String?
            var resolvedDigest: String?
            for candidate in candidateTags {
                guard let manifestURL = URL(string: "https://ghcr.io/v2/\(repo)/manifests/\(candidate)") else {
                    continue
                }
                var manifestReq = URLRequest(url: manifestURL)
                manifestReq.setValue("Bearer \(token)", forHTTPHeaderField: "Authorization")
                manifestReq.setValue(
                    "application/vnd.oci.image.manifest.v1+json, application/vnd.docker.distribution.manifest.v2+json",
                    forHTTPHeaderField: "Accept"
                )
                let (manData, manResp) = try await http.data(for: manifestReq)
                if (manResp as? HTTPURLResponse)?.statusCode == 200,
                   let manJSON = try JSONSerialization.jsonObject(with: manData) as? [String: Any],
                   let layers = manJSON["layers"] as? [[String: Any]],
                   let firstLayer = layers.first,
                   let digest = firstLayer["digest"] as? String
                {
                    resolvedTag = candidate
                    resolvedDigest = digest
                    break
                }
            }

            guard let chosenTag = resolvedTag, let digest = resolvedDigest else {
                let checked = candidateTags.prefix(3).map { String($0.prefix(7)) }.joined(separator: ", ")
                otaPhase = .failed("No published GHCR image found for \(resolvedTarget.binName) (\(checked)).")
                otaStatusText = "No GHCR layer found for \(resolvedTarget.binName) (\(checked))."
                return
            }

            let shortTag = String(chosenTag.prefix(7))
            otaStatusText = "Downloading \(resolvedTarget.binName)@\(shortTag)…"
            guard let blobURL = URL(string: "https://ghcr.io/v2/\(repo)/blobs/\(digest)") else {
                return
            }
            var blobReq = URLRequest(url: blobURL)
            blobReq.setValue("Bearer \(token)", forHTTPHeaderField: "Authorization")
            let (blobData, blobResp) = try await http.data(for: blobReq)
            guard (blobResp as? HTTPURLResponse)?.statusCode == 200 else {
                otaPhase = .failed("GHCR blob download failed.")
                otaStatusText = "GHCR blob download failed."
                return
            }
            let expectedHex = digest.hasPrefix("sha256:")
                ? String(digest.dropFirst("sha256:".count)).lowercased()
                : digest.lowercased()
            let actualHex = MCULabProtocol.sha256Hex(blobData)
            guard actualHex == expectedHex else {
                otaPhase = .failed("GHCR layer SHA-256 mismatch (got \(actualHex.prefix(12))…, expected \(expectedHex.prefix(12))…).")
                otaStatusText = "GHCR layer digest verification failed."
                return
            }
            if let headerError = MCULabProtocol.validateESPImageHeader(
                blobData,
                expectedChipID: resolvedTarget.chipID
            ) {
                otaPhase = .failed("Chip mismatch for \(resolvedTarget.displayName): \(headerError)")
                otaStatusText = headerError
                return
            }
            stageFirmware(
                data: blobData,
                name: "\(resolvedTarget.binName)@\(shortTag) (\(digest.prefix(19)))",
                board: resolvedTarget.board
            )
        } catch {
            otaPhase = .failed(error.localizedDescription)
            otaStatusText = "GHCR pull error: \(error.localizedDescription)"
        }
    }

    private func resolveRecentFirmwareCommitSHAs() async throws -> [String] {
        let ghRepo = MCULabProtocol.defaultGitHubRepo
        let workflow = MCULabProtocol.defaultPublishWorkflow

        // Prefer successful `mcu-lab-publish.yml` workflow runs on `main`: CI tags GHCR
        // manifests with `${GITHUB_SHA}` (typically a PR merge commit), whereas GitHub's
        // `commits?path=mcu-lab` API omits merge commits and only returns branch commits.
        if let runsURL = URL(
            string: "https://api.github.com/repos/\(ghRepo)/actions/workflows/\(workflow)/runs?branch=main&status=success&per_page=5"
        ) {
            var req = URLRequest(url: runsURL)
            req.setValue("application/vnd.github+json", forHTTPHeaderField: "Accept")
            if let (data, resp) = try? await http.data(for: req),
               (resp as? HTTPURLResponse)?.statusCode == 200,
               let payload = try? JSONSerialization.jsonObject(with: data) as? [String: Any],
               let runs = payload["workflow_runs"] as? [[String: Any]]
            {
                let shas = Self.deduplicatedValidSHAs(runs.compactMap { $0["head_sha"] as? String })
                if !shas.isEmpty {
                    return shas
                }
            }
        }

        // Fallback: recent commits on `main` without a `path=` filter so merge commits are included.
        guard let url = URL(string: "https://api.github.com/repos/\(ghRepo)/commits?sha=main&per_page=15") else {
            return []
        }
        var req = URLRequest(url: url)
        req.setValue("application/vnd.github+json", forHTTPHeaderField: "Accept")
        let (data, resp) = try await http.data(for: req)
        guard (resp as? HTTPURLResponse)?.statusCode == 200,
              let commits = try JSONSerialization.jsonObject(with: data) as? [[String: Any]]
        else {
            return []
        }
        return Self.deduplicatedValidSHAs(commits.compactMap { $0["sha"] as? String })
    }

    private static func deduplicatedValidSHAs(_ raw: [String]) -> [String] {
        var seen = Set<String>()
        var result: [String] = []
        for entry in raw {
            let sha = entry.lowercased()
            guard sha.count == 40, seen.insert(sha).inserted else {
                continue
            }
            result.append(sha)
        }
        return result
    }

    /// Arm the iPhone to connect on the very next matching board BLE wake burst and stream the staged firmware.
    /// When `deviceId` is specified, only that specific peripheral will be flashed (safe when multiple
    /// identical boards are nearby).
    func armOTAUpdate(
        for deviceId: UUID? = nil,
        board: MCULabBoard? = nil,
        app: MCULabApp? = nil
    ) {
        if let board {
            selectedBoard = board
        }
        if let app, selectedBoard.compatibleApps.contains(app) {
            selectedApp = app
        }
        guard let data = stagedFirmwareData, !data.isEmpty else {
            otaStatusText = "Stage a firmware image first."
            return
        }
        let target = selectedFirmwareTarget
        if let err = MCULabProtocol.validateESPImageHeader(
            data,
            expectedChipID: target.chipID
        ) {
            otaPhase = .failed(err)
            otaStatusText = "Staged image does not match \(target.displayName): \(err)"
            return
        }
        otaTransferKind = .firmware
        otaTargetBoard = target.board
        otaTargetDeviceId = deviceId
        let deviceLabel = deviceId.flatMap { devices[$0]?.name } ?? target.displayName
        prepareAndArmTransfer(
            statusMessage: "Armed (\(data.count) B). Waiting for the next \(deviceLabel) wake burst to connect…"
        )
    }

    /// Stage and arm a `MCUP` photo album (or other app data blob) for BLE `BEGIN_DATA` transfer
    /// to `targetBoard`'s inactive OTA partition, after which the board restarts and displays it.
    func armDataBlobUpload(
        data: Data,
        name: String,
        targetBoard: MCULabBoard = .waveshareEPD75,
        deviceId: UUID? = nil
    ) {
        guard !data.isEmpty, UInt32(data.count) <= MCULabProtocol.otaSlotBytes else {
            otaPhase = .failed("Data size (\(data.count) B) exceeds slot (\(MCULabProtocol.otaSlotBytes) B).")
            otaStatusText = "Photo album size exceeds available flash slot."
            return
        }
        let sha = MCULabProtocol.sha256Hex(data)
        stagedFirmwareData = data
        stagedFirmwareName = name
        stagedFirmwareSHA256 = sha
        stagedFirmwareBoard = targetBoard
        otaTransferKind = .dataBlob
        otaTargetBoard = targetBoard
        otaTargetDeviceId = deviceId
        let deviceLabel = deviceId.flatMap { devices[$0]?.name } ?? targetBoard.displayName
        prepareAndArmTransfer(
            statusMessage: "Armed \(name) (\(data.count / 1024) KB). Waiting for \(deviceLabel) wake burst…"
        )
    }

    private func prepareAndArmTransfer(statusMessage: String) {
        // Tear down any lingering profile or prior OTA connection before arming.
        if let profileP = profilePeripheral {
            finishProfileOnlyConnectionIfNeeded(for: profileP, fallbackForward: true)
        }
        otaStreamTask?.cancel()
        otaStreamTask = nil
        otaPhaseTimeoutTask?.cancel()
        otaPhaseTimeoutTask = nil
        resumePendingOTAContinuations()
        restorePhoneBatteryMonitoringIfNeeded()
        otaSession = nil
        otaStatusSubscribed = false
        otaAutoResumeCount = 0
        if let peripheral = otaPeripheral {
            central?.cancelPeripheralConnection(peripheral)
            otaPeripheral = nil
            otaControlChar = nil
            otaDataChar = nil
            otaStatusChar = nil
        }
        otaPhase = .armed
        otaStatusText = statusMessage
        if !isScanning, isBluetoothUsable {
            startScan()
        }
    }

    /// Cancel an armed or in-progress OTA update.
    func cancelOTAUpdate() {
        otaStreamTask?.cancel()
        otaStreamTask = nil
        otaPhaseTimeoutTask?.cancel()
        otaPhaseTimeoutTask = nil
        resumePendingOTAContinuations()
        restorePhoneBatteryMonitoringIfNeeded()
        otaSession = nil
        otaStatusSubscribed = false
        otaAutoResumeCount = 0
        if let peripheral = otaPeripheral {
            if let ctrl = otaControlChar,
               let abortData = MCULabProtocol.encodeOTACommand(.abort).data(using: .utf8)
            {
                peripheral.writeValue(abortData, for: ctrl, type: .withResponse)
            }
            central?.cancelPeripheralConnection(peripheral)
        }
        otaPeripheral = nil
        otaControlChar = nil
        otaDataChar = nil
        otaStatusChar = nil
        otaTargetDeviceId = nil
        otaTargetBoard = nil
        otaPhase = .idle
        otaStatusText = otaTransferKind == .dataBlob ? "Photo transfer cancelled." : "OTA update cancelled."
    }

    /// Simulate a complete BLE OTA transfer (used when tapping Simulate Wake while OTA is armed).
    private func runSimulatedOTATransfer(deviceId: UUID) {
        guard let data = stagedFirmwareData else {
            return
        }
        let total = UInt32(data.count)
        let sha = stagedFirmwareSHA256
        let compressed = MCULabProtocol.deflateCompress(data)
        let useDeflate = compressed != nil && (compressed?.count ?? data.count) < data.count
        let wireBytes = useDeflate ? (compressed?.count ?? data.count) : data.count
        let packets = max(1, (wireBytes + 469) / 470)
        let streamMs = packets * 30
        let totalMs = 350 + 6_200 + streamMs + 280
        let now = Date()
        let startMv = devices[deviceId]?.latestSample.metrics.batteryMv
            ?? latestSample?.metrics.batteryMv
            ?? 3_840
        let targetApp: MCULabApp = otaTransferKind == .dataBlob ? .photo : selectedApp
        let report = MCULabOTAReport(
            board: activeTransferBoard,
            app: targetApp,
            imageName: stagedFirmwareName,
            sha256: sha,
            compression: useDeflate ? .deflate : .none,
            outcome: "ok",
            rawBytes: data.count,
            wireBytes: wireBytes,
            packetCount: packets,
            chunkSize: 480,
            startedAt: now.addingTimeInterval(-Double(totalMs) / 1_000.0),
            completedAt: now,
            connectMs: 350,
            eraseMs: 6_200,
            streamMs: streamMs,
            commitMs: 280,
            totalMs: totalMs,
            mcuBatteryStartMv: startMv,
            mcuBatteryEndMv: startMv > 25 ? startMv - 22 : startMv,
            phoneBatteryStartPct: readPhoneBatteryPercent(),
            phoneBatteryEndPct: readPhoneBatteryPercent()
        )
        lastOTAReport = report
        devices[deviceId]?.lastOTAReport = report
        if otaTransferKind == .firmware, var existing = devices[deviceId]?.latestProfile {
            existing.app = "\(activeTransferBoard.rawValue)-\(targetApp.rawValue)"
            devices[deviceId]?.latestProfile = existing
        }
        otaPhase = .streaming(written: total, total: total)
        otaPhase = .completed(sha256: sha)
        if otaTransferKind == .dataBlob {
            otaStatusText = "Sent \(stagedFirmwareName) (\(total) B, sha256 \(sha.prefix(12))…)."
        } else {
            otaStatusText = "Installed \(stagedFirmwareName) (\(total) B, sha256 \(sha.prefix(12))…)."
        }
        if forwardingEnabled {
            forwardOTAReportToOtel(report, deviceId: deviceId)
        }
    }

    private func readPhoneBatteryPercent() -> Int? {
        #if canImport(UIKit)
        let level = UIDevice.current.batteryLevel
        guard level >= 0 else { return nil }
        return Int((level * 100.0).rounded())
        #else
        return nil
        #endif
    }

    private func enablePhoneBatteryMonitoring() -> Bool {
        #if canImport(UIKit)
        let prev = UIDevice.current.isBatteryMonitoringEnabled
        UIDevice.current.isBatteryMonitoringEnabled = true
        return prev
        #else
        return false
        #endif
    }

    private func restorePhoneBatteryMonitoringIfNeeded() {
        #if canImport(UIKit)
        if let session = otaSession {
            UIDevice.current.isBatteryMonitoringEnabled = session.previousBatteryMonitoringEnabled
        }
        #endif
    }

    private func finalizeOTASession(outcome: String) {
        guard let session = otaSession else {
            return
        }
        let endPct = readPhoneBatteryPercent()
        restorePhoneBatteryMonitoringIfNeeded()
        otaSession = nil

        let now = Date()
        let beginAt = session.beginSentAt ?? now
        let streamAt = session.streamStartedAt ?? now
        let commitAt = session.commitSentAt ?? now
        let connectMs = max(0, Int((beginAt.timeIntervalSince(session.startedAt) * 1_000.0).rounded()))
        let eraseMs = session.beginSentAt != nil
            ? max(0, Int((streamAt.timeIntervalSince(beginAt) * 1_000.0).rounded()))
            : 0
        let streamMs = session.streamStartedAt != nil
            ? max(0, Int((commitAt.timeIntervalSince(streamAt) * 1_000.0).rounded()))
            : 0
        let commitMs = session.commitSentAt != nil
            ? max(0, Int((now.timeIntervalSince(commitAt) * 1_000.0).rounded()))
            : 0
        let totalMs = max(1, Int((now.timeIntervalSince(session.startedAt) * 1_000.0).rounded()))

        let report = MCULabOTAReport(
            board: session.board,
            app: session.app,
            imageName: session.imageName,
            sha256: session.sha256,
            compression: session.compression,
            outcome: outcome,
            rawBytes: session.rawBytes,
            wireBytes: session.wireBytes,
            packetCount: session.packetCount,
            chunkSize: session.chunkSize,
            startedAt: session.startedAt,
            completedAt: now,
            connectMs: connectMs,
            eraseMs: eraseMs,
            streamMs: streamMs,
            commitMs: commitMs,
            totalMs: totalMs,
            mcuBatteryStartMv: session.mcuBatteryStartMv,
            mcuBatteryEndMv: nil,
            phoneBatteryStartPct: session.phoneBatteryStartPct,
            phoneBatteryEndPct: endPct
        )
        lastOTAReport = report
        devices[session.deviceId]?.lastOTAReport = report
        if outcome == "ok" {
            pendingPostOTABatteryDeviceId = session.deviceId
        }
        if forwardingEnabled {
            forwardOTAReportToOtel(report, deviceId: session.deviceId)
        }
    }

    private func forwardOTAReportToOtel(_ report: MCULabOTAReport, deviceId: UUID) {
        let trimmed = otelEndpoint.trimmingCharacters(in: .whitespacesAndNewlines)
        guard let metricsURL = Self.resolveMetricsURL(from: trimmed),
              let baseURL = Self.resolveBaseURL(from: metricsURL)
        else {
            return
        }
        let tracesURL = Self.resolveTracesURL(from: baseURL)
        let timeNs = UInt64(report.completedAt.timeIntervalSince1970 * 1_000_000_000)
        let traceId = MCULabProtocol.randomHex(byteCount: 16)
        let rootSpanId = MCULabProtocol.randomHex(byteCount: 8)
        let traceparent = "00-\(traceId)-\(rootSpanId)-01"
        latestTraceId = traceId
        devices[deviceId]?.latestTraceId = traceId

        let metricsJSON = MCULabProtocol.formatOTAOTLPMetricsJSON(
            deviceId: deviceId.uuidString,
            report: report,
            timeUnixNano: timeNs
        )
        let traceJSON = MCULabProtocol.formatOTAOTLPTraceJSON(
            traceId: traceId,
            rootSpanId: rootSpanId,
            deviceId: deviceId.uuidString,
            report: report
        )
        guard let metricsBody = metricsJSON.data(using: .utf8),
              let traceBody = traceJSON.data(using: .utf8)
        else {
            return
        }
        let shouldAttest = useAppAttest
        Task { @MainActor in
            do {
                let metricsResult = try await self.postOTLP(
                    body: metricsBody,
                    url: metricsURL,
                    baseURL: baseURL,
                    action: "metrics",
                    authorizeWithAppAttest: shouldAttest,
                    traceparent: traceparent
                )
                let traceResult = try await self.postOTLP(
                    body: traceBody,
                    url: tracesURL,
                    baseURL: baseURL,
                    action: "traces",
                    authorizeWithAppAttest: shouldAttest,
                    traceparent: nil
                )
                if (200..<300).contains(metricsResult.status) {
                    self.forwardedCount += 1
                    self.devices[deviceId]?.forwardedCount += 1
                    self.lastForwardStatus = "Exported OTA report (\(String(format: "%.1f", Double(report.totalMs) / 1000.0)) s, trace \(traceId.prefix(8))…, HTTP \(traceResult.status))."
                }
            } catch {
                self.lastForwardStatus = "OTA report export failed: \(error.localizedDescription)"
            }
        }
    }

    private func resumePendingOTAContinuations() {
        otaWriteAckTimeoutTask?.cancel()
        otaWriteAckTimeoutTask = nil
        otaWriteAckToken &+= 1
        if let ack = otaWriteAckContinuation {
            otaWriteAckContinuation = nil
            ack.resume(returning: nil)
        }
    }

    private func armOTAPhaseTimeout(seconds: Int, message: String) {
        otaPhaseTimeoutTask?.cancel()
        otaPhaseTimeoutTask = Task { @MainActor [weak self] in
            try? await Task.sleep(for: .seconds(seconds))
            guard let self, !Task.isCancelled else { return }
            self.otaPhaseTimeoutTask = nil
            self.otaStreamTask?.cancel()
            self.otaStreamTask = nil
            self.resumePendingOTAContinuations()
            self.finalizeOTASession(outcome: "error: \(message)")
            self.otaPhase = .failed(message)
            self.otaStatusText = "OTA timed out: \(message)"
            if let peripheral = self.otaPeripheral {
                self.central?.cancelPeripheralConnection(peripheral)
            }
        }
    }

    private func waitForOTAWriteAck() async -> Error? {
        await withCheckedContinuation { (continuation: CheckedContinuation<Error?, Never>) in
            otaWriteAckTimeoutTask?.cancel()
            otaWriteAckToken &+= 1
            let token = otaWriteAckToken
            otaWriteAckContinuation?.resume(returning: nil)
            otaWriteAckContinuation = continuation
            otaWriteAckTimeoutTask = Task { @MainActor [weak self] in
                try? await Task.sleep(for: .seconds(5))
                guard let self,
                      !Task.isCancelled,
                      self.otaWriteAckToken == token,
                      let pending = self.otaWriteAckContinuation
                else {
                    return
                }
                self.otaWriteAckContinuation = nil
                self.otaWriteAckTimeoutTask = nil
                let timeout = NSError(
                    domain: "MCULabOTA",
                    code: 1,
                    userInfo: [NSLocalizedDescriptionKey: "Timed out waiting for BLE write acknowledgement."]
                )
                pending.resume(returning: timeout)
            }
        }
    }

    private func beginOTAConnection(to peripheral: CBPeripheral) {
        guard let central, central.state == .poweredOn else {
            return
        }
        if let profileP = profilePeripheral {
            finishProfileOnlyConnectionIfNeeded(for: profileP, fallbackForward: true)
        }
        restorePhoneBatteryMonitoringIfNeeded()
        let prevBatteryMon = enablePhoneBatteryMonitoring()
        let preMcuMv = history.first(where: { $0.deviceId == peripheral.identifier })?.metrics.batteryMv
            ?? latestSample?.metrics.batteryMv
        let targetBoard = activeTransferBoard
        let targetApp: MCULabApp = otaTransferKind == .dataBlob ? .photo : selectedApp
        otaSession = OTASessionTracker(
            deviceId: peripheral.identifier,
            board: targetBoard,
            app: targetApp,
            imageName: stagedFirmwareName,
            sha256: stagedFirmwareSHA256,
            startedAt: Date(),
            mcuBatteryStartMv: (preMcuMv ?? 0) > 0 ? preMcuMv : nil,
            phoneBatteryStartPct: readPhoneBatteryPercent(),
            previousBatteryMonitoringEnabled: prevBatteryMon
        )
        otaStatusSubscribed = false
        otaWirePayload = nil
        otaWireCompression = .none
        otaPeripheral = peripheral
        peripheral.delegate = self
        otaPhase = .connecting
        let label = otaTransferKind == .dataBlob ? "photo transfer" : "OTA"
        otaStatusText = "Caught wake burst! Connecting to \(peripheral.name ?? targetBoard.gapName) for \(label)…"
        central.connect(peripheral, options: nil)
    }

    private func sendOTABeginIfReady() {
        guard let peripheral = otaPeripheral,
              let ctrl = otaControlChar,
              otaDataChar != nil,
              otaStatusChar != nil,
              otaStatusSubscribed,
              let firmware = stagedFirmwareData
        else {
            return
        }
        guard otaPhase == .connecting else {
            return
        }
        otaPhase = .erasing
        if let compressed = MCULabProtocol.deflateCompress(firmware), compressed.count < firmware.count {
            otaWirePayload = compressed
            otaWireCompression = .deflate
        } else {
            otaWirePayload = firmware
            otaWireCompression = .none
        }
        otaSession?.beginSentAt = Date()
        otaSession?.rawBytes = firmware.count
        otaSession?.wireBytes = otaWirePayload?.count ?? firmware.count
        otaSession?.compression = otaWireCompression
        let cmd: MCULabOTACommand = switch otaTransferKind {
        case .firmware:
            .begin(
                size: UInt32(firmware.count),
                sha256: stagedFirmwareSHA256,
                compression: otaWireCompression
            )
        case .dataBlob:
            .beginData(
                size: UInt32(firmware.count),
                sha256: stagedFirmwareSHA256,
                compression: otaWireCompression
            )
        }
        let kindLabel = otaTransferKind == .dataBlob ? "photo transfer" : "OTA session"
        otaStatusText = "Starting \(kindLabel) for \(firmware.count) bytes…"
        armOTAPhaseTimeout(seconds: 15, message: "No READY response from board after BEGIN.")
        if let encoded = MCULabProtocol.encodeOTACommand(cmd).data(using: .utf8) {
            peripheral.writeValue(encoded, for: ctrl, type: .withResponse)
        }
    }

    private func startStreamingOTAChunks(fromOffset startOffset: UInt32 = 0) {
        guard let peripheral = otaPeripheral,
              let dataChar = otaDataChar,
              let ctrlChar = otaControlChar,
              let firmware = stagedFirmwareData
        else {
            return
        }
        otaPhaseTimeoutTask?.cancel()
        otaPhaseTimeoutTask = nil
        otaStreamTask?.cancel()
        resumePendingOTAContinuations()
        let wirePayload = otaWirePayload ?? firmware
        let mtu = max(peripheral.maximumWriteValueLength(for: .withoutResponse), 180)
        let chunkSize = min(mtu, 480)
        let chunks = MCULabProtocol.chunkFirmwareFramed(
            wirePayload,
            startingAt: startOffset,
            maxPacketBytes: chunkSize
        )
        otaSession?.streamStartedAt = Date()
        otaSession?.packetCount = chunks.count
        otaSession?.chunkSize = chunkSize
        let total = UInt32(firmware.count)
        let wireTotal = UInt32(max(wirePayload.count, 1))
        let initialWritten = otaWireCompression == .deflate
            ? UInt32(Double(startOffset) / Double(wireTotal) * Double(total))
            : startOffset
        otaPhase = .streaming(written: initialWritten, total: total)
        let resumeNote = startOffset > 0 ? " (resuming at \(startOffset) B)" : ""
        if otaWireCompression == .deflate {
            let pctSaved = Int((1.0 - Double(wirePayload.count) / Double(max(firmware.count, 1))) * 100.0)
            otaStatusText = "Streaming \(wirePayload.count) B deflate (\(pctSaved)% smaller than \(total) B)\(resumeNote) in \(chunks.count) ACKed BLE packets…"
        } else {
            otaStatusText = "Streaming \(total) bytes\(resumeNote) in \(chunks.count) ACKed BLE packets (\(chunkSize) B/pkt)…"
        }

        otaStreamTask = Task { @MainActor [weak self] in
            var sentWireBytes: UInt32 = startOffset
            for item in chunks {
                guard let self, !Task.isCancelled else { return }
                // Send every framed chunk with `.withResponse` so BLE ATT provides end-to-end
                // flow control and NimBLE finishes `esp_ota_write` before the next packet arrives.
                peripheral.writeValue(item.frame, for: dataChar, type: .withResponse)
                if let writeError = await self.waitForOTAWriteAck() {
                    if Task.isCancelled { return }
                    if sentWireBytes > startOffset, self.otaAutoResumeCount < Self.maxOTAAutoResumes {
                        self.otaAutoResumeCount += 1
                        self.restorePhoneBatteryMonitoringIfNeeded()
                        self.otaSession = nil
                        self.otaPhase = .armed
                        self.otaStatusText = "BLE write hiccup (\(writeError.localizedDescription)); auto-resuming on next wake (\(self.otaAutoResumeCount)/\(Self.maxOTAAutoResumes))…"
                        self.central?.cancelPeripheralConnection(peripheral)
                        return
                    }
                    self.finalizeOTASession(outcome: "error: \(writeError.localizedDescription)")
                    self.otaPhase = .failed(writeError.localizedDescription)
                    self.otaStatusText = "OTA write failed: \(writeError.localizedDescription)"
                    self.central?.cancelPeripheralConnection(peripheral)
                    return
                }
                sentWireBytes += UInt32(item.payloadCount)
                let progressWritten: UInt32
                if self.otaWireCompression == .deflate {
                    progressWritten = min(total, UInt32(Double(sentWireBytes) / Double(wireTotal) * Double(total)))
                } else {
                    progressWritten = min(total, sentWireBytes)
                }
                self.otaPhase = .streaming(written: progressWritten, total: total)
            }
            guard let self, !Task.isCancelled else { return }
            self.otaSession?.commitSentAt = Date()
            self.otaPhase = .committing
            if self.otaTransferKind == .dataBlob {
                self.otaStatusText = "Verifying SHA-256 on \(self.activeTransferBoard.displayName) and restarting to display…"
            } else {
                self.otaStatusText = "Verifying SHA-256 on \(self.selectedFirmwareTarget.displayName) and switching active OTA slot…"
            }
            self.armOTAPhaseTimeout(seconds: 15, message: "No OK confirmation from board after COMMIT.")
            if let commitData = MCULabProtocol.encodeOTACommand(.commit).data(using: .utf8) {
                peripheral.writeValue(commitData, for: ctrlChar, type: .withResponse)
            }
        }
    }

    func handleOTAStatusNotification(_ line: String) {
        guard let parsed = MCULabProtocol.parseOTAStatus(line) else {
            return
        }
        switch parsed {
        case .idle:
            break
        case .ready(_, let offset):
            if case .streaming = otaPhase {
                // Ignore duplicate READY notifications once ACKed streaming is already active.
                return
            }
            startStreamingOTAChunks(fromOffset: offset)
        case .progress(let written, let total):
            guard case .streaming = otaPhase else {
                // Ignore trailing PROGRESS notifications after we have already entered `.committing`.
                return
            }
            otaPhase = .streaming(written: written, total: total)
            let pct = total > 0 ? Int((Double(written) / Double(total) * 100).rounded()) : 0
            otaStatusText = "Flashing inactive slot: \(written)/\(total) bytes (\(pct)%)."
        case .ok(let sha256):
            otaPhaseTimeoutTask?.cancel()
            otaPhaseTimeoutTask = nil
            otaStreamTask?.cancel()
            resumePendingOTAContinuations()
            otaAutoResumeCount = 0
            finalizeOTASession(outcome: "ok")
            otaPhase = .completed(sha256: sha256)
            if otaTransferKind == .dataBlob {
                otaStatusText = "Photos verified (\(sha256.prefix(12))…). \(activeTransferBoard.displayName) is restarting to display."
            } else {
                otaStatusText = "Update verified (\(sha256.prefix(12))…). \(selectedFirmwareTarget.displayName) is rebooting into the new slot."
            }
            if let peripheral = otaPeripheral {
                central?.cancelPeripheralConnection(peripheral)
            }
        case .error(let message):
            otaPhaseTimeoutTask?.cancel()
            otaPhaseTimeoutTask = nil
            otaStreamTask?.cancel()
            resumePendingOTAContinuations()
            otaAutoResumeCount = 0
            finalizeOTASession(outcome: "error: \(message)")
            otaPhase = .failed(message)
            otaStatusText = "OTA error: \(message)"
            if let peripheral = otaPeripheral {
                central?.cancelPeripheralConnection(peripheral)
            }
        }
    }

    // MARK: - Telemetry & OTLP Forwarding

    /// Inject a realistic wake-cycle telemetry packet for testing on Simulator or without a board nearby.
    func injectSimulatedWake(
        for deviceId: UUID? = nil,
        board: MCULabBoard? = nil,
        app: MCULabApp? = nil
    ) {
        let targetId = deviceId ?? simulatedDeviceId
        let existingDevice = devices[targetId]
        let resolvedBoard = board ?? existingDevice?.board ?? selectedBoard
        let resolvedApp = app
            ?? existingDevice?.installedApp
            ?? (resolvedBoard.compatibleApps.contains(selectedApp)
                ? selectedApp
                : (resolvedBoard.compatibleApps.first ?? .base))

        simulatedSeq = simulatedSeq &+ 1
        simulatedWakeCount += 1

        let hasEpd = resolvedBoard.capabilities.contains(.epd75)
        let isPartial = (simulatedWakeCount % 10) != 0
        var flags: UInt8 = MCULabProtocol.flagDeepSleepWake
            | ((resolvedBoard.boardID & 0x0F) << 4)
        if hasEpd {
            flags |= MCULabProtocol.flagEpdAttached
            if isPartial {
                flags |= MCULabProtocol.flagEpdPartial
            }
        }

        let metrics = MCULabMetrics(
            seq: simulatedSeq,
            flags: flags,
            wakeCount: simulatedWakeCount,
            sensorUs: 1_380 + UInt32((simulatedWakeCount * 73) % 350),
            computeUs: 3_920 + UInt32((simulatedWakeCount * 131) % 600),
            epdRefreshUs: hasEpd ? (isPartial ? 320_400 : 1_852_000) : 0,
            radioUs: simulatedWakeCount == 1 ? 0 : 150_800,
            batteryMv: UInt16(max(3_300, 4_050 - Int(simulatedWakeCount % 400)))
        )
        let mfg = MCULabProtocol.encodeManufacturerData(metrics)
        let simulatedProfile = collectDetailedProfile
            ? MCULabProtocol.simulatedWakeProfile(for: metrics, app: resolvedApp)
            : nil
        ingestManufacturerData(
            mfg,
            deviceId: targetId,
            deviceName: existingDevice?.name ?? resolvedBoard.gapName,
            rssi: -54,
            profile: simulatedProfile
        )
        if otaPhase == .armed, (otaTargetDeviceId == nil || otaTargetDeviceId == targetId) {
            runSimulatedOTATransfer(deviceId: targetId)
        }
    }

    /// Arm a declarative app command to be written to `APP_COMMAND_CHAR_UUID` on the next
    /// BLE wake burst from `deviceId`, after which iOS disconnects so the board executes
    /// the command with BLE radio completely quiet.
    func armAppCommand(_ spec: MCULabAppCommandSpec, count: UInt16, deviceId: UUID) {
        let clamped = max(1, min(count, MCULabProtocol.maxAppCommandCount))
        pendingAppCommand = PendingAppCommand(
            deviceId: deviceId,
            id: spec.id,
            label: spec.label,
            count: clamped
        )
        let suffix = clamped > 1 ? " ×\(clamped)" : ""
        appCommandStatus = "Armed '\(spec.label)'\(suffix). Waiting for next wake burst…"
        if !isScanning, isBluetoothUsable {
            startScan()
        }
    }

    /// Cancel an armed app command before it is sent to the board.
    func cancelAppCommand() {
        pendingAppCommand = nil
        appCommandStatus = "Command cancelled."
    }

    /// Parse a raw `CBAdvertisementDataManufacturerDataKey` buffer, deduplicate by `seq`,
    /// update per-device state, append to history, and optionally forward to the configured OTLP/HTTP endpoint.
    @discardableResult
    func ingestManufacturerData(
        _ mfgData: Data,
        deviceId: UUID,
        deviceName: String,
        rssi: Int,
        now: Date = Date(),
        profile: MCULabWakeProfile? = nil
    ) -> Bool {
        guard let metrics = MCULabProtocol.decodeManufacturerData(mfgData) else {
            return false
        }
        // Capture post-reboot MCU battery voltage from the first wake burst after a completed OTA.
        if pendingPostOTABatteryDeviceId == deviceId, metrics.batteryMv > 0 {
            pendingPostOTABatteryDeviceId = nil
            if var report = lastOTAReport {
                report.mcuBatteryEndMv = metrics.batteryMv
                lastOTAReport = report
            }
            if var devReport = devices[deviceId]?.lastOTAReport {
                devReport.mcuBatteryEndMv = metrics.batteryMv
                devices[deviceId]?.lastOTAReport = devReport
            }
        }
        // If an OTA update is armed and this advertisement comes from the matching device
        // (or matching board when no specific deviceId was targeted), connect immediately during
        // its wake window, even if we already saw an earlier advertisement packet from this same burst!
        let advBoardID = metrics.boardID
        let targetBoard = activeTransferBoard
        let matchesOTATarget: Bool
        if let targetDeviceId = otaTargetDeviceId {
            matchesOTATarget = (deviceId == targetDeviceId)
        } else {
            matchesOTATarget = advBoardID == targetBoard.boardID
                || (advBoardID == 0 && targetBoard == .xiaoESP32C3)
        }
        if otaPhase == .armed, matchesOTATarget, let peripheral = peripherals[deviceId] {
            beginOTAConnection(to: peripheral)
        }

        // Deduplicate repeated frames from the same advertisement burst before
        // recording history or initiating a GATT profile pull.
        let hasArmedCommand = pendingAppCommand?.deviceId == deviceId
        if lastSeqByDevice[deviceId] == metrics.seq {
            // Keep reachability metadata (RSSI and lastSeenAt) fresh even for duplicate seq packets.
            if var existing = devices[deviceId] {
                existing.rssi = rssi
                existing.lastSeenAt = now
                if !deviceName.isEmpty {
                    existing.name = deviceName
                }
                devices[deviceId] = existing
            }
            // If a declarative app command was armed after we recorded this burst's `seq`,
            // still connect during its wake window, attaching any profile to *this device's*
            // sample for that burst (new bursts take the normal path below).
            if hasArmedCommand,
               otaPhase == .idle,
               profilePeripheral == nil,
               let peripheral = peripherals[deviceId],
               let burstSample = history.first(where: { $0.deviceId == deviceId })
            {
                beginProfileConnection(to: peripheral, deviceId: deviceId, sampleId: burstSample.id)
            }
            return false
        }
        lastSeqByDevice[deviceId] = metrics.seq

        let sample = MCULabSample(
            id: UUID(),
            deviceId: deviceId,
            deviceName: deviceName,
            rssi: rssi,
            receivedAt: now,
            metrics: metrics,
            profile: profile
        )
        latestSample = sample
        history.insert(sample, at: 0)
        if history.count > 25 {
            history = Array(history.prefix(25))
        }
        upsertDevice(sample: sample, now: now)
        statusMessage = "Wake #\(metrics.wakeCount) (seq \(metrics.seq)) from \(deviceName) at \(rssi) dBm."

        var initiatedProfilePull = false
        if (collectDetailedProfile || hasArmedCommand),
           profile == nil,
           otaPhase == .idle,
           profilePeripheral == nil,
           let peripheral = peripherals[deviceId]
        {
            beginProfileConnection(to: peripheral, deviceId: deviceId, sampleId: sample.id)
            initiatedProfilePull = true
        }

        if let profile {
            updateDeviceCommands(from: profile, deviceId: deviceId, deviceName: deviceName)
            updateCommandProgress(from: profile)
        }

        if forwardingEnabled, !initiatedProfilePull {
            forwardToOtel(sample: sample)
        }
        return true
    }

    private func upsertDevice(sample: MCULabSample, now: Date) {
        let board = sample.metrics.inferredBoard
        if var existing = devices[sample.deviceId] {
            existing.name = sample.deviceName
            existing.board = board
            existing.rssi = sample.rssi
            existing.lastSeenAt = now
            existing.latestSample = sample
            if let profile = sample.profile {
                existing.latestProfile = profile
            }
            existing.history.insert(sample, at: 0)
            if existing.history.count > 25 {
                existing.history = Array(existing.history.prefix(25))
            }
            devices[sample.deviceId] = existing
        } else {
            devices[sample.deviceId] = MCULabDevice(
                id: sample.deviceId,
                name: sample.deviceName,
                board: board,
                rssi: sample.rssi,
                firstSeenAt: now,
                lastSeenAt: now,
                latestSample: sample,
                latestProfile: sample.profile,
                history: [sample],
                commands: sample.profile?.commands ?? [],
                latestTraceId: nil,
                resolvedHotspots: [:],
                forwardedCount: 0,
                lastOTAReport: nil
            )
        }
    }

    func saveCollectDetailedProfile(_ enabled: Bool) {
        collectDetailedProfile = enabled
        defaults.set(enabled, forKey: Self.collectProfileDefaultsKey)
    }

    private func beginProfileConnection(to peripheral: CBPeripheral, deviceId: UUID, sampleId: UUID) {
        guard let central, central.state == .poweredOn else {
            return
        }
        profileConnectionTimeoutTask?.cancel()
        profilePeripheral = peripheral
        profileTargetDeviceId = deviceId
        profileTargetSampleId = sampleId
        awaitingProfileRead = false
        peripheral.delegate = self
        central.connect(peripheral, options: nil)
        // Guard against missed wake windows or dropped profile notification chunks so a
        // stalled connection never holds the board's single MAX_CONNECTIONS=1 slot open.
        profileConnectionTimeoutTask = Task { @MainActor [weak self] in
            try? await Task.sleep(for: .seconds(5))
            guard let self,
                  !Task.isCancelled,
                  self.profilePeripheral?.identifier == peripheral.identifier
            else {
                return
            }
            if self.pendingAppCommand?.deviceId == deviceId {
                self.appCommandStatus = "Missed wake window — still armed for next wake…"
            }
            self.finishProfileOnlyConnectionIfNeeded(for: peripheral, fallbackForward: true)
        }
    }

    private func updateDeviceCommands(
        from profile: MCULabWakeProfile,
        deviceId: UUID,
        deviceName: String
    ) {
        if let commands = profile.commands, !commands.isEmpty {
            let entry = DeviceCommands(
                deviceId: deviceId,
                deviceName: deviceName,
                app: profile.app ?? "",
                commands: commands
            )
            if deviceCommands[deviceId] != entry {
                deviceCommands[deviceId] = entry
            }
            devices[deviceId]?.commands = commands
        } else {
            deviceCommands.removeValue(forKey: deviceId)
            devices[deviceId]?.commands = []
        }
    }

    private func updateCommandProgress(from profile: MCULabWakeProfile) {
        guard let runAttr = profile.attrs?["mcu.cmd.run"], !runAttr.isEmpty else {
            return
        }
        let cmdName = profile.attrs?["mcu.cmd"] ?? "command"
        let parts = runAttr.split(separator: "/")
        if parts.count == 2, let cur = Int(parts[0]), let total = Int(parts[1]), cur >= total {
            appCommandStatus = "Completed '\(cmdName)' (\(cur)/\(total))."
        } else {
            appCommandStatus = "Received run \(runAttr) of '\(cmdName)'…"
        }
    }

    private func attachWakeProfile(_ profile: MCULabWakeProfile, deviceId: UUID) {
        var updatedSample: MCULabSample?
        if let targetId = profileTargetSampleId,
           let idx = history.firstIndex(where: { $0.id == targetId })
        {
            history[idx].profile = profile
            updatedSample = history[idx]
        } else if let idx = history.firstIndex(where: { $0.deviceId == deviceId && $0.metrics.wakeCount == profile.wakeCount }) {
            history[idx].profile = profile
            updatedSample = history[idx]
        }
        if let updatedSample, latestSample?.id == updatedSample.id {
            latestSample = updatedSample
        } else if var latest = latestSample, updatedSample == nil, latest.deviceId == deviceId {
            latest.profile = profile
            latestSample = latest
            updatedSample = latest
        }
        if var dev = devices[deviceId] {
            dev.latestProfile = profile
            if let targetId = profileTargetSampleId,
               let idx = dev.history.firstIndex(where: { $0.id == targetId })
            {
                dev.history[idx].profile = profile
                if dev.latestSample.id == targetId {
                    dev.latestSample = dev.history[idx]
                }
            } else if let idx = dev.history.firstIndex(where: { $0.metrics.wakeCount == profile.wakeCount }) {
                dev.history[idx].profile = profile
                if dev.latestSample.id == dev.history[idx].id {
                    dev.latestSample = dev.history[idx]
                }
            } else {
                dev.latestSample.profile = profile
            }
            devices[deviceId] = dev
        }
        let resolvedName = updatedSample?.deviceName
            ?? devices[deviceId]?.name
            ?? history.first(where: { $0.deviceId == deviceId })?.deviceName
            ?? "MCU-LAB"
        updateDeviceCommands(from: profile, deviceId: deviceId, deviceName: resolvedName)
        updateCommandProgress(from: profile)
        if forwardingEnabled, let updatedSample {
            forwardToOtel(sample: updatedSample)
        }
    }

    private func finishProfileOnlyConnectionIfNeeded(for peripheral: CBPeripheral, fallbackForward: Bool) {
        guard profilePeripheral?.identifier == peripheral.identifier else {
            return
        }
        profileConnectionTimeoutTask?.cancel()
        profileConnectionTimeoutTask = nil
        let targetDeviceId = profileTargetDeviceId
        let targetSampleId = profileTargetSampleId
        profilePeripheral = nil
        profileTargetDeviceId = nil
        profileTargetSampleId = nil
        awaitingProfileRead = false
        if pendingCommandWritePeripheralId == peripheral.identifier {
            pendingCommandWritePeripheralId = nil
        }
        if let inFlight = inFlightAppCommand, inFlight.deviceId == peripheral.identifier {
            inFlightAppCommand = nil
            if pendingAppCommand == nil {
                pendingAppCommand = inFlight
                appCommandStatus = "BLE link closed before ack — retrying '\(inFlight.label)' on next wake…"
            }
        }
        if otaPeripheral?.identifier != peripheral.identifier {
            central?.cancelPeripheralConnection(peripheral)
        }
        if fallbackForward, forwardingEnabled {
            if let targetSampleId,
               let sample = history.first(where: { $0.id == targetSampleId && $0.profile == nil })
            {
                forwardToOtel(sample: sample)
            } else if let targetDeviceId,
                      let latest = latestSample,
                      latest.deviceId == targetDeviceId,
                      latest.profile == nil
            {
                forwardToOtel(sample: latest)
            }
        }
    }

    func forwardLatestSampleNow() {
        guard let sample = latestSample else {
            lastForwardStatus = "Receive or simulate a wake packet before forwarding."
            return
        }
        forwardToOtel(sample: sample, isManual: true)
    }

    func forwardLatestSampleNow(for deviceId: UUID) {
        guard let sample = devices[deviceId]?.latestSample else {
            lastForwardStatus = "No wake sample for this board yet."
            return
        }
        forwardToOtel(sample: sample, isManual: true)
    }

    private func forwardToOtel(sample: MCULabSample, isManual: Bool = false) {
        if !isManual,
           let lastForwarded = lastAutoForwardByDevice[sample.deviceId],
           sample.receivedAt.timeIntervalSince(lastForwarded) < Self.minAutoForwardInterval
        {
            return
        }
        lastAutoForwardByDevice[sample.deviceId] = sample.receivedAt

        let trimmed = otelEndpoint.trimmingCharacters(in: .whitespacesAndNewlines)
        guard let metricsURL = Self.resolveMetricsURL(from: trimmed),
              let baseURL = Self.resolveBaseURL(from: metricsURL)
        else {
            lastForwardStatus = "Invalid OTLP URL: \(trimmed)"
            return
        }
        let tracesURL = Self.resolveTracesURL(from: baseURL)
        let timeNs = UInt64(sample.receivedAt.timeIntervalSince1970 * 1_000_000_000)
        let traceId = MCULabProtocol.randomHex(byteCount: 16)
        let rootSpanId = MCULabProtocol.randomHex(byteCount: 8)
        let traceparent = "00-\(traceId)-\(rootSpanId)-01"
        latestTraceId = traceId
        devices[sample.deviceId]?.latestTraceId = traceId

        let metricsJSON = MCULabProtocol.formatOTLPJSON(
            deviceId: sample.deviceId.uuidString,
            metrics: sample.metrics,
            rssi: sample.rssi,
            timeUnixNano: timeNs,
            profile: sample.profile
        )
        let traceJSON = MCULabProtocol.formatOTLPTraceJSON(
            traceId: traceId,
            rootSpanId: rootSpanId,
            deviceId: sample.deviceId.uuidString,
            metrics: sample.metrics,
            rssi: sample.rssi,
            timeUnixNano: timeNs,
            profile: sample.profile
        )
        guard let metricsBody = metricsJSON.data(using: .utf8),
              let traceBody = traceJSON.data(using: .utf8)
        else {
            return
        }

        let wakeNumber = sample.metrics.wakeCount
        let deviceId = sample.deviceId
        let shouldAttest = useAppAttest
        lastForwardStatus = "POSTing wake #\(wakeNumber) metrics + trace to \(metricsURL.host ?? trimmed)…"
        Task { @MainActor in
            do {
                let metricsResult = try await self.postOTLP(
                    body: metricsBody,
                    url: metricsURL,
                    baseURL: baseURL,
                    action: "metrics",
                    authorizeWithAppAttest: shouldAttest,
                    traceparent: traceparent
                )
                guard (200..<300).contains(metricsResult.status) else {
                    let detail = metricsResult.errorMessage.map { " (\($0))" } ?? ""
                    self.lastForwardStatus = "Collector returned HTTP \(metricsResult.status) for wake #\(wakeNumber)\(detail)."
                    return
                }
                let traceResult = try await self.postOTLP(
                    body: traceBody,
                    url: tracesURL,
                    baseURL: baseURL,
                    action: "traces",
                    authorizeWithAppAttest: shouldAttest,
                    traceparent: nil
                )
                self.forwardedCount += 1
                self.devices[deviceId]?.forwardedCount += 1
                if (200..<300).contains(traceResult.status) {
                    if let body = traceResult.responseBody,
                       let decoded = try? JSONDecoder().decode(TraceIngestResponse.self, from: body),
                       let hotspots = decoded.resolvedHotspots
                    {
                        for (pc, sym) in hotspots {
                            self.resolvedHotspots[pc] = sym
                            self.devices[deviceId]?.resolvedHotspots[pc] = sym
                        }
                    }
                    self.lastForwardStatus = shouldAttest
                        ? "Exported wake #\(wakeNumber) metrics + trace (HTTP \(metricsResult.status), trace \(traceId.prefix(8))…)."
                        : "Exported wake #\(wakeNumber) metrics + trace (HTTP \(metricsResult.status))."
                } else {
                    self.lastForwardStatus = "Exported wake #\(wakeNumber) metrics (HTTP \(metricsResult.status)); trace returned HTTP \(traceResult.status)."
                }
            } catch {
                self.lastForwardStatus = "Export failed: \(error.localizedDescription)"
            }
        }
    }

    /// Export `body` to `metricsURL`, optionally performing the App Attest handshake and
    /// attaching `X-Apple-App-Attest-*` assertion headers for the `mcu-lab-backend` Cloud Run backend.
    func postMetrics(
        body: Data,
        metricsURL: URL,
        baseURL: URL,
        authorizeWithAppAttest: Bool
    ) async throws -> Int {
        let result = try await postOTLP(
            body: body,
            url: metricsURL,
            baseURL: baseURL,
            action: "metrics",
            authorizeWithAppAttest: authorizeWithAppAttest,
            traceparent: nil
        )
        return result.status
    }

    /// Export an OTLP/HTTP v1 JSON trace payload to `tracesURL` with App Attest authorization.
    func postTraces(
        body: Data,
        tracesURL: URL,
        baseURL: URL,
        authorizeWithAppAttest: Bool
    ) async throws -> Int {
        let result = try await postOTLP(
            body: body,
            url: tracesURL,
            baseURL: baseURL,
            action: "traces",
            authorizeWithAppAttest: authorizeWithAppAttest,
            traceparent: nil
        )
        return result.status
    }

    private struct TraceIngestResponse: Decodable {
        var resolvedHotspots: [String: MCULabResolvedSymbol]?
    }

    private struct OTLPPostResult {
        let status: Int
        let errorMessage: String?
        let responseBody: Data?
    }

    private func postOTLP(
        body: Data,
        url: URL,
        baseURL: URL,
        action: String,
        authorizeWithAppAttest: Bool,
        traceparent: String?
    ) async throws -> OTLPPostResult {
        try await postOTLPAttempt(
            body: body,
            url: url,
            baseURL: baseURL,
            action: action,
            authorizeWithAppAttest: authorizeWithAppAttest,
            traceparent: traceparent,
            allowReattestRetry: true
        )
    }

    private func postOTLPAttempt(
        body: Data,
        url: URL,
        baseURL: URL,
        action: String,
        authorizeWithAppAttest: Bool,
        traceparent: String?,
        allowReattestRetry: Bool
    ) async throws -> OTLPPostResult {
        var request = URLRequest(url: url)
        request.httpMethod = "POST"
        request.timeoutInterval = 6
        request.setValue("application/json", forHTTPHeaderField: "Content-Type")
        if let traceparent {
            request.setValue(traceparent, forHTTPHeaderField: "traceparent")
        }
        request.httpBody = body

        if authorizeWithAppAttest {
            let api = AppAttestAPI(baseURL: baseURL, http: http)
            let keyId = try await ensureBackendAttested(api: api, baseURL: baseURL)
            let challenge = try await api.fetchChallenge()
            let clientData = AppAttestAssertionClientData(
                action: action,
                challenge: challenge.challenge,
                payload: MCULabProtocol.sha256Hex(body)
            )
            let clientJSON = try clientData.jsonBytes()
            request.setValue(keyId, forHTTPHeaderField: "X-Apple-App-Attest-Key-Id")
            request.setValue(
                clientJSON.base64EncodedString(),
                forHTTPHeaderField: "X-Apple-App-Attest-Client-Data"
            )
            if attestKeys.isSupported {
                do {
                    let assertion = try await attestKeys.generateAssertion(
                        keyId,
                        clientDataHash: AppAttestHashing.sha256(clientJSON)
                    )
                    request.setValue(
                        assertion.base64EncodedString(),
                        forHTTPHeaderField: "X-Apple-App-Attest-Assertion"
                    )
                } catch {
                    if Self.shouldRotateAttestKey(error) {
                        clearAttestationState()
                        if allowReattestRetry {
                            return try await postOTLPAttempt(
                                body: body,
                                url: url,
                                baseURL: baseURL,
                                action: action,
                                authorizeWithAppAttest: authorizeWithAppAttest,
                                traceparent: traceparent,
                                allowReattestRetry: false
                            )
                        }
                    }
                    throw error
                }
            }
        }

        let (respData, response) = try await http.data(for: request)
        let code = (response as? HTTPURLResponse)?.statusCode ?? 0
        if code == 401, authorizeWithAppAttest {
            clearAttestationState()
            if allowReattestRetry {
                return try await postOTLPAttempt(
                    body: body,
                    url: url,
                    baseURL: baseURL,
                    action: action,
                    authorizeWithAppAttest: authorizeWithAppAttest,
                    traceparent: traceparent,
                    allowReattestRetry: false
                )
            }
        }
        var errMsg: String?
        if !(200..<300).contains(code),
           let obj = try? JSONSerialization.jsonObject(with: respData) as? [String: Any],
           let msg = obj["error"] as? String
        {
            errMsg = msg
        }
        return OTLPPostResult(status: code, errorMessage: errMsg, responseBody: respData)
    }

    private func clearAttestationState() {
        attestStore.keyId = nil
        attestStore.isRegistered = false
        defaults.removeObject(forKey: Self.registeredHostDefaultsKey)
    }

    private func ensureBackendAttested(api: AppAttestAPI, baseURL: URL) async throws -> String {
        let hostKey = baseURL.absoluteString
        if defaults.string(forKey: Self.registeredHostDefaultsKey) == hostKey,
           let existingKey = attestStore.keyId,
           !existingKey.isEmpty
        {
            return existingKey
        }

        let challenge = try await api.fetchChallenge()
        let userId = attestStore.userId.isEmpty ? "xiao-ios-\(attestStore.deviceId)" : attestStore.userId
        let clientData = AppAttestClientData(
            challenge: challenge.challenge,
            userId: userId,
            deviceId: attestStore.deviceId
        )
        let clientJSON = try clientData.jsonBytes()
        let registered: AppAttestRegisterResponse
        if attestKeys.isSupported {
            let hash = AppAttestHashing.sha256(clientJSON)
            // DCAppAttestService.attestKey is a one-time operation per keyId: calling it on a
            // key that has already been attested throws DCError.invalidInput (error 2). Always
            // generate a fresh Secure Enclave key whenever registering with the backend.
            let keyId = try await attestKeys.generateKey()
            do {
                let attestation = try await attestKeys.attestKey(keyId, clientDataHash: hash)
                registered = try await api.register(
                    keyId: keyId,
                    attestationObject: attestation,
                    clientDataJSON: clientJSON
                )
            } catch {
                if Self.shouldRotateAttestKey(error) {
                    let fresh = try await attestKeys.generateKey()
                    let attestation = try await attestKeys.attestKey(fresh, clientDataHash: hash)
                    registered = try await api.register(
                        keyId: fresh,
                        attestationObject: attestation,
                        clientDataJSON: clientJSON
                    )
                } else {
                    throw error
                }
            }
        } else {
            registered = try await api.registerUnattested(clientDataJSON: clientJSON)
        }
        attestStore.keyId = registered.keyId
        attestStore.isRegistered = true
        defaults.set(hostKey, forKey: Self.registeredHostDefaultsKey)
        return registered.keyId
    }

    private static func shouldRotateAttestKey(_ error: Error) -> Bool {
        let ns = error as NSError
        guard ns.domain == DCError.errorDomain else {
            return false
        }
        return ns.code == DCError.invalidKey.rawValue || ns.code == DCError.invalidInput.rawValue
    }

    static func resolveMetricsURL(from raw: String) -> URL? {
        guard let url = URL(string: raw),
              let scheme = url.scheme,
              scheme == "http" || scheme == "https"
        else {
            return nil
        }
        if url.path.isEmpty || url.path == "/" {
            return url.appending(path: "v1/metrics")
        }
        return url
    }

    static func resolveBaseURL(from metricsURL: URL) -> URL? {
        guard var components = URLComponents(url: metricsURL, resolvingAgainstBaseURL: false) else {
            return nil
        }
        if components.path.hasSuffix("/v1/metrics") {
            let prefix = components.path.dropLast("/v1/metrics".count)
            components.path = prefix.isEmpty ? "/" : String(prefix)
        }
        return components.url
    }

    static func resolveTracesURL(from baseURL: URL) -> URL {
        baseURL.appending(path: "v1/traces")
    }

    static func resolveCoredumpsURL(from baseURL: URL) -> URL {
        baseURL.appending(path: "v1/coredumps")
    }

    private func uploadCoredump(_ elfData: Data, for peripheral: CBPeripheral, characteristic: CBCharacteristic) {
        let trimmed = otelEndpoint.trimmingCharacters(in: .whitespacesAndNewlines)
        guard let metricsURL = Self.resolveMetricsURL(from: trimmed),
              let baseURL = Self.resolveBaseURL(from: metricsURL)
        else {
            return
        }
        let coredumpsURL = Self.resolveCoredumpsURL(from: baseURL)
        let device = devices[peripheral.identifier]
        let profile = device?.latestProfile ?? latestSample?.profile
        let board = device?.board ?? selectedBoard
        let payload: [String: Any] = [
            "app": profile?.app ?? "\(board.rawValue)-\(selectedApp.rawValue)",
            "board": profile?.board ?? board.rawValue,
            "deviceId": peripheral.identifier.uuidString,
            "gitSha": profile?.gitSha ?? "",
            "buildId": profile?.buildId ?? "",
            "elfBase64": elfData.base64EncodedString(),
        ]
        guard let body = try? JSONSerialization.data(withJSONObject: payload) else {
            return
        }
        let shouldAttest = useAppAttest
        Task { @MainActor in
            do {
                let res = try await self.postOTLP(
                    body: body,
                    url: coredumpsURL,
                    baseURL: baseURL,
                    action: "coredump",
                    authorizeWithAppAttest: shouldAttest,
                    traceparent: nil
                )
                if (200..<300).contains(res.status), let clear = "CLEAR".data(using: .utf8) {
                    peripheral.writeValue(clear, for: characteristic, type: .withResponse)
                    self.lastForwardStatus = "Uploaded \(elfData.count) B flash coredump and cleared MCU partition."
                }
            } catch {
                self.lastForwardStatus = "Coredump upload failed: \(error.localizedDescription)"
            }
        }
    }

    private func applyBluetoothState(_ state: CBManagerState) {
        bluetoothState = state
        if state != .poweredOn {
            central?.stopScan()
            isScanning = false
            statusMessage = availabilitySummary
            return
        }
        if !isScanning {
            startScan()
        }
    }
}

extension MCULabController: CBCentralManagerDelegate {
    nonisolated func centralManagerDidUpdateState(_ central: CBCentralManager) {
        let state = central.state
        Task { @MainActor in
            self.applyBluetoothState(state)
        }
    }

    nonisolated func centralManager(
        _ central: CBCentralManager,
        didDiscover peripheral: CBPeripheral,
        advertisementData: [String: Any],
        rssi RSSI: NSNumber
    ) {
        guard let mfg = advertisementData[CBAdvertisementDataManufacturerDataKey] as? Data else {
            return
        }
        let id = peripheral.identifier
        let advertisedName = advertisementData[CBAdvertisementDataLocalNameKey] as? String
        let name = advertisedName ?? peripheral.name ?? MCULabProtocol.deviceName
        let rssi = RSSI.intValue
        Task { @MainActor in
            self.peripherals[id] = peripheral
            self.ingestManufacturerData(mfg, deviceId: id, deviceName: name, rssi: rssi)
        }
    }

    nonisolated func centralManager(_ central: CBCentralManager, didConnect peripheral: CBPeripheral) {
        let service = CBUUID(string: MCULabProtocol.otaServiceUUIDString)
        Task { @MainActor in
            if self.otaPeripheral?.identifier == peripheral.identifier {
                self.otaStatusText = "Connected to \(self.selectedFirmwareTarget.displayName). Discovering OTA service…"
            }
        }
        peripheral.discoverServices([service])
    }

    nonisolated func centralManager(
        _ central: CBCentralManager,
        didFailToConnect peripheral: CBPeripheral,
        error: Error?
    ) {
        let detail = error?.localizedDescription ?? "connection failed"
        Task { @MainActor in
            self.finishProfileOnlyConnectionIfNeeded(for: peripheral, fallbackForward: true)
            if self.otaPeripheral?.identifier == peripheral.identifier, self.otaPhase == .connecting {
                // Re-arm for the next wake burst if the wake window closed before connection completed.
                self.restorePhoneBatteryMonitoringIfNeeded()
                self.otaSession = nil
                self.otaPeripheral = nil
                self.otaPhase = .armed
                self.otaStatusText = "Missed wake window (\(detail)); still armed for next wake…"
            }
        }
    }

    nonisolated func centralManager(
        _ central: CBCentralManager,
        didDisconnectPeripheral peripheral: CBPeripheral,
        error: Error?
    ) {
        Task { @MainActor in
            self.finishProfileOnlyConnectionIfNeeded(for: peripheral, fallbackForward: true)
            if self.otaPeripheral?.identifier != peripheral.identifier {
                return
            }
            self.otaStreamTask?.cancel()
            self.otaStreamTask = nil
            self.otaPhaseTimeoutTask?.cancel()
            self.otaPhaseTimeoutTask = nil
            self.resumePendingOTAContinuations()
            self.otaStatusSubscribed = false
            self.otaPeripheral = nil
            self.otaControlChar = nil
            self.otaDataChar = nil
            self.otaStatusChar = nil
            if case .completed = self.otaPhase {
                return
            }
            if case .failed = self.otaPhase {
                return
            }
            if case .streaming(let written, _) = self.otaPhase,
               written > 0,
               self.otaAutoResumeCount < Self.maxOTAAutoResumes
            {
                self.otaAutoResumeCount += 1
                self.restorePhoneBatteryMonitoringIfNeeded()
                self.otaSession = nil
                self.otaPhase = .armed
                self.otaStatusText = "BLE link dropped at \(written) B; auto-resuming on next wake (\(self.otaAutoResumeCount)/\(Self.maxOTAAutoResumes))…"
                return
            }
            if self.otaPhase != .idle && self.otaPhase != .armed {
                self.finalizeOTASession(outcome: "error: BLE link dropped")
                self.otaPhase = .failed("BLE link dropped during OTA transfer.")
                self.otaStatusText = "Disconnected before OTA commit completed."
            }
        }
    }
}

extension MCULabController: CBPeripheralDelegate {
    nonisolated func peripheral(_ peripheral: CBPeripheral, didDiscoverServices error: Error?) {
        if let error {
            Task { @MainActor in
                self.finishProfileOnlyConnectionIfNeeded(for: peripheral, fallbackForward: true)
                if self.otaPeripheral?.identifier == peripheral.identifier {
                    self.otaPhase = .failed(error.localizedDescription)
                    self.otaStatusText = "OTA service discovery failed: \(error.localizedDescription)"
                }
            }
            return
        }
        let serviceUUID = CBUUID(string: MCULabProtocol.otaServiceUUIDString)
        let ctrlUUID = CBUUID(string: MCULabProtocol.otaControlUUIDString)
        let dataUUID = CBUUID(string: MCULabProtocol.otaDataUUIDString)
        let statusUUID = CBUUID(string: MCULabProtocol.otaStatusUUIDString)
        let profileUUID = CBUUID(string: MCULabProtocol.profileCharUUIDString)
        let coredumpUUID = CBUUID(string: MCULabProtocol.coredumpCharUUIDString)
        let appCommandUUID = CBUUID(string: MCULabProtocol.appCommandCharUUIDString)
        guard let services = peripheral.services else {
            Task { @MainActor in
                self.finishProfileOnlyConnectionIfNeeded(for: peripheral, fallbackForward: true)
            }
            return
        }
        var foundService = false
        for service in services where service.uuid == serviceUUID {
            foundService = true
            peripheral.discoverCharacteristics(
                [ctrlUUID, dataUUID, statusUUID, profileUUID, coredumpUUID, appCommandUUID],
                for: service
            )
        }
        if !foundService {
            Task { @MainActor in
                self.finishProfileOnlyConnectionIfNeeded(for: peripheral, fallbackForward: true)
            }
        }
    }

    nonisolated func peripheral(
        _ peripheral: CBPeripheral,
        didDiscoverCharacteristicsFor service: CBService,
        error: Error?
    ) {
        if let error {
            Task { @MainActor in
                self.finishProfileOnlyConnectionIfNeeded(for: peripheral, fallbackForward: true)
                if self.otaPeripheral?.identifier == peripheral.identifier {
                    self.otaPhase = .failed(error.localizedDescription)
                    self.otaStatusText = "OTA characteristics failed: \(error.localizedDescription)"
                }
            }
            return
        }
        guard let chars = service.characteristics else {
            Task { @MainActor in
                self.finishProfileOnlyConnectionIfNeeded(for: peripheral, fallbackForward: true)
            }
            return
        }
        Task { @MainActor in
            let isProfileOnly = self.profilePeripheral?.identifier == peripheral.identifier
                && self.otaPeripheral?.identifier != peripheral.identifier
            var foundProfileChar = false
            var wroteAppCommand = false
            self.profileReassembler.reset()
            self.coredumpReassembler.reset()
            if isProfileOnly {
                // When an app command is armed for this board, deliver ONLY the command
                // write and disconnect immediately on ack so the board begins BLE-quiet
                // execution right away without ATT contention from profile notifications.
                if let pending = self.pendingAppCommand,
                   pending.deviceId == peripheral.identifier,
                   let cmdChar = chars.first(where: { $0.uuid == self.appCommandCharUUID })
                {
                    let wire = MCULabProtocol.encodeAppCommand(id: pending.id, count: pending.count)
                    if let payload = wire.data(using: .utf8) {
                        self.inFlightAppCommand = pending
                        self.pendingAppCommand = nil
                        self.pendingCommandWritePeripheralId = peripheral.identifier
                        self.awaitingProfileRead = false
                        peripheral.writeValue(payload, for: cmdChar, type: .withResponse)
                        let suffix = pending.count > 1 ? " ×\(pending.count)" : ""
                        self.appCommandStatus = "Sending '\(pending.label)'\(suffix)…"
                        wroteAppCommand = true
                    }
                }
                if !wroteAppCommand {
                    for ch in chars {
                        if ch.uuid == self.profileCharUUID, self.collectDetailedProfile {
                            foundProfileChar = true
                            self.awaitingProfileRead = true
                            if ch.properties.contains(.notify) {
                                peripheral.setNotifyValue(true, for: ch)
                            } else {
                                peripheral.readValue(for: ch)
                            }
                        } else if ch.uuid == self.coredumpCharUUID {
                            self.coredumpChar = ch
                            peripheral.readValue(for: ch)
                        }
                    }
                }
                if !foundProfileChar, !wroteAppCommand {
                    // Production firmware without profiling enabled does not expose PROFILE_CHAR_UUID.
                    self.finishProfileOnlyConnectionIfNeeded(for: peripheral, fallbackForward: true)
                }
            } else {
                // During OTA, only touch OTA characteristics so profile/coredump notifications
                // cannot contend with NimBLE's ATT queue or stall the OTA stream.
                for ch in chars {
                    if ch.uuid == self.otaControlUUID {
                        self.otaControlChar = ch
                    } else if ch.uuid == self.otaDataUUID {
                        self.otaDataChar = ch
                    } else if ch.uuid == self.otaStatusUUID {
                        self.otaStatusChar = ch
                        if ch.isNotifying {
                            self.otaStatusSubscribed = true
                        } else {
                            peripheral.setNotifyValue(true, for: ch)
                        }
                    }
                }
                self.sendOTABeginIfReady()
            }
        }
    }

    nonisolated func peripheral(
        _ peripheral: CBPeripheral,
        didUpdateNotificationStateFor characteristic: CBCharacteristic,
        error: Error?
    ) {
        let statusUUID = CBUUID(string: MCULabProtocol.otaStatusUUIDString)
        guard characteristic.uuid == statusUUID else {
            return
        }
        Task { @MainActor in
            guard self.otaPeripheral?.identifier == peripheral.identifier else {
                return
            }
            if let error {
                self.finalizeOTASession(outcome: "error: \(error.localizedDescription)")
                self.otaPhase = .failed("Failed to subscribe to OTA status: \(error.localizedDescription)")
                self.otaStatusText = "OTA status subscribe failed: \(error.localizedDescription)"
                self.central?.cancelPeripheralConnection(peripheral)
                return
            }
            if characteristic.isNotifying {
                self.otaStatusSubscribed = true
                self.sendOTABeginIfReady()
            }
        }
    }

    nonisolated func peripheral(
        _ peripheral: CBPeripheral,
        didUpdateValueFor characteristic: CBCharacteristic,
        error: Error?
    ) {
        let statusUUID = CBUUID(string: MCULabProtocol.otaStatusUUIDString)
        let profileUUID = CBUUID(string: MCULabProtocol.profileCharUUIDString)
        let coredumpUUID = CBUUID(string: MCULabProtocol.coredumpCharUUIDString)
        if characteristic.uuid == profileUUID {
            let rawValue = (error == nil) ? characteristic.value : nil
            let deviceId = peripheral.identifier
            Task { @MainActor in
                guard let raw = rawValue else {
                    self.awaitingProfileRead = false
                    if self.pendingCommandWritePeripheralId != peripheral.identifier {
                        self.finishProfileOnlyConnectionIfNeeded(for: peripheral, fallbackForward: true)
                    }
                    return
                }
                let payload: Data
                if raw.count >= 2 && raw[raw.startIndex] == 0x4D && raw[raw.startIndex + 1] == 0x43 {
                    guard let assembled = self.profileReassembler.push(raw) else {
                        return // Waiting for remaining chunks
                    }
                    payload = assembled
                } else {
                    payload = raw
                }
                self.awaitingProfileRead = false
                if let decoded = MCULabProtocol.decodeWakeProfile(payload) {
                    self.attachWakeProfile(decoded, deviceId: deviceId)
                    if self.pendingCommandWritePeripheralId != peripheral.identifier {
                        self.finishProfileOnlyConnectionIfNeeded(for: peripheral, fallbackForward: false)
                    }
                } else if self.pendingCommandWritePeripheralId != peripheral.identifier {
                    self.finishProfileOnlyConnectionIfNeeded(for: peripheral, fallbackForward: true)
                }
            }
            return
        }
        if characteristic.uuid == coredumpUUID {
            let rawValue = (error == nil) ? characteristic.value : nil
            Task { @MainActor in
                guard let raw = rawValue else { return }
                if let text = String(data: raw, encoding: .utf8), text.trimmingCharacters(in: .whitespacesAndNewlines) == "AVAILABLE" {
                    peripheral.setNotifyValue(true, for: characteristic)
                    return
                }
                if let assembled = self.coredumpReassembler.push(raw) {
                    self.uploadCoredump(assembled, for: peripheral, characteristic: characteristic)
                }
            }
            return
        }
        guard error == nil,
              characteristic.uuid == statusUUID,
              let data = characteristic.value,
              let line = String(data: data, encoding: .utf8)
        else {
            return
        }
        Task { @MainActor in
            self.handleOTAStatusNotification(line)
        }
    }

    nonisolated func peripheral(
        _ peripheral: CBPeripheral,
        didWriteValueFor characteristic: CBCharacteristic,
        error: Error?
    ) {
        let appCommandUUID = CBUUID(string: MCULabProtocol.appCommandCharUUIDString)
        if characteristic.uuid == appCommandUUID {
            let errDesc = error?.localizedDescription
            Task { @MainActor in
                if self.pendingCommandWritePeripheralId == peripheral.identifier {
                    self.pendingCommandWritePeripheralId = nil
                }
                let inFlight = (self.inFlightAppCommand?.deviceId == peripheral.identifier)
                    ? self.inFlightAppCommand
                    : nil
                if inFlight != nil {
                    self.inFlightAppCommand = nil
                }
                if let errDesc {
                    if let inFlight, self.pendingAppCommand == nil {
                        self.pendingAppCommand = inFlight
                        self.appCommandStatus = "Command write failed (\(errDesc)) — retrying on next wake…"
                    } else {
                        self.appCommandStatus = "Command write failed: \(errDesc)"
                    }
                } else if let inFlight {
                    let suffix = inFlight.count > 1 ? " ×\(inFlight.count)" : ""
                    self.appCommandStatus = "Queued '\(inFlight.label)'\(suffix) — board running BLE-quiet…"
                }
                if !self.awaitingProfileRead {
                    self.finishProfileOnlyConnectionIfNeeded(for: peripheral, fallbackForward: true)
                }
            }
            return
        }
        let dataUUID = CBUUID(string: MCULabProtocol.otaDataUUIDString)
        guard characteristic.uuid == dataUUID else {
            return
        }
        Task { @MainActor in
            guard self.otaPeripheral?.identifier == peripheral.identifier,
                  let pending = self.otaWriteAckContinuation
            else {
                return
            }
            self.otaWriteAckTimeoutTask?.cancel()
            self.otaWriteAckTimeoutTask = nil
            self.otaWriteAckToken &+= 1
            self.otaWriteAckContinuation = nil
            pending.resume(returning: error)
        }
    }
}
