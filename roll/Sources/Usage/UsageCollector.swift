import Foundation

/// Collects quota snapshots by shelling out to `agy usage --json` (or reading a mock fixture).
/// Never fabricates 0% or 100% on failure—always surfaces typed `CollectorError`s.
struct UsageCollector: Sendable {
    private static let defaultSearchPaths: [String] = {
        let home = FileManager.default.homeDirectoryForCurrentUser.path
        return [
            "/opt/homebrew/bin",
            "/usr/local/bin",
            "\(home)/.local/bin",
            "\(home)/.antigravity/bin",
            "/usr/bin",
            "/bin"
        ]
    }()

    let commandTimeout: TimeInterval

    init(commandTimeout: TimeInterval = 15) {
        self.commandTimeout = commandTimeout
    }

    func collect(
        agyPath: String,
        useMockFixture: Bool,
        mockFixturePath: String
    ) async throws -> UsagePayload {
        if useMockFixture {
            return try loadFixture(at: mockFixturePath)
        }
        return try await runCLI(agyPath: agyPath)
    }

    func loadFixture(at path: String) throws -> UsagePayload {
        let expanded = (path as NSString).expandingTildeInPath
        let url = URL(fileURLWithPath: expanded)
        guard FileManager.default.fileExists(atPath: url.path) else {
            throw CollectorError.fixtureNotFound(path: expanded)
        }
        let data = try Data(contentsOf: url)
        return try Self.decodePayload(from: data)
    }

    private func runCLI(agyPath: String) async throws -> UsagePayload {
        guard let executableURL = Self.resolveExecutable(namedOrPath: agyPath) else {
            throw CollectorError.cliNotFound(path: agyPath)
        }

        let timeout = commandTimeout
        return try await Task.detached(priority: .utility) {
            let process = Process()
            process.executableURL = executableURL
            // TODO(verify-schema): Confirm exact CLI subcommand and flags on the user's machine.
            process.arguments = ["usage", "--json"]

            let stdoutPipe = Pipe()
            let stderrPipe = Pipe()
            process.standardOutput = stdoutPipe
            process.standardError = stderrPipe

            // Ensure GUI apps still inherit common tool directories.
            var env = ProcessInfo.processInfo.environment
            let existingPath = env["PATH"] ?? "/usr/bin:/bin"
            env["PATH"] = (Self.defaultSearchPaths + [existingPath]).joined(separator: ":")
            process.environment = env

            let exitSemaphore = DispatchSemaphore(value: 0)
            process.terminationHandler = { _ in
                exitSemaphore.signal()
            }

            do {
                try process.run()
            } catch {
                throw CollectorError.cliNotFound(path: executableURL.path)
            }

            let stdoutBox = DataBox()
            let stderrBox = DataBox()
            let readGroup = DispatchGroup()
            readGroup.enter()
            DispatchQueue.global(qos: .utility).async {
                stdoutBox.data = stdoutPipe.fileHandleForReading.readDataToEndOfFile()
                readGroup.leave()
            }
            readGroup.enter()
            DispatchQueue.global(qos: .utility).async {
                stderrBox.data = stderrPipe.fileHandleForReading.readDataToEndOfFile()
                readGroup.leave()
            }

            let waitResult = exitSemaphore.wait(timeout: .now() + timeout)
            if waitResult == .timedOut {
                if process.isRunning {
                    process.terminate()
                }
                throw CollectorError.timeout(seconds: timeout)
            }

            readGroup.wait()
            let stdoutData = stdoutBox.data
            let stderrData = stderrBox.data
            let stderrText = String(data: stderrData, encoding: .utf8) ?? ""
            let stdoutText = String(data: stdoutData, encoding: .utf8) ?? ""

            if process.terminationStatus != 0 {
                if Self.looksSignedOut(stderr: stderrText, stdout: stdoutText) {
                    let message = stderrText.trimmingCharacters(in: .whitespacesAndNewlines)
                    throw CollectorError.notAuthenticated(
                        details: message.isEmpty ? "Run `agy login` in Terminal." : message
                    )
                }
                throw CollectorError.nonZeroExit(code: process.terminationStatus, stderr: stderrText)
            }

            if Self.looksSignedOut(stderr: stderrText, stdout: stdoutText) && stdoutData.isEmpty {
                throw CollectorError.notAuthenticated(details: "No JSON output; run `agy login` in Terminal.")
            }

            return try Self.decodePayload(from: stdoutData)
        }.value
    }

    static func decodePayload(from data: Data) throws -> UsagePayload {
        guard !data.isEmpty else {
            throw CollectorError.invalidJSON(details: "Empty output.")
        }

        let decoder = JSONDecoder()
        decoder.dateDecodingStrategy = .custom { decoder in
            let container = try decoder.singleValueContainer()
            let string = try container.decode(String.self)
            let isoFractional = ISO8601DateFormatter()
            isoFractional.formatOptions = [.withInternetDateTime, .withFractionalSeconds]
            if let date = isoFractional.date(from: string) {
                return date
            }
            let isoBasic = ISO8601DateFormatter()
            isoBasic.formatOptions = [.withInternetDateTime]
            if let date = isoBasic.date(from: string) {
                return date
            }
            throw DecodingError.dataCorruptedError(
                in: container,
                debugDescription: "Invalid ISO-8601 date string: \(string)"
            )
        }

        // Real `agy usage --json` format:
        // { "status": "SUCCESS", "duration_seconds": 0, "command": { "name": "usage", "data": { "groups": [{ "name": "Gemini", "buckets": [{ "id": "wk", "remaining_fraction": 0.7 }] }] } } }
        if let env = try? decoder.decode(AgyUsageEnvelope.self, from: data) {
            let buckets = env.command.data.groups.flatMap { group in
                let modelGroup = Self.normalizeModelGroup(group.name)
                return group.buckets.map { b in
                    QuotaBucket(
                        modelGroup: modelGroup,
                        window: Self.normalizeWindow(b.id),
                        remainingRatio: b.remainingFraction,
                        resetAt: b.resetAt
                    )
                }
            }
            guard !buckets.isEmpty else {
                throw CollectorError.invalidJSON(details: "Decoded agy usage JSON contained zero quota buckets.")
            }
            return UsagePayload(collectedAt: Date(), source: "agy-cli", buckets: buckets)
        }

        // Fallback for legacy flat fixture format.
        do {
            let payload = try decoder.decode(UsagePayload.self, from: data)
            guard !payload.buckets.isEmpty else {
                throw CollectorError.invalidJSON(details: "Decoded JSON contained zero quota buckets.")
            }
            return payload
        } catch let error as CollectorError {
            throw error
        } catch {
            let snippet = String(data: data.prefix(240), encoding: .utf8) ?? "<binary>"
            throw CollectorError.invalidJSON(details: "\(error.localizedDescription) (preview: \(snippet))")
        }
    }

    private static func normalizeModelGroup(_ name: String) -> String {
        let lower = name.lowercased()
        if lower.contains("gemini") { return ModelGroup.gemini.rawValue }
        if lower.contains("claude") || lower.contains("gpt") { return ModelGroup.claudeGPT.rawValue }
        return lower
            .replacingOccurrences(of: "[^a-z0-9]+", with: "_", options: .regularExpression)
            .trimmingCharacters(in: CharacterSet(charactersIn: "_"))
    }

    private static func normalizeWindow(_ id: String) -> String {
        switch id.lowercased() {
        case "wk", "weekly", "week", "7d": return QuotaWindow.weekly.rawValue
        case "5h", "5_hour", "5hr": return QuotaWindow.fiveHour.rawValue
        default: return id.lowercased()
        }
    }

    static func resolveExecutable(namedOrPath input: String) -> URL? {
        let trimmed = input.trimmingCharacters(in: .whitespacesAndNewlines)
        guard !trimmed.isEmpty else { return nil }

        let expanded = (trimmed as NSString).expandingTildeInPath
        let fm = FileManager.default
        if expanded.contains("/") {
            return fm.isExecutableFile(atPath: expanded) ? URL(fileURLWithPath: expanded) : nil
        }

        let envPaths = (ProcessInfo.processInfo.environment["PATH"] ?? "")
            .split(separator: ":")
            .map(String.init)
        for dir in defaultSearchPaths + envPaths {
            let candidate = (dir as NSString).appendingPathComponent(trimmed)
            if fm.isExecutableFile(atPath: candidate) {
                return URL(fileURLWithPath: candidate)
            }
        }
        return nil
    }

    private static func looksSignedOut(stderr: String, stdout: String) -> Bool {
        let combined = (stderr + "\n" + stdout).lowercased()
        let markers = [
            "not logged in",
            "not signed in",
            "unauthenticated",
            "unauthorized",
            "login required",
            "please login",
            "sign in",
            "no credentials"
        ]
        return markers.contains { combined.contains($0) }
    }
}

private final class DataBox: @unchecked Sendable {
    var data = Data()
}

private struct AgyUsageEnvelope: Decodable {
    let status: String?
    let durationSeconds: Double?
    let command: AgyUsageCommand

    enum CodingKeys: String, CodingKey {
        case status
        case durationSeconds = "duration_seconds"
        case command
    }
}

private struct AgyUsageCommand: Decodable {
    let name: String?
    let data: AgyUsageData
}

private struct AgyUsageData: Decodable {
    let groups: [AgyUsageGroup]
}

private struct AgyUsageGroup: Decodable {
    let name: String
    let buckets: [AgyUsageBucket]
}

private struct AgyUsageBucket: Decodable {
    let id: String
    let remainingFraction: Double
    let resetAt: Date?

    enum CodingKeys: String, CodingKey {
        case id
        case remainingFraction = "remaining_fraction"
        case resetAt = "reset_at"
    }
}
