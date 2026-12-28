import Foundation

/// Exports quota samples and reset events to Google Cloud Monitoring v3 (`projects/{id}/timeSeries`).
/// Authenticates exclusively with short-lived ADC tokens cached from `gcloud auth application-default print-access-token`.
actor GCPMetricsExporter {
    static let maxBatchSize = 200
    static let maxAgeSeconds: TimeInterval = 24 * 60 * 60
    private static let tokenCacheTTL: TimeInterval = 45 * 60

    private let session: URLSession
    private let nodeID: String
    private let processStartTime: Date
    private var cachedToken: (value: String, expiresAt: Date)?
    private var cumulativeResetCounts: [String: Int64] = [:]

    init(
        session: URLSession = .shared,
        nodeID: String? = nil,
        processStartTime: Date = Date()
    ) {
        self.session = session
        let rawHost = nodeID ?? Host.current().localizedName ?? ProcessInfo.processInfo.hostName
        self.nodeID = rawHost.isEmpty ? "unknown-mac" : rawHost
        self.processStartTime = processStartTime
    }

    /// Flushes a batch of buffered `UsageSample`s (max 200 per HTTP request).
    /// Returns the IDs of samples that were accepted or dropped as older than 24h.
    func exportSamples(
        _ samples: [UsageSample],
        projectID: String,
        location: String,
        gcloudPath: String,
        now: Date = Date()
    ) async throws -> [Int64] {
        let trimmedProject = projectID.trimmingCharacters(in: .whitespacesAndNewlines)
        guard !trimmedProject.isEmpty else {
            throw GCPExporterError.missingProjectID
        }

        let cutoff = now.addingTimeInterval(-Self.maxAgeSeconds)
        var droppedIDs: [Int64] = []
        var freshSamples: [UsageSample] = []

        for sample in samples {
            if sample.ts < cutoff {
                if let id = sample.id { droppedIDs.append(id) }
            } else {
                freshSamples.append(sample)
            }
        }

        guard !freshSamples.isEmpty else {
            return droppedIDs
        }

        // Cloud Monitoring rejects a createTimeSeries request containing duplicate
        // metric+resource series. Group fresh samples into waves with at most one
        // sample per (model_group, window) per request.
        var waves: [[UsageSample]] = []
        var waveIndexBySeries: [String: Int] = [:]
        for sample in freshSamples {
            let key = "\(sample.modelGroup)|\(sample.window)"
            let waveIndex = waveIndexBySeries[key, default: 0]
            waveIndexBySeries[key] = waveIndex + 1
            if waveIndex == waves.count {
                waves.append([])
            }
            waves[waveIndex].append(sample)
        }

        var syncedIDs = droppedIDs
        for wave in waves {
            for chunkStart in stride(from: 0, to: wave.count, by: Self.maxBatchSize) {
                let chunkEnd = min(chunkStart + Self.maxBatchSize, wave.count)
                let chunk = Array(wave[chunkStart..<chunkEnd])
                let timeSeries = chunk.map { sample in
                    makeGaugeSeries(
                        sample: sample,
                        projectID: trimmedProject,
                        location: location
                    )
                }

                try await postTimeSeries(
                    timeSeries,
                    projectID: trimmedProject,
                    gcloudPath: gcloudPath
                )

                syncedIDs.append(contentsOf: chunk.compactMap(\.id))
            }
        }

        return syncedIDs
    }

    /// Records and exports edge-triggered reset events as `CUMULATIVE` `INT64` counters.
    func exportResetEvents(
        _ events: [ResetEvent],
        projectID: String,
        location: String,
        gcloudPath: String
    ) async throws {
        let trimmedProject = projectID.trimmingCharacters(in: .whitespacesAndNewlines)
        guard !trimmedProject.isEmpty, !events.isEmpty else { return }

        var pendingCounts = cumulativeResetCounts
        var allSeries: [[String: Any]] = []
        var pendingKeys: [(key: String, count: Int64)] = []
        for event in events {
            let key = "\(event.modelGroup)|\(event.window)|\(event.kind.rawValue)"
            let nextCount = (pendingCounts[key] ?? 0) + 1
            pendingCounts[key] = nextCount
            pendingKeys.append((key, nextCount))

            // Cloud Monitoring requires CUMULATIVE interval.endTime > interval.startTime.
            let endTime = max(event.detectedAt, processStartTime.addingTimeInterval(1))
            let series: [String: Any] = [
                "metric": [
                    "type": "custom.googleapis.com/antigravity/reset_events",
                    "labels": [
                        "model_group": event.modelGroup,
                        "window": event.window,
                        "kind": event.kind.rawValue
                    ]
                ],
                "resource": [
                    "type": "generic_node",
                    "labels": [
                        "project_id": trimmedProject,
                        "location": location.isEmpty ? "global" : location,
                        "namespace": "antigravity",
                        "node_id": nodeID
                    ]
                ],
                "metricKind": "CUMULATIVE",
                "valueType": "INT64",
                "points": [
                    [
                        "interval": [
                            "startTime": Self.iso8601(processStartTime),
                            "endTime": Self.iso8601(endTime)
                        ],
                        "value": [
                            "int64Value": String(nextCount)
                        ]
                    ]
                ]
            ]
            allSeries.append(series)
        }

        for chunkStart in stride(from: 0, to: allSeries.count, by: Self.maxBatchSize) {
            let chunkEnd = min(chunkStart + Self.maxBatchSize, allSeries.count)
            let chunk = Array(allSeries[chunkStart..<chunkEnd])
            try await postTimeSeries(
                chunk,
                projectID: trimmedProject,
                gcloudPath: gcloudPath
            )
            for item in pendingKeys[chunkStart..<chunkEnd] {
                cumulativeResetCounts[item.key] = item.count
            }
        }
    }

    private func makeGaugeSeries(
        sample: UsageSample,
        projectID: String,
        location: String
    ) -> [String: Any] {
        [
            "metric": [
                "type": "custom.googleapis.com/antigravity/remaining_ratio",
                "labels": [
                    "model_group": sample.modelGroup,
                    "window": sample.window
                ]
            ],
            "resource": [
                "type": "generic_node",
                "labels": [
                    "project_id": projectID,
                    "location": location.isEmpty ? "global" : location,
                    "namespace": "antigravity",
                    "node_id": nodeID
                ]
            ],
            "metricKind": "GAUGE",
            "valueType": "DOUBLE",
            "points": [
                [
                    "interval": [
                        "endTime": Self.iso8601(sample.ts)
                    ],
                    "value": [
                        "doubleValue": sample.remainingRatio
                    ]
                ]
            ]
        ]
    }

    private func postTimeSeries(
        _ timeSeries: [[String: Any]],
        projectID: String,
        gcloudPath: String,
        didRetryAfter401: Bool = false
    ) async throws {
        guard let url = URL(string: "https://monitoring.googleapis.com/v3/projects/\(projectID)/timeSeries") else {
            throw GCPExporterError.invalidURL
        }

        let token = try await accessToken(gcloudPath: gcloudPath, forceRefresh: didRetryAfter401)
        var request = URLRequest(url: url)
        request.httpMethod = "POST"
        request.timeoutInterval = 20
        request.setValue("Bearer \(token)", forHTTPHeaderField: "Authorization")
        request.setValue("application/json", forHTTPHeaderField: "Content-Type")
        request.setValue(projectID, forHTTPHeaderField: "x-goog-user-project")
        request.httpBody = try JSONSerialization.data(withJSONObject: ["timeSeries": timeSeries])

        let (data, response) = try await session.data(for: request)
        guard let http = response as? HTTPURLResponse else {
            throw GCPExporterError.invalidResponse
        }

        if http.statusCode == 401 && !didRetryAfter401 {
            cachedToken = nil
            try await postTimeSeries(
                timeSeries,
                projectID: projectID,
                gcloudPath: gcloudPath,
                didRetryAfter401: true
            )
            return
        }

        guard (200...299).contains(http.statusCode) else {
            let body = String(data: data.prefix(512), encoding: .utf8) ?? ""
            throw GCPExporterError.httpError(code: http.statusCode, body: body)
        }
    }

    private func accessToken(gcloudPath: String, forceRefresh: Bool) async throws -> String {
        if !forceRefresh, let cached = cachedToken, Date() < cached.expiresAt {
            return cached.value
        }

        guard let executableURL = UsageCollector.resolveExecutable(namedOrPath: gcloudPath) else {
            throw GCPExporterError.gcloudNotFound(path: gcloudPath)
        }

        let token = try await Task.detached(priority: .utility) {
            let process = Process()
            process.executableURL = executableURL
            process.arguments = ["auth", "application-default", "print-access-token"]

            let stdoutPipe = Pipe()
            let stderrPipe = Pipe()
            process.standardOutput = stdoutPipe
            process.standardError = stderrPipe

            var env = ProcessInfo.processInfo.environment
            let existingPath = env["PATH"] ?? "/usr/bin:/bin"
            env["PATH"] = "/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin:\(existingPath)"
            process.environment = env

            try process.run()
            let stdoutData = stdoutPipe.fileHandleForReading.readDataToEndOfFile()
            let stderrData = stderrPipe.fileHandleForReading.readDataToEndOfFile()
            process.waitUntilExit()

            let out = String(data: stdoutData, encoding: .utf8)?
                .trimmingCharacters(in: .whitespacesAndNewlines) ?? ""
            let err = String(data: stderrData, encoding: .utf8)?
                .trimmingCharacters(in: .whitespacesAndNewlines) ?? ""

            guard process.terminationStatus == 0, !out.isEmpty else {
                throw GCPExporterError.authFailed(
                    err.isEmpty ? "Run `gcloud auth application-default login`." : err
                )
            }
            return out
        }.value

        cachedToken = (value: token, expiresAt: Date().addingTimeInterval(Self.tokenCacheTTL))
        return token
    }

    private static func iso8601(_ date: Date) -> String {
        let formatter = ISO8601DateFormatter()
        formatter.formatOptions = [.withInternetDateTime, .withFractionalSeconds]
        return formatter.string(from: date)
    }
}

enum GCPExporterError: LocalizedError {
    case missingProjectID
    case invalidURL
    case invalidResponse
    case gcloudNotFound(path: String)
    case authFailed(String)
    case httpError(code: Int, body: String)

    var errorDescription: String? {
        switch self {
        case .missingProjectID:
            return "GCP Project ID is not configured."
        case .invalidURL:
            return "Invalid Cloud Monitoring API URL."
        case .invalidResponse:
            return "Invalid HTTP response from Cloud Monitoring."
        case .gcloudNotFound(let path):
            return "gcloud CLI not found at '\(path)'."
        case .authFailed(let msg):
            return "ADC authentication failed: \(msg)"
        case .httpError(let code, let body):
            return "Cloud Monitoring HTTP \(code): \(body)"
        }
    }
}
