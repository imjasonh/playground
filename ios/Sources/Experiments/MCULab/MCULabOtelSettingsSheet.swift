import SwiftUI

/// Settings sheet for background OpenTelemetry OTLP/HTTP forwarding and BLE profiling
/// across all reachable MCU Lab boards.
struct MCULabOtelSettingsSheet: View {
    @ObservedObject var controller: MCULabController
    @Environment(\.dismiss) private var dismiss

    var body: some View {
        NavigationStack {
            Form {
                Section {
                    Toggle(
                        "Forward all boards to OTel",
                        isOn: Binding(
                            get: { controller.forwardingEnabled },
                            set: { controller.updateForwardingEnabled($0) }
                        )
                    )
                    .accessibilityIdentifier("mcuLabOtelAutoForwardToggle")

                    Toggle(
                        "Authorize with Apple App Attest",
                        isOn: Binding(
                            get: { controller.useAppAttest },
                            set: { controller.updateUseAppAttest($0) }
                        )
                    )
                    .accessibilityIdentifier("mcuLabOtelAppAttestToggle")

                    Toggle(
                        "Collect detailed wake profiles",
                        isOn: Binding(
                            get: { controller.collectDetailedProfile },
                            set: { controller.saveCollectDetailedProfile($0) }
                        )
                    )
                    .accessibilityIdentifier("mcuLabCollectProfileToggle")
                } header: {
                    Text("Background Telemetry")
                } footer: {
                    Text("While MCU Lab is open, wake metrics and traces from every reachable board are forwarded over OTLP/HTTP (throttled per board for Cloud Monitoring).")
                }

                Section("Collector Endpoint") {
                    TextField(
                        MCULabProtocol.defaultOtelEndpoint,
                        text: Binding(
                            get: { controller.otelEndpoint },
                            set: { controller.updateEndpoint($0) }
                        )
                    )
                    .textInputAutocapitalization(.never)
                    .autocorrectionDisabled()
                    .keyboardType(.URL)
                    .font(.footnote.monospaced())
                    .accessibilityLabel("OTLP metrics endpoint URL")
                    .accessibilityIdentifier("mcuLabOtelEndpointField")
                }

                Section("Export Status") {
                    LabeledContent("Exported", value: "\(controller.forwardedCount)")
                        .monospacedDigit()
                        .accessibilityIdentifier("mcuLabOtelExportedCount")

                    LabeledContent("Boards seen", value: "\(controller.devices.count)")
                        .monospacedDigit()

                    if let traceId = controller.latestTraceId {
                        LabeledContent("Last trace ID") {
                            Text(String(traceId.prefix(16)) + "…")
                                .font(.caption.monospaced())
                                .textSelection(.enabled)
                        }
                        .accessibilityIdentifier("mcuLabLastTraceId")
                    }

                    Text(controller.lastForwardStatus)
                        .font(.caption)
                        .foregroundStyle(.secondary)
                        .accessibilityIdentifier("mcuLabOtelStatus")
                }
            }
            .navigationTitle("Telemetry & OTel")
            .navigationBarTitleDisplayMode(.inline)
            .toolbar {
                ToolbarItem(placement: .confirmationAction) {
                    Button("Done") {
                        dismiss()
                    }
                    .accessibilityIdentifier("mcuLabOtelSettingsDoneButton")
                }
            }
        }
    }
}
