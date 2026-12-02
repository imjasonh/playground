import SwiftUI

/// Registration entry for the multi-MCU BLE telemetry, Cloud Trace profiling, and BLE OTA lab.
enum MCULabExperiment {
    static let experiment = Experiment(
        id: "mcu-lab",
        title: "MCU Lab",
        summary: "Scan nearby MCU Lab boards, inspect per-board metrics & controls, OTA update apps, and forward OTel telemetry.",
        icon: "cpu"
    ) {
        MCULabView()
    }
}
