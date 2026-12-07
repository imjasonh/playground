import SwiftUI

/// Registration entry for the Funhouse experiment.
enum FunhouseExperiment {
    static let experiment = Experiment(
        id: "funhouse",
        title: "Funhouse",
        summary: "Live camera distortions & on-device face filters for AirPlay TV + Apple Watch.",
        icon: "face.smiling.inverse"
    ) {
        FunhouseView()
    }
}
