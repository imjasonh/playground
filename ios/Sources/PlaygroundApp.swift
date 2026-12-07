import SwiftUI
import UIKit

/// Entry point for the single "Playground" iOS app. The app itself is just a
/// shell: it shows a launcher (`RootView`) listing every experiment registered
/// in `ExperimentCatalog`. New functional experiments are added there, not as
/// separate apps.
@main
struct PlaygroundApp: App {
    @UIApplicationDelegateAdaptor(PlaygroundAppDelegate.self) private var appDelegate
    @StateObject private var navigation = ExperimentNavigation()

    var body: some Scene {
        WindowGroup {
            RootView()
                .environmentObject(navigation)
                // Ride Monitor Live Activities can outlive a force-quit. Clear
                // orphans at cold launch so Dynamic Island / Lock Screen don't
                // keep looking like a ride is recording before the user opens
                // the experiment.
                .onAppear {
                    RideLiveActivityController.shared.endOrphansIfNeeded()
                }
                .onOpenURL { url in
                    if let id = ExperimentDeepLink.experimentID(from: url) {
                        navigation.openExperiment(id: id)
                    }
                }
        }
    }
}

/// Routes non-interactive external display scenes (AirPlay Screen Mirroring TV
/// or wired HDMI) to `FunhouseExternalSceneDelegate` while leaving normal phone
/// scenes managed by SwiftUI's `WindowGroup`.
final class PlaygroundAppDelegate: NSObject, UIApplicationDelegate {
    func application(
        _ application: UIApplication,
        configurationForConnecting connectingSceneSession: UISceneSession,
        options: UIScene.ConnectionOptions
    ) -> UISceneConfiguration {
        let config = UISceneConfiguration(name: nil, sessionRole: connectingSceneSession.role)
        if connectingSceneSession.role == .windowExternalDisplayNonInteractive {
            config.delegateClass = FunhouseExternalSceneDelegate.self
        }
        return config
    }
}
