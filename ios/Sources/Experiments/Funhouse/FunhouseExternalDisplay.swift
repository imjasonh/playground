import SwiftUI
import UIKit

/// Shared state bridged from `FunhouseSession` to an attached external display
/// (AirPlay Screen Mirroring TV or wired HDMI/USB-C display).
@MainActor
final class FunhouseExternalDisplayCoordinator: ObservableObject {
    static let shared = FunhouseExternalDisplayCoordinator()

    @Published private(set) var isExternalDisplayConnected = false
    @Published var isFunhouseActive = false
    @Published var currentFrame: UIImage?
    @Published var countdownRemaining: Int?
    @Published var showShutterFlash = false
    @Published var filterTitle: String = FunhouseFilter.wavy.title

    private init() {}

    func setConnected(_ connected: Bool) {
        isExternalDisplayConnected = connected
    }

    func resetSession() {
        isFunhouseActive = false
        currentFrame = nil
        countdownRemaining = nil
        showShutterFlash = false
    }
}

/// Scene delegate attached to `.windowExternalDisplayNonInteractive` scenes
/// so AirPlay TVs and HDMI displays automatically receive a full-screen,
/// chrome-free Funhouse mirror feed.
final class FunhouseExternalSceneDelegate: UIResponder, UIWindowSceneDelegate {
    var window: UIWindow?

    func scene(
        _ scene: UIScene,
        willConnectTo session: UISceneSession,
        options connectionOptions: UIScene.ConnectionOptions
    ) {
        guard let windowScene = scene as? UIWindowScene else { return }
        let window = UIWindow(windowScene: windowScene)
        window.rootViewController = UIHostingController(rootView: FunhouseExternalDisplayView())
        window.isHidden = false
        self.window = window
        Task { @MainActor in
            FunhouseExternalDisplayCoordinator.shared.setConnected(true)
        }
    }

    func sceneDidDisconnect(_ scene: UIScene) {
        window = nil
        Task { @MainActor in
            FunhouseExternalDisplayCoordinator.shared.setConnected(false)
        }
    }
}

/// Clean full-screen view rendered on the AirPlay TV / external display.
struct FunhouseExternalDisplayView: View {
    @ObservedObject private var coordinator = FunhouseExternalDisplayCoordinator.shared

    var body: some View {
        ZStack {
            Color.black.ignoresSafeArea()

            if coordinator.isFunhouseActive, let frame = coordinator.currentFrame {
                Image(uiImage: frame)
                    .resizable()
                    .scaledToFit()
                    .frame(maxWidth: .infinity, maxHeight: .infinity)
                    .ignoresSafeArea()

                if let remaining = coordinator.countdownRemaining {
                    Text("\(remaining)")
                        .font(.system(size: 160, weight: .black, design: .rounded))
                        .foregroundStyle(.white)
                        .shadow(color: .black.opacity(0.6), radius: 16)
                        .transition(.scale.combined(with: .opacity))
                }

                if coordinator.showShutterFlash {
                    Color.white
                        .ignoresSafeArea()
                        .transition(.opacity)
                }
            } else {
                VStack(spacing: 16) {
                    Image(systemName: "face.smiling.inverse")
                        .font(.system(size: 72))
                        .foregroundStyle(.yellow)
                        .accessibilityHidden(true)
                    Text("Playground Funhouse")
                        .font(.largeTitle.weight(.bold))
                        .foregroundStyle(.white)
                    Text("Open Funhouse on iPhone to cast the live mirror.")
                        .font(.title3)
                        .foregroundStyle(.secondary)
                }
                .padding()
            }
        }
        .animation(.easeOut(duration: 0.15), value: coordinator.showShutterFlash)
        .animation(.easeOut(duration: 0.2), value: coordinator.countdownRemaining)
    }
}
