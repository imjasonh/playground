import AppKit
import SwiftUI

/// Owns the Antigravity usage monitor (polling + GCP export) and its windows.
@MainActor
final class UsageController {
    private let settings = AppSettings()
    private let viewModel: MonitorViewModel
    private var usageWindow: NSWindow?
    private var settingsWindow: NSWindow?

    init() {
        viewModel = MonitorViewModel(settings: settings)
        viewModel.start()
    }

    /// Short label for the context menu, e.g. "72%" or "AGY".
    var summary: String { viewModel.menuBarLabel }

    func show() {
        if usageWindow == nil {
            let view = MenuBarPopoverView(viewModel: viewModel, settings: settings) { [weak self] in
                self?.showSettings()
            }
            usageWindow = makeWindow("Antigravity Usage", NSHostingView(rootView: view))
        }
        present(usageWindow)
    }

    private func showSettings() {
        if settingsWindow == nil {
            settingsWindow = makeWindow("Antigravity Settings", NSHostingView(rootView: SettingsView(settings: settings)))
        }
        present(settingsWindow)
    }

    private func makeWindow(_ title: String, _ content: NSView) -> NSWindow {
        let w = NSWindow(contentViewController: {
            let vc = NSViewController()
            vc.view = content
            return vc
        }())
        w.title = title
        w.styleMask = [.titled, .closable]
        w.isReleasedWhenClosed = false
        return w
    }

    private func present(_ w: NSWindow?) {
        NSApp.activate()
        w?.center()
        w?.makeKeyAndOrderFront(nil)
    }
}
