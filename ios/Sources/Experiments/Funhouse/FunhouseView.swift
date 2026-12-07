import SwiftUI

/// Live camera funhouse mirror with on-device face distortions, AirPlay TV
/// external display output, and Apple Watch remote control.
struct FunhouseView: View {
    private enum PresentedSheet: Identifiable {
        case airPlayGuide(isConnected: Bool)

        var id: String {
            switch self {
            case .airPlayGuide: return "airPlayGuide"
            }
        }
    }

    @StateObject private var session = FunhouseSession()
    @State private var presentedSheet: PresentedSheet?
    @Environment(\.scenePhase) private var scenePhase

    var body: some View {
        ZStack {
            Color.black.ignoresSafeArea()

            cameraStage

            if !session.hidePhoneOverlay {
                controlsOverlay
            } else {
                cleanModeRestoreButton
            }

            if let remaining = session.countdownRemaining {
                Text("\(remaining)")
                    .font(.system(size: 120, weight: .black, design: .rounded))
                    .foregroundStyle(.white)
                    .shadow(color: .black.opacity(0.6), radius: 12)
                    .transition(.scale.combined(with: .opacity))
                    .accessibilityIdentifier("funhouseCountdown")
            }

            if session.showShutterFlash {
                Color.white
                    .ignoresSafeArea()
                    .allowsHitTesting(false)
                    .transition(.opacity)
            }
        }
        .animation(.easeOut(duration: 0.15), value: session.showShutterFlash)
        .animation(.easeOut(duration: 0.2), value: session.countdownRemaining)
        .animation(.easeInOut(duration: 0.2), value: session.statusBanner)
        .navigationTitle("Funhouse")
        .navigationBarTitleDisplayMode(.inline)
        .toolbarBackground(.hidden, for: .navigationBar)
        .toolbarColorScheme(.dark, for: .navigationBar)
        .sheet(item: $presentedSheet) { sheet in
            switch sheet {
            case .airPlayGuide(let isConnected):
                airPlayGuideSheet(isConnected: isConnected)
                    .presentationDetents([.medium])
            }
        }
        .onAppear { session.start() }
        .onDisappear { session.stop() }
        .onChange(of: scenePhase) { _, phase in
            switch phase {
            case .background:
                session.handleDidEnterBackground()
            case .active:
                session.handleDidBecomeActive()
            default:
                break
            }
        }
    }

    // MARK: - Stage

    @ViewBuilder
    private var cameraStage: some View {
        if let image = session.previewImage {
            Image(uiImage: image)
                .resizable()
                .scaledToFill()
                .ignoresSafeArea()
                .accessibilityIdentifier("funhousePreview")
                .onTapGesture {
                    withAnimation(.easeInOut(duration: 0.2)) {
                        session.hidePhoneOverlay.toggle()
                    }
                }
        } else {
            emptyStage
        }
    }

    @ViewBuilder
    private var emptyStage: some View {
        switch session.runState {
        case .denied:
            ContentUnavailableView(
                "Camera Access Needed",
                systemImage: "camera.fill",
                description: Text("Enable Camera access in Settings to use Funhouse.")
            )
            .foregroundStyle(.white)
            .accessibilityIdentifier("funhouseCameraDenied")
        case .noCamera:
            ContentUnavailableView(
                "No Camera Available",
                systemImage: "video.slash",
                description: Text("Connect on a physical iPhone to use live distortions and AirPlay TV mirroring.")
            )
            .foregroundStyle(.white)
            .accessibilityIdentifier("funhouseNoCamera")
        case .failed(let message):
            ContentUnavailableView(
                "Camera Error",
                systemImage: "exclamationmark.triangle",
                description: Text(message)
            )
            .foregroundStyle(.white)
        case .idle, .running:
            VStack(spacing: 12) {
                ProgressView()
                    .tint(.white)
                Text("Starting camera…")
                    .font(.subheadline)
                    .foregroundStyle(.white.opacity(0.85))
            }
            .accessibilityIdentifier("funhouseLoading")
        }
    }

    // MARK: - Controls Overlay

    private var controlsOverlay: some View {
        VStack(spacing: 0) {
            topBar
                .padding(.horizontal, 12)
                .padding(.top, 8)

            if let banner = session.statusBanner {
                Text(banner)
                    .font(.footnote.weight(.semibold))
                    .foregroundStyle(.white)
                    .padding(.horizontal, 14)
                    .padding(.vertical, 8)
                    .background(.ultraThinMaterial, in: Capsule())
                    .padding(.top, 8)
                    .transition(.move(edge: .top).combined(with: .opacity))
                    .accessibilityIdentifier("funhouseStatusBanner")
            }

            if let hint = faceTrackingHint {
                Label(hint, systemImage: "face.smiling")
                    .font(.caption.weight(.semibold))
                    .foregroundStyle(.white)
                    .padding(.horizontal, 12)
                    .padding(.vertical, 6)
                    .background(.black.opacity(0.55), in: Capsule())
                    .padding(.top, 8)
                    .accessibilityIdentifier("funhouseFaceHint")
            }

            Spacer()

            bottomDeck
        }
    }

    private var topBar: some View {
        HStack(spacing: 10) {
            Button {
                presentedSheet = .airPlayGuide(isConnected: session.isExternalDisplayConnected)
            } label: {
                HStack(spacing: 6) {
                    Image(systemName: session.isExternalDisplayConnected ? "airplayvideo.circle.fill" : "airplayvideo")
                        .foregroundStyle(session.isExternalDisplayConnected ? .green : .white)
                        .accessibilityHidden(true)
                    Text(session.isExternalDisplayConnected ? "TV Live" : "AirPlay TV")
                        .font(.caption.weight(.semibold))
                        .foregroundStyle(.white)
                }
                .padding(.horizontal, 12)
                .frame(minHeight: 44)
                .background(.ultraThinMaterial, in: Capsule())
            }
            .accessibilityLabel(
                session.isExternalDisplayConnected
                    ? "AirPlay TV connected. Show TV options"
                    : "How to AirPlay to TV"
            )
            .accessibilityIdentifier("funhouseAirPlayButton")

            Spacer()

            Button {
                session.toggleCountdown()
            } label: {
                HStack(spacing: 4) {
                    Image(systemName: "timer")
                        .accessibilityHidden(true)
                    Text(session.countdownEnabled ? "3s" : "Off")
                        .font(.caption.weight(.semibold))
                }
                .foregroundStyle(session.countdownEnabled ? .yellow : .white)
                .padding(.horizontal, 12)
                .frame(minWidth: 44, minHeight: 44)
                .background(.ultraThinMaterial, in: Capsule())
            }
            .accessibilityLabel(
                session.countdownEnabled ? "Turn off 3 second photo timer" : "Turn on 3 second photo timer"
            )
            .accessibilityIdentifier("funhouseTimerButton")

            Button {
                session.flipCamera()
            } label: {
                Image(systemName: "arrow.triangle.2.circlepath.camera")
                    .font(.body.weight(.semibold))
                    .foregroundStyle(.white)
                    .frame(width: 44, height: 44)
                    .background(.ultraThinMaterial, in: Circle())
            }
            .accessibilityLabel(
                session.cameraPosition == .front ? "Switch to rear camera" : "Switch to front camera"
            )
            .accessibilityIdentifier("funhouseFlipCameraButton")
        }
    }

    private var bottomDeck: some View {
        VStack(spacing: 12) {
            categoryPicker
            filterStrip
            shutterRow
        }
        .padding(.top, 12)
        .padding(.bottom, 16)
        .background(
            LinearGradient(
                colors: [.clear, .black.opacity(0.65), .black.opacity(0.85)],
                startPoint: .top,
                endPoint: .bottom
            )
            .ignoresSafeArea(edges: .bottom)
        )
    }

    private var categoryPicker: some View {
        HStack(spacing: 8) {
            ForEach(FunhouseCategory.allCases) { category in
                let isSelected = session.selectedCategory == category
                Button {
                    session.selectCategory(category)
                } label: {
                    Label(category.title, systemImage: category.symbolName)
                        .font(.caption.weight(.semibold))
                        .foregroundStyle(isSelected ? .black : .white)
                        .padding(.horizontal, 12)
                        .frame(minHeight: 44)
                        .background(
                            isSelected ? AnyShapeStyle(.white) : AnyShapeStyle(.ultraThinMaterial),
                            in: Capsule()
                        )
                }
                .accessibilityAddTraits(isSelected ? .isSelected : [])
                .accessibilityIdentifier("funhouseCategory-\(category.id)")
            }
        }
        .padding(.horizontal, 12)
    }

    private var filterStrip: some View {
        ScrollView(.horizontal, showsIndicators: false) {
            HStack(spacing: 10) {
                ForEach(FunhouseFilter.filters(in: session.selectedCategory)) { filter in
                    let isSelected = session.selectedFilter == filter
                    Button {
                        session.selectFilter(filter)
                    } label: {
                        VStack(spacing: 4) {
                            Image(systemName: filter.symbolName)
                                .font(.title3)
                                .accessibilityHidden(true)
                            Text(filter.shortTitle)
                                .font(.caption2.weight(.semibold))
                                .lineLimit(1)
                        }
                        .foregroundStyle(isSelected ? .black : .white)
                        .frame(minWidth: 68, minHeight: 56)
                        .padding(.horizontal, 8)
                        .background(
                            isSelected ? AnyShapeStyle(.yellow) : AnyShapeStyle(.ultraThinMaterial),
                            in: RoundedRectangle(cornerRadius: 14, style: .continuous)
                        )
                    }
                    .accessibilityLabel(filter.title)
                    .accessibilityAddTraits(isSelected ? .isSelected : [])
                    .accessibilityIdentifier("funhouseFilter-\(filter.id)")
                }
            }
            .padding(.horizontal, 16)
        }
        .accessibilityIdentifier("funhouseFilterStrip")
    }

    private var shutterRow: some View {
        HStack {
            Text(session.selectedFilter.title)
                .font(.footnote.weight(.semibold))
                .foregroundStyle(.white.opacity(0.9))
                .frame(maxWidth: .infinity, alignment: .leading)
                .padding(.leading, 16)
                .accessibilityIdentifier("funhouseActiveFilterTitle")

            Button {
                session.capturePhoto()
            } label: {
                ZStack {
                    Circle()
                        .stroke(.white, lineWidth: 4)
                        .frame(width: 72, height: 72)
                    Circle()
                        .fill(session.countdownRemaining != nil ? .red : .white)
                        .frame(width: 58, height: 58)
                    if session.isSavingPhoto {
                        ProgressView()
                            .tint(.black)
                    }
                }
                .frame(minWidth: 72, minHeight: 72)
            }
            .disabled(session.isSavingPhoto)
            .accessibilityLabel(
                session.countdownRemaining != nil
                    ? "Cancel countdown"
                    : "Take Photo"
            )
            .accessibilityIdentifier("funhouseShutterButton")

            Group {
                if session.savedPhotoCount > 0 {
                    Label("\(session.savedPhotoCount)", systemImage: "photo.on.rectangle")
                        .font(.footnote.weight(.semibold))
                        .foregroundStyle(.white.opacity(0.9))
                } else {
                    Color.clear
                }
            }
            .frame(maxWidth: .infinity, alignment: .trailing)
            .padding(.trailing, 16)
        }
    }

    private var cleanModeRestoreButton: some View {
        VStack {
            HStack {
                Spacer()
                Button {
                    withAnimation(.easeInOut(duration: 0.2)) {
                        session.hidePhoneOverlay = false
                    }
                } label: {
                    Label("Controls", systemImage: "slider.horizontal.3")
                        .font(.caption.weight(.semibold))
                        .foregroundStyle(.white)
                        .padding(.horizontal, 12)
                        .frame(minHeight: 44)
                        .background(.ultraThinMaterial, in: Capsule())
                }
                .accessibilityLabel("Show controls")
                .padding(12)
            }
            Spacer()
        }
    }

    private var faceTrackingHint: String? {
        guard session.runState == .running else { return nil }
        let filter = session.selectedFilter
        guard filter.requiresFaceDetection else { return nil }
        if session.detectedFaceCount < filter.minimumFaces {
            return filter.minimumFaces == 2
                ? "Point at 2 or more faces to swap"
                : "Point camera at a face"
        }
        let noun = session.detectedFaceCount == 1 ? "face" : "faces"
        return "\(session.detectedFaceCount) \(noun) tracked"
    }

    // MARK: - AirPlay Guide Sheet

    private func airPlayGuideSheet(isConnected: Bool) -> some View {
        NavigationStack {
            VStack(alignment: .leading, spacing: 16) {
                HStack(spacing: 12) {
                    Image(systemName: isConnected ? "tv.fill" : "airplayvideo")
                        .font(.largeTitle)
                        .foregroundStyle(isConnected ? .green : .accentColor)
                        .accessibilityHidden(true)
                    VStack(alignment: .leading, spacing: 4) {
                        Text(isConnected ? "TV Display Connected" : "Cast Funhouse to a TV")
                            .font(.headline)
                        Text(
                            isConnected
                                ? "Your TV is showing the full-screen mirror feed without controls."
                                : "Swipe down from the top-right corner to open Control Center, tap Screen Mirroring, and pick your Apple TV or AirPlay 2 TV."
                        )
                        .font(.subheadline)
                        .foregroundStyle(.secondary)
                    }
                }

                Divider()

                VStack(alignment: .leading, spacing: 8) {
                    Label("Clean TV output: controls stay on iPhone while the TV shows the mirror full-screen.", systemImage: "rectangle.on.rectangle")
                        .font(.subheadline)
                    Label("Apple Watch remote: open Playground on your Watch to switch filters with the Digital Crown and snap photos.", systemImage: "applewatch")
                        .font(.subheadline)
                    Label("Tip: tap the camera preview to hide controls on iPhone too.", systemImage: "hand.tap")
                        .font(.subheadline)
                }

                Spacer()
            }
            .padding()
            .navigationTitle("AirPlay TV")
            .navigationBarTitleDisplayMode(.inline)
            .toolbar {
                ToolbarItem(placement: .confirmationAction) {
                    Button("Done") {
                        presentedSheet = nil
                    }
                }
            }
        }
    }
}
