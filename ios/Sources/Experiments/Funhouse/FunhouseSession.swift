import AVFoundation
import Combine
import CoreImage
import QuartzCore
import UIKit

/// Camera + Vision + Core Image + AirPlay + Watch coordinator for Funhouse.
@MainActor
final class FunhouseSession: ObservableObject {
    enum RunState: Equatable {
        case idle
        case running
        case denied
        case noCamera
        case failed(String)
    }

    @Published private(set) var runState: RunState = .idle
    @Published private(set) var previewImage: UIImage?
    @Published private(set) var detectedFaceCount: Int = 0
    @Published private(set) var cameraPosition: AVCaptureDevice.Position = .front
    @Published var selectedCategory: FunhouseCategory = .warps
    @Published var selectedFilter: FunhouseFilter = .wavy {
        didSet {
            if selectedFilter.category != selectedCategory {
                selectedCategory = selectedFilter.category
            }
            pipeline.setFilter(selectedFilter)
            externalDisplay.filterTitle = selectedFilter.title
            pushWatchState()
        }
    }
    @Published var countdownEnabled: Bool = false {
        didSet {
            pushWatchState()
        }
    }
    @Published private(set) var countdownRemaining: Int?
    @Published private(set) var showShutterFlash: Bool = false
    @Published private(set) var isSavingPhoto: Bool = false
    @Published private(set) var savedPhotoCount: Int = 0
    @Published private(set) var statusBanner: String?
    @Published private(set) var isExternalDisplayConnected: Bool = false
    @Published var hidePhoneOverlay: Bool = false

    private let pipeline = FunhouseCapturePipeline()
    private let externalDisplay = FunhouseExternalDisplayCoordinator.shared
    private let watchBridge = FunhouseWatchPhoneSession.shared

    private var cancellables: Set<AnyCancellable> = []
    private var orientationObserver: NSObjectProtocol?
    private var countdownTask: Task<Void, Never>?
    private var bannerTask: Task<Void, Never>?
    private var flashTask: Task<Void, Never>?
    private var isStarted = false
    private var shouldResumeOnForeground = false
    private var previousIdleTimerDisabled: Bool?

    init() {
        isExternalDisplayConnected = externalDisplay.isExternalDisplayConnected
        externalDisplay.$isExternalDisplayConnected
            .receive(on: DispatchQueue.main)
            .sink { [weak self] connected in
                guard let self else { return }
                self.isExternalDisplayConnected = connected
                self.pushWatchState()
            }
            .store(in: &cancellables)
    }

    func start() {
        guard !isStarted else { return }
        isStarted = true
        shouldResumeOnForeground = false

        if previousIdleTimerDisabled == nil {
            previousIdleTimerDisabled = UIApplication.shared.isIdleTimerDisabled
        }
        UIApplication.shared.isIdleTimerDisabled = true

        UIDevice.current.beginGeneratingDeviceOrientationNotifications()
        updateOrientation(UIDevice.current.orientation)
        orientationObserver = NotificationCenter.default.addObserver(
            forName: UIDevice.orientationDidChangeNotification,
            object: nil,
            queue: .main
        ) { [weak self] _ in
            Task { @MainActor in
                self?.updateOrientation(UIDevice.current.orientation)
            }
        }

        externalDisplay.isFunhouseActive = true
        externalDisplay.filterTitle = selectedFilter.title

        pipeline.setFilter(selectedFilter)
        pipeline.onFrame = { [weak self] image, faceCount in
            Task { @MainActor [weak self] in
                guard let self, self.isStarted else { return }
                self.previewImage = image
                self.detectedFaceCount = faceCount
                self.externalDisplay.currentFrame = image
            }
        }

        watchBridge.onCommand = { [weak self] command in
            self?.handleWatchCommand(command)
        }
        pushWatchState()

        Task {
            let granted = await Self.requestCameraAccess()
            guard self.isStarted else { return }
            guard granted else {
                self.runState = .denied
                return
            }
            self.startPipeline(position: self.cameraPosition)
        }
    }

    func stop() {
        guard isStarted else { return }
        isStarted = false
        countdownTask?.cancel()
        countdownTask = nil
        countdownRemaining = nil
        bannerTask?.cancel()
        bannerTask = nil
        flashTask?.cancel()
        flashTask = nil
        showShutterFlash = false

        if let previous = previousIdleTimerDisabled {
            UIApplication.shared.isIdleTimerDisabled = previous
            previousIdleTimerDisabled = nil
        }

        if let orientationObserver {
            NotificationCenter.default.removeObserver(orientationObserver)
            self.orientationObserver = nil
        }
        UIDevice.current.endGeneratingDeviceOrientationNotifications()

        pipeline.onFrame = nil
        pipeline.stop()
        watchBridge.onCommand = nil
        externalDisplay.resetSession()
        pushWatchState(activeOverride: false)
        previewImage = nil
        detectedFaceCount = 0
        runState = .idle
    }

    func handleDidEnterBackground() {
        guard isStarted else { return }
        shouldResumeOnForeground = true
        stop()
    }

    func handleDidBecomeActive() {
        guard shouldResumeOnForeground else { return }
        shouldResumeOnForeground = false
        start()
    }

    func flipCamera() {
        let next: AVCaptureDevice.Position = (cameraPosition == .front) ? .back : .front
        cameraPosition = next
        startPipeline(position: next)
    }

    func selectCategory(_ category: FunhouseCategory) {
        selectedCategory = category
        let filters = FunhouseFilter.filters(in: category)
        if !filters.contains(selectedFilter), let first = filters.first {
            selectedFilter = first
        }
    }

    func selectFilter(_ filter: FunhouseFilter) {
        selectedFilter = filter
    }

    func toggleCountdown() {
        countdownEnabled.toggle()
    }

    /// Snap a photo immediately, or run a 3-second countdown when timer mode is on.
    func capturePhoto() {
        if countdownTask != nil {
            countdownTask?.cancel()
            countdownTask = nil
            countdownRemaining = nil
            externalDisplay.countdownRemaining = nil
            return
        }
        guard !isSavingPhoto else { return }

        if countdownEnabled {
            countdownTask = Task { [weak self] in
                guard let self else { return }
                for tick in stride(from: 3, through: 1, by: -1) {
                    guard !Task.isCancelled else { return }
                    self.countdownRemaining = tick
                    self.externalDisplay.countdownRemaining = tick
                    UIImpactFeedbackGenerator(style: .light).impactOccurred()
                    try? await Task.sleep(nanoseconds: 1_000_000_000)
                }
                guard !Task.isCancelled else { return }
                self.countdownRemaining = nil
                self.externalDisplay.countdownRemaining = nil
                self.countdownTask = nil
                await self.saveCurrentFrame()
            }
        } else {
            Task { [weak self] in
                await self?.saveCurrentFrame()
            }
        }
    }

    // MARK: - Photo Saving

    private func saveCurrentFrame() async {
        guard let image = previewImage else {
            showBanner("No camera frame to save yet.")
            pushWatchState(eventMessage: "No frame")
            return
        }
        guard !isSavingPhoto else { return }
        isSavingPhoto = true
        triggerShutterFlash()
        UIImpactFeedbackGenerator(style: .medium).impactOccurred()

        do {
            try await FunhousePhotoSaver.saveJPEG(image)
            savedPhotoCount += 1
            showBanner("Saved to Photos")
            pushWatchState(eventMessage: "Saved!")
        } catch {
            showBanner(error.localizedDescription)
            pushWatchState(eventMessage: "Save failed")
        }
        isSavingPhoto = false
    }

    private func triggerShutterFlash() {
        flashTask?.cancel()
        showShutterFlash = true
        externalDisplay.showShutterFlash = true
        flashTask = Task { [weak self] in
            try? await Task.sleep(nanoseconds: 160_000_000)
            guard !Task.isCancelled else { return }
            self?.showShutterFlash = false
            self?.externalDisplay.showShutterFlash = false
            self?.flashTask = nil
        }
    }

    private func showBanner(_ message: String) {
        bannerTask?.cancel()
        statusBanner = message
        bannerTask = Task { [weak self] in
            try? await Task.sleep(nanoseconds: 2_200_000_000)
            guard !Task.isCancelled else { return }
            self?.statusBanner = nil
        }
    }

    // MARK: - Watch Sync

    private func pushWatchState(activeOverride: Bool? = nil, eventMessage: String? = nil) {
        let state = FunhouseWatchState(
            isActive: activeOverride ?? isStarted,
            selectedFilterID: selectedFilter.rawValue,
            countdownSeconds: countdownEnabled ? 3 : 0,
            savedPhotoCount: savedPhotoCount,
            lastEventMessage: eventMessage,
            isExternalDisplayConnected: isExternalDisplayConnected,
            updatedAt: Date()
        )
        watchBridge.send(state)
    }

    private func handleWatchCommand(_ command: FunhouseWatchCommand) {
        switch command.action {
        case .selectFilter:
            if let id = command.filterID, let filter = FunhouseFilter(rawValue: id) {
                selectedFilter = filter
            }
        case .capturePhoto:
            capturePhoto()
        case .toggleCountdown:
            toggleCountdown()
        }
    }

    // MARK: - Camera Pipeline Helpers

    private func startPipeline(position: AVCaptureDevice.Position) {
        pipeline.start(position: position) { [weak self] result in
            Task { @MainActor [weak self] in
                guard let self, self.isStarted else { return }
                switch result {
                case .success:
                    self.runState = .running
                case .failure(FunhouseCameraError.noCamera):
                    self.runState = .noCamera
                case .failure(let error):
                    self.runState = .failed(error.localizedDescription)
                }
            }
        }
    }

    private func updateOrientation(_ raw: UIDeviceOrientation) {
        pipeline.setOrientation(Self.resolvedDeviceOrientation(raw))
    }

    private static func requestCameraAccess() async -> Bool {
        switch AVCaptureDevice.authorizationStatus(for: .video) {
        case .authorized:
            return true
        case .notDetermined:
            return await AVCaptureDevice.requestAccess(for: .video)
        default:
            return false
        }
    }

    private static func resolvedDeviceOrientation(_ raw: UIDeviceOrientation) -> UIDeviceOrientation {
        switch raw {
        case .portrait, .portraitUpsideDown, .landscapeLeft, .landscapeRight:
            return raw
        default:
            if let scene = UIApplication.shared.connectedScenes
                .compactMap({ $0 as? UIWindowScene })
                .first
            {
                switch scene.effectiveGeometry.interfaceOrientation {
                case .portrait: return .portrait
                case .portraitUpsideDown: return .portraitUpsideDown
                case .landscapeLeft: return .landscapeLeft
                case .landscapeRight: return .landscapeRight
                default: break
                }
            }
            return .portrait
        }
    }

    /// Map device orientation + camera position to the upright `CGImagePropertyOrientation`
    /// for sensor-native landscape-right camera buffers (mirrored for front camera so
    /// the TV and phone behave like a real mirror).
    static func imageOrientation(
        deviceOrientation: UIDeviceOrientation,
        cameraPosition: AVCaptureDevice.Position
    ) -> CGImagePropertyOrientation {
        FunhouseCapturePipeline.imageOrientation(
            deviceOrientation: deviceOrientation,
            cameraPosition: cameraPosition
        )
    }
}

/// Off-main-actor camera capture, Vision face detection, and Core Image filter
/// pipeline. All mutable shared state is guarded by `stateLock`.
private final class FunhouseCapturePipeline: NSObject, AVCaptureVideoDataOutputSampleBufferDelegate, @unchecked Sendable {
    private let captureSession = AVCaptureSession()
    private let sessionQueue = DispatchQueue(label: "io.github.imjasonh.funhouse.session")
    private let processingQueue = DispatchQueue(label: "io.github.imjasonh.funhouse.processing", qos: .userInitiated)
    private let videoOutput = AVCaptureVideoDataOutput()
    private let filterEngine = FunhouseFilterEngine()
    private let faceDetector = FunhouseFaceDetector()
    private let startTime = CACurrentMediaTime()

    private let stateLock = NSLock()
    private var activeFilter: FunhouseFilter = .wavy
    private var activeCameraPosition: AVCaptureDevice.Position = .front
    private var activeDeviceOrientation: UIDeviceOrientation = .portrait
    private var isBusyFrame = false
    private var frameHandler: ((UIImage, Int) -> Void)?

    var onFrame: ((UIImage, Int) -> Void)? {
        get {
            stateLock.lock()
            defer { stateLock.unlock() }
            return frameHandler
        }
        set {
            stateLock.lock()
            frameHandler = newValue
            stateLock.unlock()
        }
    }

    func setFilter(_ filter: FunhouseFilter) {
        stateLock.lock()
        activeFilter = filter
        stateLock.unlock()
    }

    func setOrientation(_ orientation: UIDeviceOrientation) {
        stateLock.lock()
        activeDeviceOrientation = orientation
        stateLock.unlock()
    }

    func start(
        position: AVCaptureDevice.Position,
        completion: @escaping (Result<Void, Error>) -> Void
    ) {
        stateLock.lock()
        activeCameraPosition = position
        stateLock.unlock()

        processingQueue.async { [faceDetector] in
            faceDetector.reset()
        }

        sessionQueue.async { [weak self] in
            guard let self else { return }
            do {
                try self.configureSession(position: position)
                if !self.captureSession.isRunning {
                    self.captureSession.startRunning()
                }
                completion(.success(()))
            } catch {
                completion(.failure(error))
            }
        }
    }

    func stop() {
        sessionQueue.async { [captureSession] in
            if captureSession.isRunning {
                captureSession.stopRunning()
            }
        }
    }

    private func configureSession(position: AVCaptureDevice.Position) throws {
        captureSession.beginConfiguration()
        defer { captureSession.commitConfiguration() }

        captureSession.sessionPreset = .hd1280x720

        for input in captureSession.inputs {
            captureSession.removeInput(input)
        }
        for output in captureSession.outputs {
            captureSession.removeOutput(output)
        }

        guard let device = Self.camera(for: position) else {
            throw FunhouseCameraError.noCamera
        }
        let input = try AVCaptureDeviceInput(device: device)
        guard captureSession.canAddInput(input) else {
            throw FunhouseCameraError.cannotAddInput
        }
        captureSession.addInput(input)

        videoOutput.alwaysDiscardsLateVideoFrames = true
        videoOutput.videoSettings = [
            kCVPixelBufferPixelFormatTypeKey as String: kCVPixelFormatType_32BGRA
        ]
        guard captureSession.canAddOutput(videoOutput) else {
            throw FunhouseCameraError.cannotAddOutput
        }
        captureSession.addOutput(videoOutput)
        videoOutput.setSampleBufferDelegate(self, queue: processingQueue)

        if let connection = videoOutput.connection(with: .video),
           connection.isVideoMirroringSupported {
            connection.automaticallyAdjustsVideoMirroring = false
            connection.isVideoMirrored = false
        }
    }

    private static func camera(for position: AVCaptureDevice.Position) -> AVCaptureDevice? {
        AVCaptureDevice.default(.builtInWideAngleCamera, for: .video, position: position)
            ?? AVCaptureDevice.default(for: .video)
    }

    static func imageOrientation(
        deviceOrientation: UIDeviceOrientation,
        cameraPosition: AVCaptureDevice.Position
    ) -> CGImagePropertyOrientation {
        let isFront = (cameraPosition == .front)
        switch deviceOrientation {
        case .portrait:
            return isFront ? .leftMirrored : .right
        case .portraitUpsideDown:
            return isFront ? .rightMirrored : .left
        case .landscapeLeft:
            return isFront ? .downMirrored : .up
        case .landscapeRight:
            return isFront ? .upMirrored : .down
        default:
            return isFront ? .leftMirrored : .right
        }
    }

    func captureOutput(
        _ output: AVCaptureOutput,
        didOutput sampleBuffer: CMSampleBuffer,
        from connection: AVCaptureConnection
    ) {
        stateLock.lock()
        if isBusyFrame {
            stateLock.unlock()
            return
        }
        isBusyFrame = true
        let filter = activeFilter
        let position = activeCameraPosition
        let orientation = activeDeviceOrientation
        let handler = frameHandler
        stateLock.unlock()

        defer {
            stateLock.lock()
            isBusyFrame = false
            stateLock.unlock()
        }

        guard let pixelBuffer = CMSampleBufferGetImageBuffer(sampleBuffer) else { return }
        let ciOrientation = Self.imageOrientation(
            deviceOrientation: orientation,
            cameraPosition: position
        )
        let upright = CIImage(cvPixelBuffer: pixelBuffer).oriented(ciOrientation)
        let now = CACurrentMediaTime()

        let faces: [FunhouseDetectedFace]
        if filter.requiresFaceDetection || filter == .bulge {
            faces = faceDetector.detect(in: upright, now: now)
        } else {
            faces = []
        }

        let phase = now - startTime
        let filtered = filterEngine.apply(filter: filter, to: upright, faces: faces, phase: phase)
        guard let rendered = filterEngine.renderUIImage(from: filtered) else { return }
        handler?(rendered, faces.count)
    }
}

enum FunhouseCameraError: Error, LocalizedError {
    case noCamera
    case cannotAddInput
    case cannotAddOutput

    var errorDescription: String? {
        switch self {
        case .noCamera:
            return "No camera available on this device."
        case .cannotAddInput:
            return "Could not attach camera input."
        case .cannotAddOutput:
            return "Could not attach video output."
        }
    }
}
