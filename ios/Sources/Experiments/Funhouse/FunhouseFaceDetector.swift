import CoreImage
import Foundation
import Vision

/// On-device Vision face & landmark detector for Funhouse.
/// Runs synchronously on the camera processing queue at a throttled cadence so
/// video rendering stays smooth while face-tracked warps stay locked on.
final class FunhouseFaceDetector {
    private var lastDetectionTime: CFTimeInterval = 0
    private var smoothedFaces: [FunhouseDetectedFace] = []
    private let minimumInterval: CFTimeInterval

    init(minimumInterval: CFTimeInterval = 1.0 / 18.0) {
        self.minimumInterval = minimumInterval
    }

    func reset() {
        smoothedFaces = []
        lastDetectionTime = 0
    }

    /// Detect faces in an upright `CIImage` (normalized origin at (0, 0)),
    /// reusing the last smoothed result between detection ticks.
    func detect(in uprightImage: CIImage, now: CFTimeInterval) -> [FunhouseDetectedFace] {
        guard now - lastDetectionTime >= minimumInterval else {
            return smoothedFaces
        }
        lastDetectionTime = now

        let normalized = uprightImage.transformed(
            by: CGAffineTransform(
                translationX: -uprightImage.extent.origin.x,
                y: -uprightImage.extent.origin.y
            )
        )
        let size = normalized.extent.size
        guard size.width > 0, size.height > 0 else {
            smoothedFaces = []
            return []
        }

        let request = VNDetectFaceLandmarksRequest()
        let handler = VNImageRequestHandler(ciImage: normalized, orientation: .up, options: [:])
        do {
            try handler.perform([request])
            let observations = request.results ?? []
            let rawFaces = observations
                .map { FunhouseFaceMapper.face(from: $0, imageSize: size) }
                .sorted { lhs, rhs in
                    (lhs.boundingBox.width * lhs.boundingBox.height)
                        > (rhs.boundingBox.width * rhs.boundingBox.height)
                }
            smoothedFaces = FunhouseFaceMapper.smooth(previous: smoothedFaces, current: rawFaces)
        } catch {
            // Keep the last known faces on transient Vision errors.
        }
        return smoothedFaces
    }
}
