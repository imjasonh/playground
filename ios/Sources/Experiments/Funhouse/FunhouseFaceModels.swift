import CoreGraphics
import Foundation
import Vision

/// Detected face geometry in upright Core Image pixel coordinates (origin at bottom-left).
struct FunhouseDetectedFace: Equatable, Sendable {
    var boundingBox: CGRect
    var leftEyeCenter: CGPoint?
    var rightEyeCenter: CGPoint?
    var noseCenter: CGPoint?
    var mouthCenter: CGPoint?
    var rollRadians: CGFloat

    /// Estimated left eye position when detailed landmarks are unavailable.
    var resolvedLeftEye: CGPoint {
        leftEyeCenter ?? CGPoint(
            x: boundingBox.minX + boundingBox.width * 0.33,
            y: boundingBox.minY + boundingBox.height * 0.63
        )
    }

    /// Estimated right eye position when detailed landmarks are unavailable.
    var resolvedRightEye: CGPoint {
        rightEyeCenter ?? CGPoint(
            x: boundingBox.minX + boundingBox.width * 0.67,
            y: boundingBox.minY + boundingBox.height * 0.63
        )
    }

    /// Estimated nose position when detailed landmarks are unavailable.
    var resolvedNose: CGPoint {
        noseCenter ?? CGPoint(
            x: boundingBox.midX,
            y: boundingBox.minY + boundingBox.height * 0.48
        )
    }

    /// Estimated mouth position when detailed landmarks are unavailable.
    var resolvedMouth: CGPoint {
        mouthCenter ?? CGPoint(
            x: boundingBox.midX,
            y: boundingBox.minY + boundingBox.height * 0.28
        )
    }

    /// Eye-line angle in Core Image coordinates (radians), always in `[-π/2, π/2]`
    /// regardless of whether the frame is mirrored (front camera) or unmirrored (rear camera).
    var eyeLineAngle: CGFloat {
        let a = resolvedLeftEye
        let b = resolvedRightEye
        let leftMost = a.x <= b.x ? a : b
        let rightMost = a.x <= b.x ? b : a
        let dx = rightMost.x - leftMost.x
        let dy = rightMost.y - leftMost.y
        if hypot(dx, dy) > 1 {
            return atan2(dy, dx)
        }
        return rollRadians
    }
}

enum FunhouseFaceMapper {
    /// Convert a normalized Vision bounding box (`[0, 1]`, bottom-left origin)
    /// into Core Image pixel coordinates for an upright image of `imageSize`.
    static func pixelRect(fromNormalized box: CGRect, imageSize: CGSize) -> CGRect {
        CGRect(
            x: box.origin.x * imageSize.width,
            y: box.origin.y * imageSize.height,
            width: box.size.width * imageSize.width,
            height: box.size.height * imageSize.height
        )
    }

    /// Convert landmark points normalized inside `normalizedBoundingBox` to
    /// their average Core Image pixel point.
    static func centroid(
        ofNormalizedPoints points: [CGPoint],
        in normalizedBoundingBox: CGRect,
        imageSize: CGSize
    ) -> CGPoint? {
        guard !points.isEmpty else { return nil }
        var sumX: CGFloat = 0
        var sumY: CGFloat = 0
        for pt in points {
            sumX += (normalizedBoundingBox.origin.x + pt.x * normalizedBoundingBox.width) * imageSize.width
            sumY += (normalizedBoundingBox.origin.y + pt.y * normalizedBoundingBox.height) * imageSize.height
        }
        let count = CGFloat(points.count)
        return CGPoint(x: sumX / count, y: sumY / count)
    }

    /// Convert a `VNFaceObservation` to `FunhouseDetectedFace`.
    static func face(from observation: VNFaceObservation, imageSize: CGSize) -> FunhouseDetectedFace {
        let box = observation.boundingBox
        let pixelBox = pixelRect(fromNormalized: box, imageSize: imageSize)
        let landmarks = observation.landmarks
        let leftEye = landmarks?.leftEye.flatMap {
            centroid(ofNormalizedPoints: $0.normalizedPoints, in: box, imageSize: imageSize)
        }
        let rightEye = landmarks?.rightEye.flatMap {
            centroid(ofNormalizedPoints: $0.normalizedPoints, in: box, imageSize: imageSize)
        }
        let nose = landmarks?.nose.flatMap {
            centroid(ofNormalizedPoints: $0.normalizedPoints, in: box, imageSize: imageSize)
        }
        let mouth = landmarks?.outerLips.flatMap {
            centroid(ofNormalizedPoints: $0.normalizedPoints, in: box, imageSize: imageSize)
        }
        let roll = CGFloat(observation.roll?.doubleValue ?? 0)
        return FunhouseDetectedFace(
            boundingBox: pixelBox,
            leftEyeCenter: leftEye,
            rightEyeCenter: rightEye,
            noseCenter: nose,
            mouthCenter: mouth,
            rollRadians: roll
        )
    }

    /// Smoothly blend new face detections with the previous frame's faces to
    /// reduce high-frequency landmark jitter while keeping fast response.
    static func smooth(
        previous: [FunhouseDetectedFace],
        current: [FunhouseDetectedFace],
        alpha: CGFloat = 0.55
    ) -> [FunhouseDetectedFace] {
        guard !previous.isEmpty, !current.isEmpty else { return current }
        let clamped = max(0.05, min(1.0, alpha))
        return current.map { face in
            guard let match = nearestFace(to: face, in: previous) else {
                return face
            }
            let maxMatchDistance = max(face.boundingBox.width, face.boundingBox.height) * 0.85
            let distance = hypot(
                face.boundingBox.midX - match.boundingBox.midX,
                face.boundingBox.midY - match.boundingBox.midY
            )
            guard distance <= maxMatchDistance else { return face }
            return FunhouseDetectedFace(
                boundingBox: lerp(match.boundingBox, face.boundingBox, t: clamped),
                leftEyeCenter: lerpOptional(match.leftEyeCenter, face.leftEyeCenter, t: clamped),
                rightEyeCenter: lerpOptional(match.rightEyeCenter, face.rightEyeCenter, t: clamped),
                noseCenter: lerpOptional(match.noseCenter, face.noseCenter, t: clamped),
                mouthCenter: lerpOptional(match.mouthCenter, face.mouthCenter, t: clamped),
                rollRadians: match.rollRadians + (face.rollRadians - match.rollRadians) * clamped
            )
        }
    }

    private static func nearestFace(
        to target: FunhouseDetectedFace,
        in candidates: [FunhouseDetectedFace]
    ) -> FunhouseDetectedFace? {
        candidates.min { lhs, rhs in
            let dL = hypot(
                lhs.boundingBox.midX - target.boundingBox.midX,
                lhs.boundingBox.midY - target.boundingBox.midY
            )
            let dR = hypot(
                rhs.boundingBox.midX - target.boundingBox.midX,
                rhs.boundingBox.midY - target.boundingBox.midY
            )
            return dL < dR
        }
    }

    private static func lerp(_ a: CGRect, _ b: CGRect, t: CGFloat) -> CGRect {
        CGRect(
            x: a.origin.x + (b.origin.x - a.origin.x) * t,
            y: a.origin.y + (b.origin.y - a.origin.y) * t,
            width: a.size.width + (b.size.width - a.size.width) * t,
            height: a.size.height + (b.size.height - a.size.height) * t
        )
    }

    private static func lerpOptional(_ a: CGPoint?, _ b: CGPoint?, t: CGFloat) -> CGPoint? {
        guard let b else { return nil }
        guard let a else { return b }
        return CGPoint(
            x: a.x + (b.x - a.x) * t,
            y: a.y + (b.y - a.y) * t
        )
    }
}
