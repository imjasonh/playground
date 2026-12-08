import CoreImage
import UIKit

/// Real-time Core Image + Core Graphics distortion and face-filter engine.
/// Stateless per frame (aside from the reused `CIContext`), so it can be called
/// from the camera processing queue or directly from unit tests on synthetic images.
final class FunhouseFilterEngine {
    let context: CIContext

    init(context: CIContext = CIContext(options: [.useSoftwareRenderer: false])) {
        self.context = context
    }

    /// Apply `filter` to an upright `image` (normalized to origin `(0, 0)`).
    /// `faces` are in Core Image pixel coordinates (bottom-left origin).
    /// `phase` is a monotonically increasing time value (seconds) for animated effects.
    func apply(
        filter: FunhouseFilter,
        to image: CIImage,
        faces: [FunhouseDetectedFace],
        phase: Double
    ) -> CIImage {
        let base = image.extent.origin == .zero
            ? image
            : image.transformed(
                by: CGAffineTransform(
                    translationX: -image.extent.origin.x,
                    y: -image.extent.origin.y
                )
            )
        let extent = base.extent
        guard extent.width > 0, extent.height > 0 else { return base }

        let result: CIImage
        switch filter {
        case .normal:
            result = base
        case .wavy:
            result = applyWavyMirror(to: base, phase: phase)
        case .tallSkinny:
            result = applyTallSkinny(to: base)
        case .wideSquish:
            result = applyWideSquish(to: base)
        case .bulge:
            let center = faces.first.map { CGPoint(x: $0.boundingBox.midX, y: $0.boundingBox.midY) }
                ?? CGPoint(x: extent.midX, y: extent.midY)
            let radius = min(extent.width, extent.height) * 0.48
            result = applyBump(to: base, center: center, radius: radius, scale: 0.72)
        case .swirl:
            let center = CGPoint(x: extent.midX, y: extent.midY)
            let radius = min(extent.width, extent.height) * 0.48
            result = applyTwirl(to: base, center: center, radius: radius, angle: .pi * 1.35)
        case .kaleidoscope:
            result = applyKaleidoscope(to: base, phase: phase)
        case .bigEyes:
            result = applyBigEyes(to: base, faces: faces)
        case .giantHead:
            result = applyGiantHead(to: base, faces: faces)
        case .tinyFace:
            result = applyTinyFace(to: base, faces: faces)
        case .googlyEyes:
            result = applyGooglyEyes(to: base, faces: faces, phase: phase)
        case .faceSwap:
            result = applyFaceSwap(to: base, faces: faces)
        case .thermal:
            result = applyThermal(to: base)
        case .comic:
            result = applyComic(to: base)
        case .pixelate:
            result = applyPixelate(to: base)
        case .partyProps:
            result = applyPartyProps(to: base, faces: faces)
        }
        return result.cropped(to: extent)
    }

    /// Render a `CIImage` to a `UIImage` ready for SwiftUI display or JPEG export.
    func renderUIImage(from image: CIImage) -> UIImage? {
        guard let cgImage = context.createCGImage(image, from: image.extent) else {
            return nil
        }
        return UIImage(cgImage: cgImage)
    }

    // MARK: - Classic Funhouse Mirror Warps

    private func applyWavyMirror(to image: CIImage, phase: Double) -> CIImage {
        let extent = image.extent
        let w = extent.width
        let h = extent.height
        let waveShiftY = CGFloat(sin(phase * 1.6)) * h * 0.08
        let waveShiftX = CGFloat(cos(phase * 1.3)) * w * 0.08

        var current = image
        // Alternating horizontal convex/concave ridges (vertical stretch/squash bands).
        let horizontalBands: [(yFraction: CGFloat, scale: CGFloat)] = [
            (0.22, 0.68),
            (0.50, -0.68),
            (0.78, 0.68),
        ]
        let hRadius = max(32, h * 0.24)
        for band in horizontalBands {
            let center = CGPoint(x: extent.midX, y: extent.minY + h * band.yFraction + waveShiftY)
            current = applyLinearBump(
                to: current,
                center: center,
                radius: hRadius,
                angle: 0,
                scale: band.scale
            )
        }

        // Alternating vertical convex/concave ridges (horizontal funhouse wobble).
        let verticalBands: [(xFraction: CGFloat, scale: CGFloat)] = [
            (0.32, 0.55),
            (0.68, -0.55),
        ]
        let vRadius = max(32, w * 0.28)
        for band in verticalBands {
            let center = CGPoint(x: extent.minX + w * band.xFraction + waveShiftX, y: extent.midY)
            current = applyLinearBump(
                to: current,
                center: center,
                radius: vRadius,
                angle: .pi / 2,
                scale: band.scale
            )
        }

        return current.cropped(to: extent)
    }

    private func applyLinearBump(
        to image: CIImage,
        center: CGPoint,
        radius: CGFloat,
        angle: CGFloat,
        scale: CGFloat
    ) -> CIImage {
        let extent = image.extent
        guard let filter = CIFilter(
            name: "CIBumpDistortionLinear",
            parameters: [
                kCIInputImageKey: image.clampedToExtent(),
                kCIInputCenterKey: CIVector(cgPoint: center),
                kCIInputRadiusKey: radius,
                kCIInputAngleKey: angle,
                kCIInputScaleKey: scale,
            ]
        ),
        let output = filter.outputImage else {
            return image
        }
        return output.cropped(to: extent)
    }

    private func applyTallSkinny(to image: CIImage) -> CIImage {
        let extent = image.extent
        let center = CGPoint(x: extent.midX, y: extent.midY)
        // Compress horizontally toward the center, then pinch for classic tall-mirror silhouette.
        let squeezed = image
            .clampedToExtent()
            .transformed(by: CGAffineTransform(translationX: -center.x, y: -center.y))
            .transformed(by: CGAffineTransform(scaleX: 0.64, y: 1.24))
            .transformed(by: CGAffineTransform(translationX: center.x, y: center.y))
        let radius = max(extent.width, extent.height) * 0.55
        return applyPinch(to: squeezed.cropped(to: extent), center: center, radius: radius, scale: 0.35)
    }

    private func applyWideSquish(to image: CIImage) -> CIImage {
        let extent = image.extent
        let center = CGPoint(x: extent.midX, y: extent.midY)
        let stretched = image
            .clampedToExtent()
            .transformed(by: CGAffineTransform(translationX: -center.x, y: -center.y))
            .transformed(by: CGAffineTransform(scaleX: 1.38, y: 0.72))
            .transformed(by: CGAffineTransform(translationX: center.x, y: center.y))
        let radius = max(extent.width, extent.height) * 0.55
        return applyBump(to: stretched.cropped(to: extent), center: center, radius: radius, scale: 0.42)
    }

    private func applyKaleidoscope(to image: CIImage, phase: Double) -> CIImage {
        let extent = image.extent
        let center = CGPoint(x: extent.midX, y: extent.midY)
        guard let filter = CIFilter(
            name: "CIKaleidoscope",
            parameters: [
                kCIInputImageKey: image.clampedToExtent(),
                kCIInputCenterKey: CIVector(cgPoint: center),
                "inputCount": 6,
                kCIInputAngleKey: phase * 0.4,
            ]
        ),
        let output = filter.outputImage else {
            return image
        }
        return output.cropped(to: extent)
    }

    // MARK: - Face-Tracked Distortions

    private func applyBigEyes(to image: CIImage, faces: [FunhouseDetectedFace]) -> CIImage {
        guard !faces.isEmpty else { return image }
        var current = image
        for face in faces {
            let radius = max(24, face.boundingBox.width * 0.24)
            current = applyBump(to: current, center: face.resolvedLeftEye, radius: radius, scale: 0.65)
            current = applyBump(to: current, center: face.resolvedRightEye, radius: radius, scale: 0.65)
        }
        return current
    }

    private func applyGiantHead(to image: CIImage, faces: [FunhouseDetectedFace]) -> CIImage {
        guard !faces.isEmpty else { return image }
        var current = image
        for face in faces {
            let center = CGPoint(x: face.boundingBox.midX, y: face.boundingBox.midY)
            let radius = max(48, max(face.boundingBox.width, face.boundingBox.height) * 0.95)
            current = applyBump(to: current, center: center, radius: radius, scale: 0.72)
        }
        return current
    }

    private func applyTinyFace(to image: CIImage, faces: [FunhouseDetectedFace]) -> CIImage {
        guard !faces.isEmpty else { return image }
        var current = image
        for face in faces {
            let center = CGPoint(x: face.boundingBox.midX, y: face.boundingBox.midY)
            let radius = max(40, max(face.boundingBox.width, face.boundingBox.height) * 0.72)
            current = applyPinch(to: current, center: center, radius: radius, scale: 0.68)
        }
        return current
    }

    private func applyGooglyEyes(
        to image: CIImage,
        faces: [FunhouseDetectedFace],
        phase: Double
    ) -> CIImage {
        guard !faces.isEmpty else { return image }
        let size = image.extent.size
        guard let overlay = renderOverlay(size: size, draw: { ctx in
            for (index, face) in faces.enumerated() {
                let eyeRadius = max(12, face.boundingBox.width * 0.145)
                let eyes = [face.resolvedLeftEye, face.resolvedRightEye]
                for (eyeIndex, eyeCI) in eyes.enumerated() {
                    let center = CGPoint(x: eyeCI.x, y: size.height - eyeCI.y)
                    let outerRect = CGRect(
                        x: center.x - eyeRadius,
                        y: center.y - eyeRadius,
                        width: eyeRadius * 2,
                        height: eyeRadius * 2
                    )
                    ctx.setFillColor(UIColor.white.cgColor)
                    ctx.fillEllipse(in: outerRect)
                    ctx.setStrokeColor(UIColor.black.cgColor)
                    ctx.setLineWidth(max(2, eyeRadius * 0.12))
                    ctx.strokeEllipse(in: outerRect)

                    // Each pupil orbits at a slightly different frequency so the eyes go wonderfully cross-eyed.
                    let speed = eyeIndex == 0 ? 4.3 : -5.1
                    let angle = phase * speed + Double(index) * 1.7 + Double(eyeIndex) * 2.4
                    let orbit = eyeRadius * 0.34
                    let pupilRadius = eyeRadius * 0.48
                    let pupilCenter = CGPoint(
                        x: center.x + CGFloat(cos(angle)) * orbit,
                        y: center.y + CGFloat(sin(angle)) * orbit
                    )
                    let pupilRect = CGRect(
                        x: pupilCenter.x - pupilRadius,
                        y: pupilCenter.y - pupilRadius,
                        width: pupilRadius * 2,
                        height: pupilRadius * 2
                    )
                    ctx.setFillColor(UIColor.black.cgColor)
                    ctx.fillEllipse(in: pupilRect)

                    // Tiny specular highlight dot.
                    let highlightRadius = pupilRadius * 0.28
                    let highlightRect = CGRect(
                        x: pupilCenter.x - pupilRadius * 0.35,
                        y: pupilCenter.y - pupilRadius * 0.45,
                        width: highlightRadius * 2,
                        height: highlightRadius * 2
                    )
                    ctx.setFillColor(UIColor.white.cgColor)
                    ctx.fillEllipse(in: highlightRect)
                }
            }
        }) else {
            return image
        }
        return overlay.composited(over: image)
    }

    private func applyFaceSwap(to image: CIImage, faces: [FunhouseDetectedFace]) -> CIImage {
        guard faces.count >= 2 else { return image }
        let original = image
        var composed = image
        let pairCount = faces.count / 2
        for pair in 0..<pairCount {
            let faceA = faces[pair * 2]
            let faceB = faces[pair * 2 + 1]
            composed = pasteFace(from: faceA, onto: faceB, source: original, canvas: composed)
            composed = pasteFace(from: faceB, onto: faceA, source: original, canvas: composed)
        }
        return composed
    }

    private func pasteFace(
        from sourceFace: FunhouseDetectedFace,
        onto targetFace: FunhouseDetectedFace,
        source: CIImage,
        canvas: CIImage
    ) -> CIImage {
        let srcBox = sourceFace.boundingBox
        let dstBox = targetFace.boundingBox
        guard srcBox.width > 4, srcBox.height > 4, dstBox.width > 4, dstBox.height > 4 else {
            return canvas
        }

        let scaleX = dstBox.width / srcBox.width
        let scaleY = dstBox.height / srcBox.height
        let deltaAngle = targetFace.eyeLineAngle - sourceFace.eyeLineAngle
        let transform = CGAffineTransform(translationX: -srcBox.midX, y: -srcBox.midY)
            .concatenating(CGAffineTransform(scaleX: scaleX, y: scaleY))
            .concatenating(CGAffineTransform(rotationAngle: deltaAngle))
            .concatenating(CGAffineTransform(translationX: dstBox.midX, y: dstBox.midY))

        let warpedFace = source.transformed(by: transform)

        // Soft feathered oval mask centered on targetFace.
        let radius = max(dstBox.width, dstBox.height) * 0.56
        guard let maskFilter = CIFilter(
            name: "CIRadialGradient",
            parameters: [
                "inputCenter": CIVector(cgPoint: CGPoint(x: dstBox.midX, y: dstBox.midY)),
                "inputRadius0": radius * 0.58,
                "inputRadius1": radius,
                "inputColor0": CIColor(red: 1, green: 1, blue: 1, alpha: 1),
                "inputColor1": CIColor(red: 0, green: 0, blue: 0, alpha: 0),
            ]
        ),
        let mask = maskFilter.outputImage?.cropped(to: canvas.extent),
        let blend = CIFilter(
            name: "CIBlendWithMask",
            parameters: [
                kCIInputImageKey: warpedFace,
                kCIInputBackgroundImageKey: canvas,
                kCIInputMaskImageKey: mask,
            ]
        ),
        let output = blend.outputImage else {
            return canvas
        }
        return output.cropped(to: canvas.extent)
    }

    // MARK: - Stylized & Overlay Filters

    private func applyThermal(to image: CIImage) -> CIImage {
        guard let filter = CIFilter(
            name: "CIFalseColor",
            parameters: [
                kCIInputImageKey: image,
                "inputColor0": CIColor(red: 0.08, green: 0.02, blue: 0.38, alpha: 1.0),
                "inputColor1": CIColor(red: 1.0, green: 0.85, blue: 0.12, alpha: 1.0),
            ]
        ),
        let output = filter.outputImage else {
            return image
        }
        return output
    }

    private func applyComic(to image: CIImage) -> CIImage {
        guard let filter = CIFilter(
            name: "CIComicEffect",
            parameters: [kCIInputImageKey: image]
        ),
        let output = filter.outputImage else {
            return image
        }
        return output
    }

    private func applyPixelate(to image: CIImage) -> CIImage {
        let extent = image.extent
        let blockSize = max(8, min(extent.width, extent.height) / 36.0)
        guard let filter = CIFilter(
            name: "CIPixellate",
            parameters: [
                kCIInputImageKey: image.clampedToExtent(),
                kCIInputCenterKey: CIVector(cgPoint: CGPoint(x: extent.midX, y: extent.midY)),
                kCIInputScaleKey: blockSize,
            ]
        ),
        let output = filter.outputImage else {
            return image
        }
        return output.cropped(to: extent)
    }

    private func applyPartyProps(to image: CIImage, faces: [FunhouseDetectedFace]) -> CIImage {
        guard !faces.isEmpty else { return image }
        let size = image.extent.size
        guard let overlay = renderOverlay(size: size, draw: { ctx in
            for face in faces {
                let leftEye = CGPoint(x: face.resolvedLeftEye.x, y: size.height - face.resolvedLeftEye.y)
                let rightEye = CGPoint(x: face.resolvedRightEye.x, y: size.height - face.resolvedRightEye.y)
                let nose = CGPoint(x: face.resolvedNose.x, y: size.height - face.resolvedNose.y)
                let mouth = CGPoint(x: face.resolvedMouth.x, y: size.height - face.resolvedMouth.y)
                let angle = -face.eyeLineAngle
                let faceW = face.boundingBox.width
                let faceH = face.boundingBox.height

                // 1. Party Hat above forehead (offset along tilted head axis)
                let eyeMid = CGPoint(x: (leftEye.x + rightEye.x) * 0.5, y: (leftEye.y + rightEye.y) * 0.5)
                let foreheadOffset = faceH * 0.36
                let foreheadCenter = CGPoint(
                    x: eyeMid.x + sin(angle) * foreheadOffset,
                    y: eyeMid.y - cos(angle) * foreheadOffset
                )
                ctx.saveGState()
                ctx.translateBy(x: foreheadCenter.x, y: foreheadCenter.y)
                ctx.rotate(by: angle)
                let hatWidth = faceW * 0.72
                let hatHeight = faceH * 0.78
                let hatPath = UIBezierPath()
                hatPath.move(to: CGPoint(x: -hatWidth * 0.5, y: 0))
                hatPath.addLine(to: CGPoint(x: hatWidth * 0.5, y: 0))
                hatPath.addLine(to: CGPoint(x: 0, y: -hatHeight))
                hatPath.close()
                ctx.addPath(hatPath.cgPath)
                ctx.setFillColor(UIColor.systemPink.cgColor)
                ctx.fillPath()
                ctx.addPath(hatPath.cgPath)
                ctx.setStrokeColor(UIColor.systemYellow.cgColor)
                ctx.setLineWidth(max(3, faceW * 0.025))
                ctx.strokePath()

                // Pom-pom at the tip
                let pomRadius = max(8, faceW * 0.09)
                ctx.setFillColor(UIColor.systemYellow.cgColor)
                ctx.fillEllipse(
                    in: CGRect(
                        x: -pomRadius,
                        y: -hatHeight - pomRadius,
                        width: pomRadius * 2,
                        height: pomRadius * 2
                    )
                )
                ctx.restoreGState()

                // 2. Retro Sunglasses across the eyes
                let eyeDist = max(faceW * 0.32, hypot(rightEye.x - leftEye.x, rightEye.y - leftEye.y))
                ctx.saveGState()
                ctx.translateBy(x: eyeMid.x, y: eyeMid.y)
                ctx.rotate(by: angle)
                let lensW = eyeDist * 0.88
                let lensH = lensW * 0.62
                let leftLens = CGRect(x: -eyeDist * 0.5 - lensW * 0.5, y: -lensH * 0.5, width: lensW, height: lensH)
                let rightLens = CGRect(x: eyeDist * 0.5 - lensW * 0.5, y: -lensH * 0.5, width: lensW, height: lensH)
                ctx.setFillColor(UIColor(red: 0.07, green: 0.07, blue: 0.14, alpha: 0.88).cgColor)
                let leftPath = UIBezierPath(roundedRect: leftLens, cornerRadius: lensH * 0.28)
                let rightPath = UIBezierPath(roundedRect: rightLens, cornerRadius: lensH * 0.28)
                ctx.addPath(leftPath.cgPath)
                ctx.addPath(rightPath.cgPath)
                ctx.fillPath()

                ctx.setStrokeColor(UIColor.systemCyan.cgColor)
                ctx.setLineWidth(max(3, faceW * 0.025))
                ctx.addPath(leftPath.cgPath)
                ctx.addPath(rightPath.cgPath)
                ctx.strokePath()
                // Bridge
                ctx.move(to: CGPoint(x: leftLens.maxX, y: -lensH * 0.1))
                ctx.addLine(to: CGPoint(x: rightLens.minX, y: -lensH * 0.1))
                ctx.strokePath()
                ctx.restoreGState()

                // 3. Handlebar Mustache between nose and mouth
                let stacheCenter = CGPoint(x: (nose.x + mouth.x) * 0.5, y: (nose.y + mouth.y) * 0.52)
                ctx.saveGState()
                ctx.translateBy(x: stacheCenter.x, y: stacheCenter.y)
                ctx.rotate(by: angle)
                let stacheW = faceW * 0.56
                let stacheH = faceH * 0.14
                let stache = UIBezierPath()
                stache.move(to: CGPoint(x: 0, y: -stacheH * 0.2))
                stache.addCurve(
                    to: CGPoint(x: -stacheW * 0.5, y: stacheH * 0.35),
                    controlPoint1: CGPoint(x: -stacheW * 0.18, y: -stacheH * 0.75),
                    controlPoint2: CGPoint(x: -stacheW * 0.38, y: stacheH * 0.75)
                )
                stache.addQuadCurve(
                    to: CGPoint(x: 0, y: stacheH * 0.32),
                    controlPoint: CGPoint(x: -stacheW * 0.24, y: stacheH * 0.9)
                )
                stache.addQuadCurve(
                    to: CGPoint(x: stacheW * 0.5, y: stacheH * 0.35),
                    controlPoint: CGPoint(x: stacheW * 0.24, y: stacheH * 0.9)
                )
                stache.addCurve(
                    to: CGPoint(x: 0, y: -stacheH * 0.2),
                    controlPoint1: CGPoint(x: stacheW * 0.38, y: stacheH * 0.75),
                    controlPoint2: CGPoint(x: stacheW * 0.18, y: -stacheH * 0.75)
                )
                stache.close()
                ctx.addPath(stache.cgPath)
                ctx.setFillColor(UIColor(red: 0.24, green: 0.13, blue: 0.06, alpha: 1.0).cgColor)
                ctx.fillPath()
                ctx.restoreGState()
            }
        }) else {
            return image
        }
        return overlay.composited(over: image)
    }

    // MARK: - Core Image Primitives

    private func applyBump(
        to image: CIImage,
        center: CGPoint,
        radius: CGFloat,
        scale: CGFloat
    ) -> CIImage {
        let extent = image.extent
        guard let filter = CIFilter(
            name: "CIBumpDistortion",
            parameters: [
                kCIInputImageKey: image.clampedToExtent(),
                kCIInputCenterKey: CIVector(cgPoint: center),
                kCIInputRadiusKey: radius,
                kCIInputScaleKey: scale,
            ]
        ),
        let output = filter.outputImage else {
            return image
        }
        return output.cropped(to: extent)
    }

    private func applyPinch(
        to image: CIImage,
        center: CGPoint,
        radius: CGFloat,
        scale: CGFloat
    ) -> CIImage {
        let extent = image.extent
        guard let filter = CIFilter(
            name: "CIPinchDistortion",
            parameters: [
                kCIInputImageKey: image.clampedToExtent(),
                kCIInputCenterKey: CIVector(cgPoint: center),
                kCIInputRadiusKey: radius,
                kCIInputScaleKey: scale,
            ]
        ),
        let output = filter.outputImage else {
            return image
        }
        return output.cropped(to: extent)
    }

    private func applyTwirl(
        to image: CIImage,
        center: CGPoint,
        radius: CGFloat,
        angle: CGFloat
    ) -> CIImage {
        let extent = image.extent
        guard let filter = CIFilter(
            name: "CITwirlDistortion",
            parameters: [
                kCIInputImageKey: image.clampedToExtent(),
                kCIInputCenterKey: CIVector(cgPoint: center),
                kCIInputRadiusKey: radius,
                kCIInputAngleKey: angle,
            ]
        ),
        let output = filter.outputImage else {
            return image
        }
        return output.cropped(to: extent)
    }

    private func renderOverlay(
        size: CGSize,
        draw: (CGContext) -> Void
    ) -> CIImage? {
        let format = UIGraphicsImageRendererFormat()
        format.scale = 1.0
        format.opaque = false
        let renderer = UIGraphicsImageRenderer(size: size, format: format)
        let uiImage = renderer.image { rendererContext in
            draw(rendererContext.cgContext)
        }
        return CIImage(image: uiImage)
    }
}
