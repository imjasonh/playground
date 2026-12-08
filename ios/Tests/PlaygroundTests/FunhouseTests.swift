import CoreImage
import XCTest
@testable import Playground

final class FunhouseTests: XCTestCase {
    func testFilterCatalogCompleteness() {
        let all = FunhouseFilter.allCases
        XCTAssertFalse(all.isEmpty)
        XCTAssertEqual(Set(all.map(\.id)).count, all.count, "Filter IDs must be unique")

        for category in FunhouseCategory.allCases {
            XCTAssertFalse(
                FunhouseFilter.filters(in: category).isEmpty,
                "Category \(category.title) should contain at least one filter"
            )
        }

        for filter in all {
            XCTAssertFalse(filter.title.isEmpty)
            XCTAssertFalse(filter.shortTitle.isEmpty)
            XCTAssertFalse(filter.symbolName.isEmpty)
        }
    }

    func testEveryFilterRendersValidImageWithZeroOneAndTwoFaces() {
        let engine = FunhouseFilterEngine(context: CIContext(options: [.useSoftwareRenderer: true]))
        let size = CGSize(width: 240, height: 180)
        let synthetic = makeCheckerboardImage(size: size)

        let face1 = FunhouseDetectedFace(
            boundingBox: CGRect(x: 30, y: 40, width: 70, height: 80),
            leftEyeCenter: CGPoint(x: 52, y: 92),
            rightEyeCenter: CGPoint(x: 78, y: 92),
            noseCenter: CGPoint(x: 65, y: 76),
            mouthCenter: CGPoint(x: 65, y: 58),
            rollRadians: 0.05
        )
        let face2 = FunhouseDetectedFace(
            boundingBox: CGRect(x: 135, y: 42, width: 72, height: 82),
            leftEyeCenter: CGPoint(x: 158, y: 95),
            rightEyeCenter: CGPoint(x: 184, y: 95),
            noseCenter: CGPoint(x: 171, y: 78),
            mouthCenter: CGPoint(x: 171, y: 60),
            rollRadians: -0.04
        )

        let normalPixels = pixelBytes(
            engine.apply(filter: .normal, to: synthetic, faces: [], phase: 0),
            context: engine.context,
            size: size
        )

        let faceCases: [[FunhouseDetectedFace]] = [[], [face1], [face1, face2]]
        for filter in FunhouseFilter.allCases {
            for faces in faceCases {
                let output = engine.apply(filter: filter, to: synthetic, faces: faces, phase: 1.25)
                XCTAssertEqual(
                    output.extent.size.width,
                    size.width,
                    accuracy: 0.5,
                    "Filter \(filter.id) changed width"
                )
                XCTAssertEqual(
                    output.extent.size.height,
                    size.height,
                    accuracy: 0.5,
                    "Filter \(filter.id) changed height"
                )
                let rendered = engine.renderUIImage(from: output)
                XCTAssertNotNil(rendered, "Filter \(filter.id) failed to render with \(faces.count) faces")

                if filter != .normal && faces.count >= filter.minimumFaces {
                    let pixels = pixelBytes(output, context: engine.context, size: size)
                    let diff = meanAbsoluteDiff(normalPixels, pixels)
                    let minimumDiff = filter == .bigEyes ? 0.25 : 1.0
                    XCTAssertGreaterThan(
                        diff,
                        minimumDiff,
                        "Filter \(filter.id) with \(faces.count) faces had no visible effect (MAD=\(diff))"
                    )
                }
            }
        }
    }

    func testFaceMapperNormalizedConversionAndSmoothing() {
        let imageSize = CGSize(width: 1000, height: 500)
        let normBox = CGRect(x: 0.2, y: 0.1, width: 0.4, height: 0.6)
        let pixelBox = FunhouseFaceMapper.pixelRect(fromNormalized: normBox, imageSize: imageSize)
        XCTAssertEqual(pixelBox.origin.x, 200, accuracy: 0.01)
        XCTAssertEqual(pixelBox.origin.y, 50, accuracy: 0.01)
        XCTAssertEqual(pixelBox.width, 400, accuracy: 0.01)
        XCTAssertEqual(pixelBox.height, 300, accuracy: 0.01)

        let centroid = FunhouseFaceMapper.centroid(
            ofNormalizedPoints: [CGPoint(x: 0.25, y: 0.5), CGPoint(x: 0.75, y: 0.5)],
            in: normBox,
            imageSize: imageSize
        )
        XCTAssertNotNil(centroid)
        XCTAssertEqual(centroid?.x ?? 0, 400, accuracy: 0.01)
        XCTAssertEqual(centroid?.y ?? 0, 200, accuracy: 0.01)

        let prev = FunhouseDetectedFace(
            boundingBox: CGRect(x: 100, y: 100, width: 100, height: 100),
            leftEyeCenter: CGPoint(x: 130, y: 160),
            rightEyeCenter: CGPoint(x: 170, y: 160),
            noseCenter: nil,
            mouthCenter: nil,
            rollRadians: 0
        )
        let curr = FunhouseDetectedFace(
            boundingBox: CGRect(x: 120, y: 100, width: 100, height: 100),
            leftEyeCenter: CGPoint(x: 150, y: 160),
            rightEyeCenter: CGPoint(x: 190, y: 160),
            noseCenter: nil,
            mouthCenter: nil,
            rollRadians: 0.2
        )
        let smoothed = FunhouseFaceMapper.smooth(previous: [prev], current: [curr], alpha: 0.5)
        XCTAssertEqual(smoothed.count, 1)
        XCTAssertEqual(smoothed[0].boundingBox.origin.x, 110, accuracy: 0.01)
        XCTAssertEqual(smoothed[0].rollRadians, 0.1, accuracy: 0.001)
    }

    func testWatchPayloadsRoundTrip() throws {
        let now = Date(timeIntervalSince1970: 1_700_000_000)
        let state = FunhouseWatchState(
            isActive: true,
            selectedFilterID: FunhouseFilter.googlyEyes.rawValue,
            countdownSeconds: 3,
            savedPhotoCount: 4,
            lastEventMessage: "Saved!",
            isExternalDisplayConnected: true,
            updatedAt: now
        )
        let stateData = try JSONEncoder().encode(state)
        let decodedState = try JSONDecoder().decode(FunhouseWatchState.self, from: stateData)
        XCTAssertEqual(decodedState, state)
        XCTAssertEqual(decodedState.selectedFilter, .googlyEyes)

        let cmd = FunhouseWatchCommand.selectFilter(.faceSwap, sentAt: now)
        let cmdData = try JSONEncoder().encode(cmd)
        let decodedCmd = try JSONDecoder().decode(FunhouseWatchCommand.self, from: cmdData)
        XCTAssertEqual(decodedCmd, cmd)
    }

    func testPlaygroundWatchModeRouting() {
        let t1 = Date(timeIntervalSince1970: 100)
        let t2 = Date(timeIntervalSince1970: 200)

        XCTAssertEqual(
            PlaygroundWatchMode.resolve(
                rideIsActive: false,
                rideStartedAt: t1,
                funhouseIsActive: false,
                funhouseUpdatedAt: t1
            ),
            .idle
        )
        XCTAssertEqual(
            PlaygroundWatchMode.resolve(
                rideIsActive: true,
                rideStartedAt: t1,
                funhouseIsActive: false,
                funhouseUpdatedAt: t2
            ),
            .rideMonitor
        )
        XCTAssertEqual(
            PlaygroundWatchMode.resolve(
                rideIsActive: false,
                rideStartedAt: t2,
                funhouseIsActive: true,
                funhouseUpdatedAt: t1
            ),
            .funhouse
        )
        XCTAssertEqual(
            PlaygroundWatchMode.resolve(
                rideIsActive: true,
                rideStartedAt: t1,
                funhouseIsActive: true,
                funhouseUpdatedAt: t2
            ),
            .funhouse
        )
        XCTAssertEqual(
            PlaygroundWatchMode.resolve(
                rideIsActive: true,
                rideStartedAt: t2,
                funhouseIsActive: true,
                funhouseUpdatedAt: t1
            ),
            .rideMonitor
        )
    }

    func testEyeLineAngleNeverFlipsUpsideDownForUnmirroredRearCamera() {
        // Rear camera: anatomical leftEye has larger X than rightEye.
        let rearFace = FunhouseDetectedFace(
            boundingBox: CGRect(x: 100, y: 100, width: 100, height: 120),
            leftEyeCenter: CGPoint(x: 170, y: 175),
            rightEyeCenter: CGPoint(x: 130, y: 170),
            noseCenter: nil,
            mouthCenter: nil,
            rollRadians: 0
        )
        let angle = rearFace.eyeLineAngle
        XCTAssertLessThan(abs(angle), .pi / 2, "eyeLineAngle must stay in [-pi/2, pi/2] even when leftEye.x > rightEye.x")
        XCTAssertEqual(angle, atan2(5, 40), accuracy: 0.001)
    }

    func testWatchCommandValidatorRejectsStaleAndOutOfOrderCommands() {
        var validator = FunhouseWatchCommandValidator(maxAgeSeconds: 15)
        let now = Date(timeIntervalSince1970: 1_000)

        let stale = FunhouseWatchCommand.capturePhoto(sentAt: now.addingTimeInterval(-30))
        XCTAssertFalse(validator.shouldAccept(stale, now: now))

        let fresh = FunhouseWatchCommand.selectFilter(.wavy, sentAt: now.addingTimeInterval(-2))
        XCTAssertTrue(validator.shouldAccept(fresh, now: now))

        let olderThanLast = FunhouseWatchCommand.capturePhoto(sentAt: now.addingTimeInterval(-5))
        XCTAssertFalse(validator.shouldAccept(olderThanLast, now: now))

        let newer = FunhouseWatchCommand.capturePhoto(sentAt: now)
        XCTAssertTrue(validator.shouldAccept(newer, now: now))
    }

    private func makeCheckerboardImage(size: CGSize) -> CIImage {
        let rect = CGRect(origin: .zero, size: size)
        if let filter = CIFilter(
            name: "CICheckerboardGenerator",
            parameters: [
                "inputColor0": CIColor(red: 0.9, green: 0.3, blue: 0.2),
                "inputColor1": CIColor(red: 0.1, green: 0.5, blue: 0.8),
                "inputWidth": 24,
            ]
        ),
        let output = filter.outputImage {
            return output.cropped(to: rect)
        }
        return CIImage(color: CIColor.blue).cropped(to: rect)
    }

    private func pixelBytes(_ image: CIImage, context: CIContext, size: CGSize) -> [UInt8] {
        let width = Int(size.width)
        let height = Int(size.height)
        var bytes = [UInt8](repeating: 0, count: width * height * 4)
        context.render(
            image,
            toBitmap: &bytes,
            rowBytes: width * 4,
            bounds: CGRect(origin: .zero, size: size),
            format: .RGBA8,
            colorSpace: CGColorSpaceCreateDeviceRGB()
        )
        return bytes
    }

    private func meanAbsoluteDiff(_ a: [UInt8], _ b: [UInt8]) -> Double {
        let count = min(a.count, b.count)
        guard count > 0 else { return 0 }
        var total = 0
        for i in 0..<count {
            total += abs(Int(a[i]) - Int(b[i]))
        }
        return Double(total) / Double(count)
    }
}
