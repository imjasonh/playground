import Foundation

/// Top-level grouping for Funhouse filters shown in the phone picker.
enum FunhouseCategory: String, CaseIterable, Identifiable, Codable, Sendable, Hashable {
    case warps
    case faces
    case styles

    var id: String { rawValue }

    var title: String {
        switch self {
        case .warps: return "Warps"
        case .faces: return "Faces"
        case .styles: return "Styles"
        }
    }

    var symbolName: String {
        switch self {
        case .warps: return "wand.and.rays"
        case .faces: return "face.smiling"
        case .styles: return "paintpalette"
        }
    }
}

/// Every distortion, face-tracked effect, and stylized filter in Funhouse.
/// Shared between iOS and watchOS so both targets stay in lockstep.
enum FunhouseFilter: String, CaseIterable, Identifiable, Codable, Sendable, Hashable {
    case normal
    // Classic funhouse mirror warps
    case wavy
    case tallSkinny
    case wideSquish
    case bulge
    case swirl
    case kaleidoscope
    // Face-tracked distortions (on-device Vision landmarks)
    case bigEyes
    case giantHead
    case tinyFace
    case googlyEyes
    case faceSwap
    // Stylized & playful overlays
    case thermal
    case comic
    case pixelate
    case partyProps

    var id: String { rawValue }

    var category: FunhouseCategory {
        switch self {
        case .normal, .wavy, .tallSkinny, .wideSquish, .bulge, .swirl, .kaleidoscope:
            return .warps
        case .bigEyes, .giantHead, .tinyFace, .googlyEyes, .faceSwap:
            return .faces
        case .thermal, .comic, .pixelate, .partyProps:
            return .styles
        }
    }

    var title: String {
        switch self {
        case .normal: return "Normal"
        case .wavy: return "Wavy Mirror"
        case .tallSkinny: return "Tall & Skinny"
        case .wideSquish: return "Wide & Squish"
        case .bulge: return "Big Bulge"
        case .swirl: return "Twirl"
        case .kaleidoscope: return "Kaleidoscope"
        case .bigEyes: return "Big Eyes"
        case .giantHead: return "Giant Head"
        case .tinyFace: return "Tiny Face"
        case .googlyEyes: return "Googly Eyes"
        case .faceSwap: return "Face Swap"
        case .thermal: return "Thermal"
        case .comic: return "Comic Book"
        case .pixelate: return "8-Bit Pixel"
        case .partyProps: return "Party Props"
        }
    }

    /// Compact label for Apple Watch and tight pills.
    var shortTitle: String {
        switch self {
        case .normal: return "Normal"
        case .wavy: return "Wavy"
        case .tallSkinny: return "Tall"
        case .wideSquish: return "Squish"
        case .bulge: return "Bulge"
        case .swirl: return "Twirl"
        case .kaleidoscope: return "Kaleido"
        case .bigEyes: return "Big Eyes"
        case .giantHead: return "Big Head"
        case .tinyFace: return "Tiny Face"
        case .googlyEyes: return "Googly"
        case .faceSwap: return "Face Swap"
        case .thermal: return "Thermal"
        case .comic: return "Comic"
        case .pixelate: return "8-Bit"
        case .partyProps: return "Party"
        }
    }

    var symbolName: String {
        switch self {
        case .normal: return "camera"
        case .wavy: return "water.waves"
        case .tallSkinny: return "arrow.up.and.down"
        case .wideSquish: return "arrow.left.and.right"
        case .bulge: return "circle.circle"
        case .swirl: return "hurricane"
        case .kaleidoscope: return "snowflake"
        case .bigEyes: return "eyes"
        case .giantHead: return "face.smiling.inverse"
        case .tinyFace: return "person.crop.circle.dashed"
        case .googlyEyes: return "eyeglasses"
        case .faceSwap: return "person.2.wave.2"
        case .thermal: return "flame.fill"
        case .comic: return "sparkles.rectangle.stack"
        case .pixelate: return "square.grid.3x3.fill"
        case .partyProps: return "party.popper"
        }
    }

    /// True when the filter uses on-device Vision face detection.
    var requiresFaceDetection: Bool {
        switch self {
        case .bigEyes, .giantHead, .tinyFace, .googlyEyes, .faceSwap, .partyProps:
            return true
        case .normal, .wavy, .tallSkinny, .wideSquish, .bulge, .swirl, .kaleidoscope,
             .thermal, .comic, .pixelate:
            return false
        }
    }

    /// Minimum faces needed for full effect (2 for Face Swap, 1 for other face filters).
    var minimumFaces: Int {
        switch self {
        case .faceSwap: return 2
        default: return requiresFaceDetection ? 1 : 0
        }
    }

    static func filters(in category: FunhouseCategory) -> [FunhouseFilter] {
        allCases.filter { $0.category == category }
    }
}
