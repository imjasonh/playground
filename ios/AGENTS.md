# Agent guide: ios (Playground)

This directory is the **one** iOS app in the repo. It is a TestFlight container
that hosts many **experiments** — the iOS analog of many browser apps under one
GitHub Pages site.

Read this before adding features. Root [`AGENTS.md`](../AGENTS.md) has repo-wide
rules; this file is the iOS-specific contract.

## Mental model

| Layer | Bundle ID | Re-bootstrap when adding? |
|-------|-----------|---------------------------|
| **Host app** (launcher + all experiments) | `io.github.imjasonh.playground` | **No** — bootstrap once for the app |
| **In-app experiment** (Ride Monitor, Follow the Hum, in-app T9 demo, …) | *same as host* | **No** |
| **Apple app extension** (Custom Keyboard, Widget, Watch, App Clip, …) | **separate** id (Apple rule) | **Yes, once** for that extension id |

So: Ride Monitor–style experiments stay on the host Bundle ID forever. A
**system Custom Keyboard** (and any other app extension) **does** need a second
Bundle ID — that is unavoidable on Apple’s platform. Do that rarely; when you
do, re-run **iOS signing bootstrap** once so match stores the new profile.

Today’s Apple extensions (each its own Bundle ID):

| Extension | Bundle ID |
|-----------|-----------|
| **T9 Multi-tap** (Custom Keyboard) | `io.github.imjasonh.playground.t9keyboard` |
| **Ride Monitor** Live Activity (WidgetKit) | `io.github.imjasonh.playground.ridemonitorwidget` |
| **Ride Monitor** Watch companion | `io.github.imjasonh.playground.watch` |

After adding or changing any of these targets, re-run **iOS signing bootstrap** once so match stores the new App Store profiles.

## Non-negotiables

- **One host app** at `ios/` — never another top-level iOS app directory.
- **One TestFlight / App Store Connect record** for the host Bundle ID.
- **Experiments** = folders under `Sources/Experiments/`, registered in
  `ExperimentCatalog` — they share the host Bundle ID.
- **Do not** invent a new Bundle ID per experiment.
- Prefer demonstrating platform ideas **in-app** when possible; use an
  extension only when the feature *is* an extension (e.g. you want a real
  system keyboard).
- Host **`CFBundleName`** and **`CFBundleDisplayName`** must both be unique
  on the App Store (`ITMS-90129`). Do not set either to `Playground`; that
  name is taken. The Xcode target can stay `Playground`.
- **Sheets / covers:** use `sheet(item:)` / `fullScreenCover(item:)` and put
  every value the presented UI needs on that item (enum associated values).
  Do not pair `isPresented` (or a bare enum case) with a second `@State`
  optional the body `if let`s — that race showed up blank on TestFlight.
- **Compiler warnings:** `project.yml` sets
  `SWIFT_TREAT_WARNINGS_AS_ERRORS` and `GCC_TREAT_WARNINGS_AS_ERRORS`. Fix
  the warning when you can. If an Apple type is not `Sendable`, add an
  explicit `@unchecked Sendable` conformance next to the hop and say why.
  Do not set `SWIFT_SUPPRESS_WARNINGS` on a target.

## Will my change need re-bootstrap?

| Change | Re-bootstrap? |
|--------|----------------|
| New experiment under `Sources/Experiments/` (like Ride Monitor) | **No** |
| Edit experiment / tests / docs | **No** |
| Info.plist privacy string or `UIBackgroundModes` | **No** |
| Normal `project.yml` settings / version bumps | **No** |
| On-device frameworks used from the host app (e.g. Foundation Models) | **No** |
| macOS CLI / `type: tool` target under `ios/` | **No** |
| **First time** adding/changing an **app extension** target (keyboard, widget, Watch, …) | **Yes** — new Bundle ID + match profile |
| New App ID **capability / entitlement** on an existing id (Push, HealthKit, App Attest, Sign in with Apple, …) | **Yes** — update App ID + refresh profile |
| Second top-level iOS app | **Forbidden** |

`signing_bootstrap` creates missing Bundle IDs via the App Store Connect API
(then `match`). It also enables HealthKit on the host and Ride Monitor Watch
App IDs when missing (needed for the Watch frontmost workout session), and
App Attest and Sign in with Apple on the host when missing (needed for the
App Attest experiment).
After the keyboard or any new extension is bootstrapped once, day-to-day
experiment work does not touch signing.

### PR requirement when bootstrap is needed

CI detects signing-bootstrap need automatically via
[`.github/scripts/ios-needs-bootstrap.sh`](../.github/scripts/ios-needs-bootstrap.sh)
(wired by `ios-bootstrap-label.yml`): Matchfile / `ios/**/*.entitlements`,
extension targets, and App ID capability hunks in `project.yml` / Fastfile.
A macOS tool target's `PRODUCT_BUNDLE_IDENTIFIER` alone does **not** qualify.
When the PR is labeled **`needs-ios-bootstrap`** and merges,
`ios-bootstrap-on-merge.yml` immediately re-runs `fastlane signing_bootstrap`
(usually finishing before the parallel `ios.yml` TestFlight build needs the
profiles). You usually do **not** need to run
[`ios-signing-bootstrap.yml`](../.github/workflows/ios-signing-bootstrap.yml)
by hand.

Still call out the need in the PR title or near the top of the PR body so
reviewers notice. PRs that do **not** need bootstrap should not claim they do.
You can also add the label manually to force a post-merge re-bootstrap if the
detector missed an edge case; remove it if a later push no longer needs one.
The manual workflow remains for greenfield setup and certificate recovery.


## Adding an experiment (happy path — no signing)

1. Create `Sources/Experiments/<YourExperiment>/` (one directory per experiment).
2. Put UI + logic there. Keep testable logic in plain types. Add accessibility
   identifiers for UI tests. When editing SwiftUI chrome, also apply
   [Apple HIG](../.cursor/skills/apple-hig/SKILL.md) (labels, hit targets,
   empty states, Dynamic Type).
3. Add `*Experiment.swift` with `static let experiment: Experiment` (stable
   unique `id`, title, summary, SF Symbol `icon`, destination).
4. Append it to `ExperimentCatalog.all` in `Sources/Experiment.swift`.
5. Add tests under `Tests/PlaygroundTests/` (UI smoke test optional).

No new XcodeGen targets. No Matchfile changes. No Developer Portal clicks.
Next push to `main` ships in the same Playground TestFlight build.

### Optional Info.plist keys

Privacy strings and background modes go in `project.yml` → Playground
`info.properties`. Not App ID capabilities → no re-signing.

## Adding an app extension (rare — keyboard is the example)

Apple requires a distinct Bundle ID for each extension. Checklist:

1. Add the extension target in `project.yml` (embed in Playground).
2. Choose Bundle ID under the host prefix, e.g.
   `io.github.imjasonh.playground.<extension>`.
3. List it in `fastlane/Matchfile` and `SIGNING_IDENTIFIERS` / `ensure_bundle_ids!`
   in `fastlane/Fastfile`.
4. Run **iOS signing bootstrap** once (creates Bundle ID + App Store profile in
   match).
5. Document the extension in `README.md` / this file.

Do **not** do this for ordinary experiments.

## Layout

```
ios/
├── AGENTS.md
├── README.md
├── project.yml              # host app + any extension targets
├── fastlane/                # match lists host + extension ids
├── Shared/T9/               # shared by in-app T9 demo + keyboard extension
├── Shared/RideMonitor/      # live snapshot + ActivityAttributes + sparkline view
├── Shared/Laya/             # typed-decision runtime for the Laya experiment
├── T9Keyboard/              # Custom Keyboard appex (own Bundle ID)
├── RideMonitorWidget/       # Ride Monitor Live Activity widget (own Bundle ID)
├── RideMonitorWatch/        # watchOS companion app (own Bundle ID)
├── Sources/
│   ├── Experiment.swift
│   └── Experiments/<Name>/  # in-app experiments (host Bundle ID)
└── Tests/
```

## Local / CI

```bash
cd ios
brew install xcodegen && bundle install
xcodegen generate
bundle exec fastlane test
```

CI: `.github/workflows/test.yml` tests the app, and `.github/workflows/ios.yml`
ships it to TestFlight from `main`. Setup:
[`docs/ios-testflight-setup.md`](../docs/ios-testflight-setup.md).

## Related skills

- UI design and accessibility: [`.cursor/skills/apple-hig/SKILL.md`](../.cursor/skills/apple-hig/SKILL.md)
- On-device Foundation Models chat, tools, `@Generable` types, or compaction: [`.cursor/skills/foundation-models-context/SKILL.md`](../.cursor/skills/foundation-models-context/SKILL.md)
