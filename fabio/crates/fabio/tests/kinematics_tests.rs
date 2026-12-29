//! Integration tests for reusable `FilamentPinHingeSpec` and declarative
//! `swept_clearance` / `swept_revolute_clearance` / `swept_prismatic_clearance`
//! kinematic motion verification in `fabio-verify`.

use fabio::prelude::*;

#[test]
fn filament_pin_hinge_enforces_teardrop_crown_wall_invariant() {
    let spec = FilamentPinHingeSpec::standard_175(60.mm(), 5);
    let wall_at_apex = spec.barrel_radius().as_mm_f64() - spec.teardrop_apex_mm();
    assert!(
        wall_at_apex >= spec.min_crown_wall.as_mm_f64(),
        "teardrop crown wall {wall_at_apex:.3} mm < min_crown_wall {:.3} mm",
        spec.min_crown_wall.as_mm_f64()
    );

    // Even with a thicker pin (2.85 mm filament) or stricter wall, barrel_radius scales up safely.
    let heavy = FilamentPinHingeSpec {
        pin_dia: 2.85.mm().dia(),
        min_crown_wall: 1.6.mm(),
        ..spec
    };
    let heavy_wall = heavy.barrel_radius().as_mm_f64() - heavy.teardrop_apex_mm();
    assert!(
        heavy_wall >= 1.6,
        "heavy pin teardrop crown wall {heavy_wall:.3} mm < 1.6 mm"
    );
}

#[test]
fn filament_pin_hinge_sweeps_360_degrees_collision_free() {
    let printer = fdm::default_04mm();
    let out = BuildOutput::eval(vec![], || {
        let spec = FilamentPinHingeSpec::standard_175(55.mm(), 5);
        let br = spec.barrel_radius().as_mm_f64();
        let gap = 0.60;
        let setback = br + gap;
        let leaf_t = 2.6;
        let leaf_w = 24.0;

        // Even leaf extends in -X; odd leaf extends in +X; both share pin axis (X=0, Z=br) along Y.
        let even_k = spec.even_knuckles(-1.0, (setback + 1.2).mm(), 0.mm(), leaf_t.mm());
        let leaf_a = cuboid(leaf_w.mm(), 55.mm(), leaf_t.mm()).translate(
            (-(setback + 0.5 * leaf_w)).mm(),
            27.5.mm(),
            (0.5 * leaf_t).mm(),
        );
        let half_a = Solid::union_all(&[even_k, leaf_a]).named("leaf_a");

        let odd_k = spec.odd_knuckles(1.0, (setback + 1.2).mm(), 0.mm(), leaf_t.mm());
        let leaf_b = cuboid(leaf_w.mm(), 55.mm(), leaf_t.mm()).translate(
            (setback + 0.5 * leaf_w).mm(),
            27.5.mm(),
            (0.5 * leaf_t).mm(),
        );
        let half_b = Solid::union_all(&[odd_k, leaf_b]).named("leaf_b");

        let asm = Assembly::new()
            .add_solid(half_a, RigidTransform::IDENTITY)
            .add_solid(half_b, RigidTransform::IDENTITY);

        // Sweep leaf_b from 0° to -180° around +Y (folding completely flat) — clears cleanly!
        check!(
            half_a,
            [
                watertight(),
                swept_revolute_clearance(
                    half_b,
                    [0.0, 0.0, br],
                    [0.0, 1.0, 0.0],
                    0.0,
                    -180.0,
                    18,
                    0.25.mm(),
                ),
            ]
        );
        check!(half_b, [watertight()]);

        BuildOutput::new(asm, Plate::new())
    });

    let rep = verify_build(&out, &printer);
    assert!(rep.passed, "180° filament hinge failed: {:?}", rep.outcomes);
    let swept = rep
        .outcomes
        .iter()
        .find(|o| o.check_name == "swept_clearance")
        .expect("swept_clearance outcome");
    assert!(
        swept.margin >= 0.15,
        "expected >= 0.40 mm clearance (margin >= 0.15), got {:?}",
        swept
    );
}

#[test]
fn colliding_hinge_fails_with_collision_angle() {
    let printer = fdm::default_04mm();

    let build_with_range = |end_deg: f64| {
        BuildOutput::eval(vec![], || {
            // Fixed stop block sits at (+12, 0, +12); arm starts horizontal along +X (Z=0)
            // and rotates upward around the Y axis through the origin, hitting the block near 45°.
            let stop = cuboid(6.mm(), 20.mm(), 6.mm())
                .translate(12.mm(), 0.mm(), 12.mm())
                .named("stop_block");
            let arm = cuboid(18.mm(), 10.mm(), 3.mm())
                .translate(11.mm(), 0.mm(), 0.mm())
                .named("swing_arm");

            let asm = Assembly::new()
                .add_solid(stop, RigidTransform::IDENTITY)
                .add_solid(arm, RigidTransform::IDENTITY);

            // Rotating around -Y lifts +X into +Z.
            check!(
                stop,
                [swept_revolute_clearance(
                    arm,
                    [0.0, 0.0, 0.0],
                    [0.0, -1.0, 0.0],
                    0.0,
                    end_deg,
                    18,
                    0.25.mm(),
                )]
            );
            BuildOutput::new(asm, Plate::new())
        })
    };

    // Up to 20° stays well below the stop block -> PASS.
    let clear_rep = verify_build(&build_with_range(20.0), &printer);
    assert!(
        clear_rep.passed,
        "expected clear up to 20°: {:?}",
        clear_rep.outcomes
    );

    // Sweeping to 90° slams through the stop block around 45° -> FAIL.
    let collide_rep = verify_build(&build_with_range(90.0), &printer);
    assert!(
        !collide_rep.passed,
        "expected collision when sweeping to 90°"
    );
    let swept = collide_rep
        .outcomes
        .iter()
        .find(|o| o.check_name == "swept_clearance")
        .expect("swept_clearance outcome");
    assert!(swept.is_fail());
    assert!(
        swept.message.contains("collide"),
        "expected collision diagnostic, got: {}",
        swept.message
    );
}

#[test]
fn prismatic_slide_clear_and_blocked() {
    let printer = fdm::default_04mm();

    let build_slide = |stroke_mm: f64| {
        BuildOutput::eval(vec![], || {
            // U-channel rail along Y with a backstop wall at Y = +40 mm
            let wall_l = cuboid(4.mm(), 50.mm(), 12.mm()).translate((-12).mm(), 15.mm(), 6.mm());
            let wall_r = cuboid(4.mm(), 50.mm(), 12.mm()).translate(12.mm(), 15.mm(), 6.mm());
            let backstop = cuboid(28.mm(), 4.mm(), 12.mm()).translate(0.mm(), 42.mm(), 6.mm());
            let rail = Solid::union_all(&[wall_l, wall_r, backstop]).named("rail");

            // Slider block (width 18 mm -> 1.0 mm per-side clearance in 20 mm channel), Y ∈ [-10, +10]
            let slider = cuboid(18.mm(), 20.mm(), 10.mm())
                .translate(0.mm(), 0.mm(), 6.mm())
                .named("slider");

            let asm = Assembly::new()
                .add_solid(rail, RigidTransform::IDENTITY)
                .add_solid(slider, RigidTransform::IDENTITY);

            check!(
                rail,
                [swept_prismatic_clearance(
                    slider,
                    [0.0, 1.0, 0.0],
                    0.0,
                    stroke_mm,
                    16,
                    0.5.mm(),
                )]
            );
            BuildOutput::new(asm, Plate::new())
        })
    };

    // 28 mm stroke stops at Y = 38 mm (2 mm before the Y = 40 mm backstop) -> PASS.
    let ok = verify_build(&build_slide(28.0), &printer);
    assert!(
        ok.passed,
        "expected 28 mm stroke to pass: {:?}",
        ok.outcomes
    );

    // 35 mm stroke crashes through the Y = 40 mm backstop -> FAIL.
    let hit = verify_build(&build_slide(35.0), &printer);
    assert!(
        !hit.passed,
        "expected 35 mm stroke to collide with backstop"
    );
}

#[test]
fn coupled_dual_pin_motion_passes_when_clear() {
    let printer = fdm::default_04mm();
    let out = BuildOutput::eval(vec![], || {
        // Two leaves pivoted at X = -8 and X = +8 rotating outward simultaneously by +/-180° (360° total)
        let left = cuboid(3.mm(), 20.mm(), 30.mm())
            .translate((-8).mm(), 14.mm(), 15.mm())
            .named("left_leaf");
        let right = cuboid(3.mm(), 20.mm(), 30.mm())
            .translate(8.mm(), 14.mm(), 15.mm())
            .named("right_leaf");

        let asm = Assembly::new()
            .add_solid(left, RigidTransform::IDENTITY)
            .add_solid(right, RigidTransform::IDENTITY);

        let left_motion = JointMotion::Revolute {
            origin_mm: [-8.0, 0.0, 0.0],
            axis: [0.0, 0.0, 1.0],
            start_deg: 0.0,
            end_deg: 180.0,
        };
        let right_motion = JointMotion::Revolute {
            origin_mm: [8.0, 0.0, 0.0],
            axis: [0.0, 0.0, 1.0],
            start_deg: 0.0,
            end_deg: -180.0,
        };
        check!(
            left,
            [swept_clearance(
                right,
                Some(left_motion),
                Some(right_motion),
                24,
                1.0.mm(),
            )]
        );
        BuildOutput::new(asm, Plate::new())
    });

    let rep = verify_build(&out, &printer);
    assert!(
        rep.passed,
        "coupled dual-pin sweep failed: {:?}",
        rep.outcomes
    );
}

#[test]
fn pip_roller_bearing_print_in_place_and_rotates_cleanly() {
    let printer = fdm::default_04mm();
    let out = BuildOutput::eval(vec![], || {
        let b = pip_roller_bearing(&PipBearingSpec::standard());
        let mut plate = Plate::new()
            .place(b.inner_race, Placement::Exact(RigidTransform::IDENTITY))
            .place(b.outer_race, Placement::Exact(RigidTransform::IDENTITY));
        let mut asm = Assembly::new()
            .add_solid(b.inner_race, RigidTransform::IDENTITY)
            .add_solid(b.outer_race, RigidTransform::IDENTITY);

        for &r in &b.rollers {
            plate = plate.place(r, Placement::Exact(RigidTransform::IDENTITY));
            asm = asm.add_solid(r, RigidTransform::IDENTITY);
        }

        // Verify zero fusing on bed, <= 46° overhangs, no floating shells, and 360° inner race rotation!
        check!(
            b.inner_race,
            [
                watertight(),
                no_floating_shells(),
                max_overhang(46.deg()),
                min_clearance(b.outer_race, 1.0.mm()),
                min_clearance(b.rollers[0], 0.25.mm()),
                swept_revolute_clearance(
                    b.rollers[0],
                    [0.0, 0.0, 0.0],
                    [0.0, 0.0, 1.0],
                    0.0,
                    360.0,
                    18,
                    0.25.mm(),
                ),
            ]
        );
        check!(
            b.outer_race,
            [
                watertight(),
                max_overhang(46.deg()),
                min_clearance(b.rollers[0], 0.25.mm()),
            ]
        );
        check!(
            b.rollers[0],
            [
                watertight(),
                max_overhang(46.deg()),
                min_clearance(b.rollers[1], 0.25.mm()),
            ]
        );

        BuildOutput::new(asm, plate)
    });

    let rep = verify_build(&out, &printer);
    assert!(
        rep.passed,
        "PIP roller bearing failed: {:?}",
        rep.outcomes
            .iter()
            .filter(|o| o.is_fail())
            .collect::<Vec<_>>()
    );
}

#[test]
fn dovetail_slide_print_in_place_strokes_and_hits_stop() {
    let printer = fdm::default_04mm();

    let build = |extra_stroke_mm: f64| {
        BuildOutput::eval(vec![], || {
            let s = dovetail_slide(&DovetailSlideSpec::standard());
            let stroke_mm = s.stroke.as_mm_f64() + extra_stroke_mm;

            let plate = Plate::new()
                .place(s.rail, Placement::Exact(RigidTransform::IDENTITY))
                .place(s.carriage, Placement::Exact(RigidTransform::IDENTITY));
            let asm = Assembly::new()
                .add_solid(s.rail, RigidTransform::IDENTITY)
                .add_solid(s.carriage, RigidTransform::IDENTITY);

            check!(
                s.rail,
                [
                    watertight(),
                    no_floating_shells(),
                    min_clearance(s.carriage, 0.25.mm()),
                    swept_prismatic_clearance(
                        s.carriage,
                        [0.0, 1.0, 0.0],
                        0.0,
                        stroke_mm,
                        16,
                        0.25.mm(),
                    ),
                ]
            );
            check!(s.carriage, [watertight()]);
            BuildOutput::new(asm, plate)
        })
    };

    // Full usable stroke clears cleanly!
    let ok = verify_build(&build(0.0), &printer);
    assert!(
        ok.passed,
        "dovetail slide stroke failed: {:?}",
        ok.outcomes
            .iter()
            .filter(|o| o.is_fail())
            .collect::<Vec<_>>()
    );

    // Driving +6 mm past stroke hits the solid end-stop!
    let hit = verify_build(&build(6.0), &printer);
    assert!(
        !hit.passed,
        "expected dovetail carriage to collide with end-stop when over-stroked"
    );
}

#[test]
fn bayonet_lock_insert_twist_and_pull_lock() {
    let printer = fdm::default_04mm();

    // Stage 1 + Stage 2: axial insertion along -Z AND twist-to-lock around +Z both CLEAR!
    let unlock_and_twist = BuildOutput::eval(vec![], || {
        let b = bayonet_lock(&BayonetLockSpec::standard());
        let stroke = b.insert_stroke.as_mm_f64();
        let twist = b.twist_angle.as_deg_f64();

        let asm = Assembly::new()
            .add_solid(b.collar, RigidTransform::IDENTITY)
            .add_solid(b.plug_inserted, RigidTransform::IDENTITY);

        check!(
            b.collar,
            [
                watertight(),
                swept_prismatic_clearance(
                    b.plug_inserted,
                    [0.0, 0.0, 1.0],
                    0.0,
                    stroke,
                    12,
                    0.20.mm(),
                ),
                swept_revolute_clearance(
                    b.plug_inserted,
                    [0.0, 0.0, 0.0],
                    [0.0, 0.0, 1.0],
                    0.0,
                    twist,
                    12,
                    0.20.mm(),
                ),
            ]
        );
        check!(b.plug_inserted, [watertight()]);
        BuildOutput::new(asm, Plate::new())
    });
    let rep = verify_build(&unlock_and_twist, &printer);
    assert!(
        rep.passed,
        "bayonet insert/twist failed: {:?}",
        rep.outcomes
            .iter()
            .filter(|o| o.is_fail())
            .collect::<Vec<_>>()
    );

    // Stage 3: once twisted into the locked pocket, pulling straight up (+Z) MUST collide!
    let locked_pull = BuildOutput::eval(vec![], || {
        let b = bayonet_lock(&BayonetLockSpec::standard());
        let plug_locked = b
            .plug_inserted
            .rotate(0.deg(), 0.deg(), b.twist_angle)
            .named("bayonet_plug_locked");
        let asm = Assembly::new()
            .add_solid(b.collar, RigidTransform::IDENTITY)
            .add_solid(plug_locked, RigidTransform::IDENTITY);

        check!(
            b.collar,
            [swept_prismatic_clearance(
                plug_locked,
                [0.0, 0.0, 1.0],
                0.0,
                b.insert_stroke.as_mm_f64(),
                12,
                0.20.mm(),
            )]
        );
        BuildOutput::new(asm, Plate::new())
    });
    let locked_rep = verify_build(&locked_pull, &printer);
    assert!(
        !locked_rep.passed,
        "expected locked bayonet plug to resist axial pull-out"
    );
}

#[test]
fn pip_ratchet_print_in_place_and_rotates() {
    let printer = fdm::default_04mm();
    let out = BuildOutput::eval(vec![], || {
        let r = pip_ratchet(&RatchetSpec::standard());
        let plate = Plate::new()
            .place(r.wheel, Placement::Exact(RigidTransform::IDENTITY))
            .place(r.housing, Placement::Exact(RigidTransform::IDENTITY));
        let asm = Assembly::new()
            .add_solid(r.wheel, RigidTransform::IDENTITY)
            .add_solid(r.housing, RigidTransform::IDENTITY);

        check!(
            r.housing,
            [
                watertight(),
                no_floating_shells(),
                min_wall_thickness(1.0.mm()),
                min_clearance(r.wheel, 0.30.mm()),
                swept_revolute_clearance(
                    r.wheel,
                    [0.0, 0.0, 0.0],
                    [0.0, 0.0, 1.0],
                    0.0,
                    360.0,
                    24,
                    0.25.mm(),
                ),
            ]
        );
        check!(r.wheel, [watertight()]);
        BuildOutput::new(asm, plate)
    });

    let rep = verify_build(&out, &printer);
    assert!(
        rep.passed,
        "PIP ratchet failed: {:?}",
        rep.outcomes
            .iter()
            .filter(|o| o.is_fail())
            .collect::<Vec<_>>()
    );
}

// ============================================================================
// Exhaustive DST Parametric Size Sweeps (fail-fast across small -> large sizes)
// ============================================================================

fn assert_dst_passes(name: &str, dst: &DstReport) {
    if let Some(fail) = &dst.first_failure {
        let fails: Vec<String> = fail
            .report
            .outcomes
            .iter()
            .filter(|o| o.is_fail())
            .map(|o| format!("{}: {}", o.check_name, o.message))
            .collect();
        panic!(
            "{name} DST FAILED on choices {:?} ({}):\n  {}",
            fail.choices,
            fail.labels.join(", "),
            fails.join("\n  ")
        );
    }
    assert!(dst.passed, "{name} DST failed");
    assert_eq!(dst.mode, DstMode::Exhaustive, "{name} should be Exhaustive");
}

#[test]
fn dst_sweep_filament_pin_hinge_sizes() {
    use fabio::rand;
    let printer = fdm::default_04mm();
    let dst = verify_procedural(
        || {
            random_part("dst_filament_hinge", || {
                let len = rand::choose("length_mm", &[32.0, 60.0, 120.0]);
                let segs = rand::choose("segments", &[3usize, 5, 9]);
                let pin_d = rand::choose("pin_dia_mm", &[1.75, 2.85]);
                let leaf_t = rand::choose("leaf_t_mm", &[2.0, 2.6]);

                let spec = FilamentPinHingeSpec {
                    pin_dia: pin_d.mm().dia(),
                    ..FilamentPinHingeSpec::standard_175(len.mm(), segs)
                };
                let br = spec.barrel_radius().as_mm_f64();
                let setback = br + 0.60;
                let leaf_w = 20.0;

                let even_k = spec.even_knuckles(-1.0, (setback + 1.2).mm(), 0.mm(), leaf_t.mm());
                let leaf_a = cuboid(leaf_w.mm(), len.mm(), leaf_t.mm()).translate(
                    (-(setback + 0.5 * leaf_w)).mm(),
                    (0.5 * len).mm(),
                    (0.5 * leaf_t).mm(),
                );
                let half_a = Solid::union_all(&[even_k, leaf_a]).named("leaf_a");

                let odd_k = spec.odd_knuckles(1.0, (setback + 1.2).mm(), 0.mm(), leaf_t.mm());
                let leaf_b = cuboid(leaf_w.mm(), len.mm(), leaf_t.mm()).translate(
                    (setback + 0.5 * leaf_w).mm(),
                    (0.5 * len).mm(),
                    (0.5 * leaf_t).mm(),
                );
                let half_b = Solid::union_all(&[odd_k, leaf_b]).named("leaf_b");

                let plate = Plate::new()
                    .place(half_a, Placement::Exact(RigidTransform::IDENTITY))
                    .place(half_b, Placement::Exact(RigidTransform::IDENTITY));
                let asm = Assembly::new()
                    .add_solid(half_a, RigidTransform::IDENTITY)
                    .add_solid(half_b, RigidTransform::IDENTITY);

                check!(
                    half_a,
                    [
                        watertight(),
                        no_floating_shells(),
                        fits_bed(),
                        min_clearance(half_b, 0.25.mm()),
                        swept_revolute_clearance(
                            half_b,
                            [0.0, 0.0, br],
                            [0.0, 1.0, 0.0],
                            0.0,
                            -180.0,
                            12,
                            0.25.mm(),
                        ),
                    ]
                );
                check!(half_b, [watertight()]);
                BuildOutput::new(asm, plate)
            })
        },
        &printer,
        500,
        false,
    );
    assert_dst_passes("filament_pin_hinge", &dst);
    assert_eq!(dst.states_verified, 36);
}

#[test]
fn dst_sweep_pip_roller_bearing_sizes() {
    use fabio::rand;
    let printer = fdm::default_04mm();
    let dst = verify_procedural(
        || {
            random_part("dst_pip_bearing", || {
                // Pair valid (outer_dia, inner_dia) ratios from compact 32 mm to large 68 mm bearings
                let (od, id) = rand::choose(
                    "od_id",
                    &[(32.0, 10.0), (44.0, 16.0), (56.0, 22.0), (68.0, 28.0)],
                );
                let h = rand::choose("height_mm", &[8.0, 12.0, 18.0]);
                let rollers = rand::choose("rollers", &[7usize, 10, 14]);

                let spec = PipBearingSpec {
                    outer_dia: od.mm().dia(),
                    inner_dia: id.mm().dia(),
                    height: h.mm(),
                    rollers,
                    clearance: 0.35.mm(),
                };
                let b = pip_roller_bearing(&spec);
                let mut plate = Plate::new()
                    .place(b.inner_race, Placement::Exact(RigidTransform::IDENTITY))
                    .place(b.outer_race, Placement::Exact(RigidTransform::IDENTITY));
                let mut asm = Assembly::new()
                    .add_solid(b.inner_race, RigidTransform::IDENTITY)
                    .add_solid(b.outer_race, RigidTransform::IDENTITY);
                for &r in &b.rollers {
                    plate = plate.place(r, Placement::Exact(RigidTransform::IDENTITY));
                    asm = asm.add_solid(r, RigidTransform::IDENTITY);
                }

                check!(
                    b.inner_race,
                    [
                        watertight(),
                        no_floating_shells(),
                        max_overhang(46.deg()),
                        min_clearance(b.rollers[0], 0.25.mm()),
                        swept_revolute_clearance(
                            b.rollers[0],
                            [0.0, 0.0, 0.0],
                            [0.0, 0.0, 1.0],
                            0.0,
                            360.0,
                            12,
                            0.25.mm(),
                        ),
                    ]
                );
                check!(
                    b.outer_race,
                    [
                        watertight(),
                        max_overhang(46.deg()),
                        min_clearance(b.rollers[0], 0.25.mm()),
                    ]
                );
                check!(
                    b.rollers[0],
                    [
                        watertight(),
                        max_overhang(46.deg()),
                        min_clearance(b.rollers[1], 0.25.mm()),
                    ]
                );
                BuildOutput::new(asm, plate)
            })
        },
        &printer,
        500,
        false,
    );
    assert_dst_passes("pip_roller_bearing", &dst);
    assert_eq!(dst.states_verified, 36);
}

#[test]
fn dst_sweep_dovetail_slide_sizes() {
    use fabio::rand;
    let printer = fdm::default_04mm();
    let dst = verify_procedural(
        || {
            random_part("dst_dovetail_slide", || {
                let r_len = rand::choose("rail_len_mm", &[45.0, 80.0, 120.0]);
                let w = rand::choose("rail_w_mm", &[10.0, 14.0, 20.0]);
                let h = rand::choose("rail_h_mm", &[5.5, 7.5, 11.0]);
                let end_stop = rand::bool("end_stop");

                let spec = DovetailSlideSpec {
                    rail_length: r_len.mm(),
                    carriage_length: (r_len * 0.32).mm(),
                    rail_width: w.mm(),
                    rail_height: h.mm(),
                    carriage_wall: 2.8.mm(),
                    clearance: 0.35.mm(),
                    end_stop,
                };
                let s = dovetail_slide(&spec);
                let plate = Plate::new()
                    .place(s.rail, Placement::Exact(RigidTransform::IDENTITY))
                    .place(s.carriage, Placement::Exact(RigidTransform::IDENTITY));
                let asm = Assembly::new()
                    .add_solid(s.rail, RigidTransform::IDENTITY)
                    .add_solid(s.carriage, RigidTransform::IDENTITY);

                check!(
                    s.rail,
                    [
                        watertight(),
                        no_floating_shells(),
                        fits_bed(),
                        min_clearance(s.carriage, 0.25.mm()),
                        swept_prismatic_clearance(
                            s.carriage,
                            [0.0, 1.0, 0.0],
                            0.0,
                            s.stroke.as_mm_f64(),
                            12,
                            0.25.mm(),
                        ),
                    ]
                );
                check!(s.carriage, [watertight()]);
                BuildOutput::new(asm, plate)
            })
        },
        &printer,
        500,
        false,
    );
    assert_dst_passes("dovetail_slide", &dst);
    assert_eq!(dst.states_verified, 54);
}

#[test]
fn dst_sweep_bayonet_lock_sizes() {
    use fabio::rand;
    let printer = fdm::default_04mm();
    let dst = verify_procedural(
        || {
            random_part("dst_bayonet_lock", || {
                let od = rand::choose("outer_dia_mm", &[30.0, 42.0, 60.0]);
                let h = rand::choose("height_mm", &[16.0, 22.0, 30.0]);
                let lugs = rand::choose("lugs", &[2usize, 3, 4]);
                let twist = rand::choose("twist_deg", &[30.0, 45.0, 60.0]);

                let spec = BayonetLockSpec {
                    outer_dia: od.mm().dia(),
                    wall: 3.2.mm(),
                    height: h.mm(),
                    lugs,
                    twist_angle: twist.deg(),
                    clearance: 0.35.mm(),
                };
                let b = bayonet_lock(&spec);
                let asm = Assembly::new()
                    .add_solid(b.collar, RigidTransform::IDENTITY)
                    .add_solid(b.plug_inserted, RigidTransform::IDENTITY);

                check!(
                    b.collar,
                    [
                        watertight(),
                        swept_prismatic_clearance(
                            b.plug_inserted,
                            [0.0, 0.0, 1.0],
                            0.0,
                            b.insert_stroke.as_mm_f64(),
                            10,
                            0.20.mm(),
                        ),
                        swept_revolute_clearance(
                            b.plug_inserted,
                            [0.0, 0.0, 0.0],
                            [0.0, 0.0, 1.0],
                            0.0,
                            b.twist_angle.as_deg_f64(),
                            10,
                            0.20.mm(),
                        ),
                    ]
                );
                check!(b.plug_inserted, [watertight()]);
                BuildOutput::new(asm, Plate::new())
            })
        },
        &printer,
        500,
        false,
    );
    assert_dst_passes("bayonet_lock", &dst);
    assert_eq!(dst.states_verified, 81);
}

#[test]
fn dst_sweep_pip_ratchet_sizes() {
    use fabio::rand;
    let printer = fdm::default_04mm();
    let dst = verify_procedural(
        || {
            random_part("dst_pip_ratchet", || {
                let od = rand::choose("outer_dia_mm", &[36.0, 48.0, 68.0]);
                let teeth = rand::choose("teeth", &[10usize, 16, 24]);
                let h = rand::choose("height_mm", &[5.0, 8.0, 14.0]);
                let pawl_t = rand::choose("pawl_t_mm", &[1.2, 1.6]);

                let spec = RatchetSpec {
                    outer_dia: od.mm().dia(),
                    teeth,
                    height: h.mm(),
                    pawl_thickness: pawl_t.mm(),
                    clearance: 0.40.mm(),
                };
                let r = pip_ratchet(&spec);
                let plate = Plate::new()
                    .place(r.wheel, Placement::Exact(RigidTransform::IDENTITY))
                    .place(r.housing, Placement::Exact(RigidTransform::IDENTITY));
                let asm = Assembly::new()
                    .add_solid(r.wheel, RigidTransform::IDENTITY)
                    .add_solid(r.housing, RigidTransform::IDENTITY);

                check!(
                    r.housing,
                    [
                        watertight(),
                        no_floating_shells(),
                        min_wall_thickness(1.0.mm()),
                        min_clearance(r.wheel, 0.30.mm()),
                        swept_revolute_clearance(
                            r.wheel,
                            [0.0, 0.0, 0.0],
                            [0.0, 0.0, 1.0],
                            0.0,
                            360.0,
                            18,
                            0.25.mm(),
                        ),
                    ]
                );
                check!(r.wheel, [watertight()]);
                BuildOutput::new(asm, plate)
            })
        },
        &printer,
        500,
        false,
    );
    assert_dst_passes("pip_ratchet", &dst);
    assert_eq!(dst.states_verified, 54);
}

#[test]
fn dst_fails_fast_when_clearance_invariant_broken() {
    use fabio::rand;
    let printer = fdm::default_04mm();
    // Sweep a dovetail slide where one clearance choice (0.10 mm) is too tight for the 0.25 mm invariant.
    let dst = verify_procedural(
        || {
            random_part("dst_fail_fast_slide", || {
                let clr = rand::choose("clearance_mm", &[0.35, 0.30, 0.10]);
                let s = dovetail_slide(&DovetailSlideSpec {
                    clearance: clr.mm(),
                    ..DovetailSlideSpec::standard()
                });
                let asm = Assembly::new()
                    .add_solid(s.rail, RigidTransform::IDENTITY)
                    .add_solid(s.carriage, RigidTransform::IDENTITY);
                check!(s.rail, [min_clearance(s.carriage, 0.25.mm())]);
                BuildOutput::new(asm, Plate::new())
            })
        },
        &printer,
        100,
        false,
    );
    assert!(
        !dst.passed,
        "DST must fail fast when clearance drops below 0.25 mm"
    );
    let fail = dst.first_failure.expect("expected first_failure record");
    assert_eq!(fail.choices, vec![2], "expected failure on 0.10 mm choice");
}
