pub mod cert;
pub mod export_lean;
pub mod geom;
pub mod marks;
pub mod part1;
pub mod poly;
pub mod pq_solver;
pub mod solver;
pub mod verify;

#[cfg(test)]
mod tests {
    use crate::cert::{Certificate, CoreCert, LeafReason, Part2Cert, Part3Cert, ProofNode};
    use crate::geom::{default_angle_bins, AngleMask, GeomTable, K128, K256, Q128, Q256};
    use crate::marks::{
        compute_canonical_orbits, default_marks_for_n, default_n42_marks, discover_symmetries,
        marks_45_for_side, parse_side_to_half_ticks, N42_HALF_BOARD, N42_UNIT,
    };
    use crate::part1::{find_own_radius_and_prove_part1, prove_part1, verify_part1};
    use crate::poly::Poly;
    use crate::solver::{mine_all_orbits, solve_core, PrecomputedMarks};
    use crate::verify::verify_certificate;

    /// Simple deterministic LCG for reproducible geometry fuzzing.
    struct Rng(u64);
    impl Rng {
        fn next_u64(&mut self) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            self.0
        }
        fn range(&mut self, lo: i32, hi: i32) -> i32 {
            let span = (hi - lo + 1) as u64;
            lo + (self.next_u64() % span) as i32
        }
    }

    #[test]
    fn test_angle_mask_k256_ops() {
        assert!(AngleMask::EMPTY.is_empty());
        assert_eq!(AngleMask::EMPTY.count_ones(), 0);
        assert_eq!(AngleMask::EMPTY.first_bit(), None);
        assert_eq!(AngleMask::EMPTY.last_bit(), None);

        for t in [0usize, 1, 63, 64, 65, 127, 128, 129, 191, 192, 255, 256] {
            let m = AngleMask::mask_below(t);
            assert_eq!(m.count_ones() as usize, t);
            if t == 0 {
                assert!(m.is_empty());
            } else {
                assert_eq!(m.first_bit(), Some(0));
                assert_eq!(m.last_bit(), Some(t - 1));
            }
            for b in 0..256 {
                assert_eq!(m.contains(b), b < t);
            }
        }

        let mut m = AngleMask::EMPTY;
        let bits = [0usize, 5, 63, 64, 127, 128, 131, 192, 255];
        for &b in &bits {
            m.set(b);
        }
        assert_eq!(m.count_ones() as usize, bits.len());
        assert_eq!(m.first_bit(), Some(0));
        assert_eq!(m.last_bit(), Some(255));
        for (i, &b) in bits.iter().enumerate() {
            assert_eq!(m.nth_set_bit(i as u32), Some(b));
        }
        assert_eq!(m.nth_set_bit(bits.len() as u32), None);

        let cut = AngleMask::mask_below(128);
        let lo = m & cut;
        let hi = m.and_not(cut);
        assert_eq!(lo.count_ones(), 5);
        assert_eq!(hi.count_ones(), 4);
        assert_eq!(lo.last_bit(), Some(127));
        assert_eq!(hi.first_bit(), Some(128));
        assert_eq!(lo | hi, m);

        m.clear(128);
        assert!(!m.contains(128));
        assert_eq!(m.count_ones() as usize, bits.len() - 1);
    }

    #[test]
    fn test_poly_clip_and_reduce_soundness() {
        let mut rng = Rng(0x1234_5678_9ABC_DEF0);

        for _ in 0..200 {
            let mut pts = Vec::new();
            for _ in 0..48 {
                pts.push([rng.range(-500_000, 500_000), rng.range(-500_000, 500_000)]);
            }
            let poly = Poly::from_points(&pts);
            assert!((poly.len as usize) <= crate::poly::MAX_VERTS && poly.len >= 1);
            for &[x, y] in &pts {
                assert!(
                    poly.contains_rational(x as i128, y as i128, 1),
                    "reduced poly lost input point ({x}, {y})"
                );
            }
        }

        for _ in 0..100 {
            let x0 = rng.range(-200_000, -10_000);
            let x1 = rng.range(10_000, 200_000);
            let y0 = rng.range(-200_000, -10_000);
            let y1 = rng.range(10_000, 200_000);
            let base = Poly::from_box(x0, x1, y0, y1);

            let a1 = rng.range(-5000, 5000) as i64;
            let b1 = rng.range(-5000, 5000) as i64;
            let c1 = rng.range(-500_000, 500_000) as i128 * 1000;
            let a2 = rng.range(-5000, 5000) as i64;
            let b2 = rng.range(-5000, 5000) as i64;
            let c2 = rng.range(-500_000, 500_000) as i128 * 1000;

            let single = base.clip_halfplane(a1, b1, c1, true);
            let union = base.clip_union(&[(a1, b1, c1), (a2, b2, c2)]);

            for _ in 0..200 {
                let px = rng.range(x0, x1);
                let py = rng.range(y0, y1);
                let in1 = (px as i128) * (a1 as i128) + (py as i128) * (b1 as i128) >= c1;
                let in2 = (px as i128) * (a2 as i128) + (py as i128) * (b2 as i128) >= c2;
                if in1 {
                    assert!(
                        single.contains_rational(px as i128, py as i128, 1),
                        "clip_halfplane lost valid point ({px}, {py})"
                    );
                }
                if in1 || in2 {
                    assert!(
                        union.contains_rational(px as i128, py as i128, 1),
                        "clip_union lost valid point ({px}, {py})"
                    );
                }
            }
        }
    }

    fn check_geom_soundness_for_k(k_bins: usize, q_den: i64, stride_override: Option<usize>) {
        let spec = default_angle_bins(k_bins, q_den);
        let r_own = 1_976_000;
        let geom = GeomTable::build_with_anchor_stride(
            &spec,
            N42_UNIT,
            N42_HALF_BOARD,
            r_own,
            stride_override,
        )
        .unwrap();

        let u = N42_UNIT as f64;
        let r = r_own as f64;
        let k = geom.k;

        for b in 0..k {
            let th0 = 2.0 * (spec.grid[b] as f64 / spec.q as f64).atan();
            let th1 = 2.0 * (spec.grid[b + 1] as f64 / spec.q as f64).atan();
            let dth = th1 - th0;

            for step in 0..=4 {
                let th = th0 + (step as f64) * dth / 4.0;
                let c = th.cos();
                let s = th.sin();

                assert!((geom.wall_off[b] as f64) <= 0.5 * u * (c + s) + 1e-6);
                assert!((geom.own_reach[b] as f64) >= r * (c + s) - 1e-6);

                for j in (0..4 * k).step_by(if k > 128 { 13 } else { 7 }) {
                    let rx = geom.ray_x[j] as f64;
                    let ry = geom.ray_y[j] as f64;
                    let rl = geom.ray_l[j] as f64;
                    let jm = j % k;
                    assert_eq!(geom.half_width[b][j], geom.half_width_quad_flat[b * k + jm]);
                    if jm == b || jm == (b + 1) % k {
                        let bound = 0.5 * u * rl * (0.5 * dth).cos();
                        let tol = 1e-4 + 1e-12 * bound.abs();
                        assert!(
                            (geom.half_width[b][j] as f64) <= bound + tol,
                            "incident W[{b}][{j}]={} > bound={bound} (diff={}) for K={k}",
                            geom.half_width[b][j],
                            (geom.half_width[b][j] as f64) - bound
                        );
                    } else {
                        let exact =
                            0.5 * u * ((rx * c + ry * s).abs() + (-rx * s + ry * c).abs());
                        let tol = 1e-4 + 1e-12 * exact.abs();
                        assert!(
                            (geom.half_width[b][j] as f64) <= exact + tol,
                            "non-incident W[{b}][{j}]={} > exact={exact} (diff={}) for K={k}",
                            geom.half_width[b][j],
                            (geom.half_width[b][j] as f64) - exact
                        );
                    }
                }

                let x_out = 0.5 * u * (c + s);
                for delta_i in [0i64, 500_000, 1_500_000, 1_990_000, 2_100_000, 2_800_000] {
                    let delta = delta_i as f64;
                    let true_chord = if delta >= x_out - 1e-9 {
                        0.0
                    } else if c * s < 1e-12 {
                        u
                    } else {
                        (u / c.max(s)).min((x_out - delta) / (c * s))
                    };
                    let lb = geom.chord_lb(b, delta_i) as f64;
                    assert!(
                        lb <= true_chord + 1e-4,
                        "K={k} chord_lb({b}, {delta_i}) = {lb} > true {true_chord} at th={th}"
                    );
                }
            }

            for slack in [0i64, 1_000_000, 3_500_000, 4_200_000, 6_000_000] {
                if let Some(df) = geom.forbidden_slab_radius(b, slack) {
                    assert!(
                        geom.chord_lb(b, df) > slack,
                        "K={k} forbidden_slab_radius({b}, {slack})={df} did not guarantee chord > slack"
                    );
                }
            }
        }
    }

    #[test]
    fn test_geom_half_width_and_chord_soundness() {
        check_geom_soundness_for_k(K128, Q128, None);
    }

    #[test]
    fn test_geom_k256_half_width_and_chord_soundness() {
        check_geom_soundness_for_k(K256, Q256, Some(8));
        check_geom_soundness_for_k(K256, Q256, Some(4));
    }

    fn check_sat_separation_for_k(k_bins: usize, q_den: i64) {
        let spec = default_angle_bins(k_bins, q_den);
        let geom = GeomTable::build(&spec, N42_UNIT, N42_HALF_BOARD, 1_976_000).unwrap();
        let u = N42_UNIT as f64;
        let k = geom.k;

        let find_bin = |th: f64| -> usize {
            let t = (th * 0.5).tan();
            for b in 0..k {
                let t0 = spec.grid[b] as f64 / spec.q as f64;
                let t1 = spec.grid[b + 1] as f64 / spec.q as f64;
                if t >= t0 - 1e-12 && t <= t1 + 1e-12 {
                    return b;
                }
            }
            k - 1
        };

        for i in 0..25 {
            let th1 = (i as f64 + 0.37) * std::f64::consts::FRAC_PI_2 / 25.0;
            let b1 = find_bin(th1);
            let e1 = (th1.cos(), th1.sin());
            let e1p = (-th1.sin(), th1.cos());

            for j in 0..20 {
                let th2 = (j as f64 + 0.61) * std::f64::consts::FRAC_PI_2 / 20.0;
                let b2 = find_bin(th2);
                let e2 = (th2.cos(), th2.sin());
                let e2p = (-th2.sin(), th2.cos());

                let h2_along_e1 = 0.5
                    * u
                    * ((e1.0 * e2.0 + e1.1 * e2.1).abs() + (e1.0 * e2p.0 + e1.1 * e2p.1).abs());
                let normal_dist = 0.5 * u + h2_along_e1;
                let slide = ((j as f64) - 9.5) * 0.12 * u;
                let dx = normal_dist * e1.0 + slide * e1p.0;
                let dy = normal_dist * e1.1 + slide * e1p.1;

                let mut rays = Vec::new();
                rays.extend_from_slice(&geom.incident_rays(b1));
                rays.extend_from_slice(&geom.incident_rays(b2));
                let ok = rays.iter().any(|&r| {
                    let lhs = dx * (geom.ray_x[r] as f64) + dy * (geom.ray_y[r] as f64);
                    let rhs = (geom.half_width[b1][r] + geom.half_width[b2][r]) as f64;
                    lhs >= rhs - 1e-3
                });
                assert!(
                    ok,
                    "K={k} SAT separation failed for valid touching pair th1={th1}, th2={th2}, slide={slide}"
                );
            }
        }
    }

    #[test]
    fn test_sat_separation_soundness_valid_touching_squares() {
        check_sat_separation_for_k(K128, Q128);
    }

    #[test]
    fn test_sat_separation_soundness_k256_valid_touching_squares() {
        check_sat_separation_for_k(K256, Q256);
    }

    #[test]
    fn test_marks_n42_symmetry_and_orbits() {
        let marks = default_n42_marks();
        assert_eq!(marks.len(), 45);
        for &[x, y] in &marks {
            assert!(x.abs() <= N42_HALF_BOARD && y.abs() <= N42_HALF_BOARD);
        }
        let syms = discover_symmetries(&marks);
        assert_eq!(syms.len(), 4, "expected V4 symmetry group of order 4");
        let (total, orbits) = compute_canonical_orbits(45, 3, &syms);
        assert_eq!(total, 14_190);
        assert_eq!(orbits.len(), 3_611);
    }

    #[test]
    fn test_mark_templates_and_side_parser() {
        assert_eq!(parse_side_to_half_ticks("69/10", N42_UNIT).unwrap(), 13_800_000);
        assert_eq!(parse_side_to_half_ticks("139/20", N42_UNIT).unwrap(), 13_900_000);
        assert_eq!(parse_side_to_half_ticks("6.955", N42_UNIT).unwrap(), 13_910_000);
        assert_eq!(parse_side_to_half_ticks("6.965", N42_UNIT).unwrap(), 13_930_000);
        assert_eq!(parse_side_to_half_ticks("6.970", N42_UNIT).unwrap(), 13_940_000);

        for (n, side, expected_m, min_sym) in [
            (26usize, "5.59", 30usize, 2usize),
            (28, "5.80", 33, 2),
            (29, "5.90", 33, 2),
            (30, "5.95", 33, 2),
            (37, "6.55", 42, 2),
            (39, "6.66", 42, 2),
            (42, "6.955", 45, 4),
        ] {
            let half = parse_side_to_half_ticks(side, N42_UNIT).unwrap();
            let marks = default_marks_for_n(n, N42_UNIT, half).unwrap();
            assert_eq!(marks.len(), expected_m, "mark count mismatch for n={n}");
            for &[x, y] in &marks {
                assert!(x.abs() <= half && y.abs() <= half);
            }
            let syms = discover_symmetries(&marks);
            assert!(syms.len() >= min_sym, "expected symmetry >= {min_sym} for n={n}");
        }
    }

    #[test]
    fn test_part1_n42_strip_cover() {
        let marks = default_n42_marks();
        let own_radius = 1_976_000;
        let p1 = prove_part1(&marks, N42_UNIT, N42_HALF_BOARD, own_radius, 8192)
            .expect("Part 1 strip cover should succeed for n=42, L=6.90");
        let slices = verify_part1(&marks, N42_UNIT, N42_HALF_BOARD, own_radius, &p1)
            .expect("Part 1 verification should pass");
        assert!(!p1.intervals.is_empty());
        assert!(slices >= p1.intervals.len());
    }

    fn run_small_unsat_n2_l1_98(k_bins: usize, q_den: i64) {
        let unit = 4_000_000i64;
        let half_board = 3_960_000i64; // L = 1.98
        let own_radius = 1_600_000i64;
        let marks = vec![
            [-1_000_000, -1_000_000],
            [1_000_000, -1_000_000],
            [-1_000_000, 1_000_000],
            [1_000_000, 1_000_000],
        ];
        let p1 = prove_part1(&marks, unit, half_board, own_radius, 1024).unwrap();
        let syms = discover_symmetries(&marks);
        assert_eq!(syms.len(), 8);
        let (num_subsets, orbits) = compute_canonical_orbits(4, 2, &syms);
        assert_eq!(num_subsets, 6);
        assert_eq!(orbits.len(), 2);

        let angle_bins = default_angle_bins(k_bins, q_den);
        let geom = GeomTable::build(&angle_bins, unit, half_board, own_radius).unwrap();
        let cores = mine_all_orbits(&marks, 2, &geom, &syms, &orbits)
            .expect("n=2, L=1.98 must be proven UNSAT");

        let cert = Certificate {
            version: 1,
            n: 2,
            unit,
            half_board,
            own_radius,
            marks,
            angle_bins,
            part1: p1,
            part2: Part2Cert {
                symmetries: syms,
                num_subsets,
                num_orbits: orbits.len(),
            },
            part3: Part3Cert { cores },
        };
        let rep = verify_certificate(&cert).expect("independent verifier must accept n=2, L=1.98");
        assert_eq!(rep.part2_subsets, 6);
    }

    #[test]
    fn test_small_unsat_n2_l1_98() {
        run_small_unsat_n2_l1_98(K128, Q128);
    }

    #[test]
    fn test_small_unsat_k256_n2_l1_98() {
        run_small_unsat_n2_l1_98(K256, Q256);
    }

    fn run_negative_valid_packing_n4_l2_01(k_bins: usize, q_den: i64) {
        let unit = 4_000_000i64;
        let half_board = 4_020_000i64; // L = 2.01 (feasible!)
        let own_radius = 1_800_000i64;
        let marks = vec![
            [-1_020_000, -1_020_000],
            [1_020_000, -1_020_000],
            [-1_020_000, 1_020_000],
            [1_020_000, 1_020_000],
        ];
        let p1 = prove_part1(&marks, unit, half_board, own_radius, 1024).unwrap();
        let syms = discover_symmetries(&marks);
        let angle_bins = default_angle_bins(k_bins, q_den);
        let geom = GeomTable::build(&angle_bins, unit, half_board, own_radius).unwrap();
        let pre = PrecomputedMarks::build(&marks, &geom);

        let res = solve_core(&[0, 1, 2, 3], &pre, &geom, 200, 10);
        assert!(
            res.is_none(),
            "SOUNDNESS BUG (K={k_bins}): solver falsely refuted valid packing n=4, L=2.01!"
        );

        let mk_cert = |tree: ProofNode| Certificate {
            version: 1,
            n: 4,
            unit,
            half_board,
            own_radius,
            marks: marks.clone(),
            angle_bins: angle_bins.clone(),
            part1: p1.clone(),
            part2: Part2Cert {
                symmetries: syms.clone(),
                num_subsets: 1,
                num_orbits: 1,
            },
            part3: Part3Cert {
                cores: vec![CoreCert {
                    id: 0,
                    marks: vec![0, 1, 2, 3],
                    tree,
                }],
            },
        };

        assert!(
            verify_certificate(&mk_cert(ProofNode::Leaf {
                reason: LeafReason::EmptyDomain { sq: 0 },
            }))
            .is_err(),
            "verifier (K={k_bins}) must reject forged EmptyDomain!"
        );
        assert!(
            verify_certificate(&mk_cert(ProofNode::Leaf {
                reason: LeafReason::LineCutV { c: 0 },
            }))
            .is_err(),
            "verifier (K={k_bins}) must reject forged LineCutV!"
        );
        assert!(
            verify_certificate(&mk_cert(ProofNode::Leaf {
                reason: LeafReason::LineCutH { c: 0 },
            }))
            .is_err(),
            "verifier (K={k_bins}) must reject forged LineCutH!"
        );
        // Forged bin split at b = K/2 (exercises upper u128 word when K = 256!)
        assert!(
            verify_certificate(&mk_cert(ProofNode::Branch {
                sq: 0,
                kind: 0,
                thresh: (k_bins / 2) as i64,
                left: Box::new(ProofNode::Leaf {
                    reason: LeafReason::EmptyDomain { sq: 0 },
                }),
                right: Box::new(ProofNode::Leaf {
                    reason: LeafReason::EmptyDomain { sq: 0 },
                }),
            }))
            .is_err(),
            "verifier (K={k_bins}) must reject forged bin-split Branch!"
        );
    }

    #[test]
    fn test_negative_rejects_valid_packing_n4_l2_01() {
        run_negative_valid_packing_n4_l2_01(32, 1000);
    }

    #[test]
    fn test_negative_rejects_valid_packing_k256_n4_l2_01() {
        run_negative_valid_packing_n4_l2_01(K256, Q256);
    }

    #[test]
    fn test_negative_rejects_1200x_scaled_forged_leaf() {
        // Regression test for silent `i32` wraparound in `init_mark_c1_c2_c4_raw` when a
        // certificate scales `unit`, `half_board`, `own_radius`, and `marks` by `S = 1200`
        // (`own_radius > i32::MAX`) and replaces Part 3 with a forged depth-0 EmptyDomain leaf.
        // Uses `n = 3`, `4` symmetric marks at `L = 2.01` (feasible!) so Parts 1 & 2 both PASS
        // (`C(4, 1) = 4` subsets, `1` D4 orbit) and Part 3 MUST reject on the safe-range cap!
        let s = 1200i64;
        let base_unit = 4_000_000i64;
        let base_half = 4_020_000i64; // L = 2.01 (feasible even for 4 squares, hence for n = 3!)
        let base_rad = 1_800_000i64;
        let base_marks = vec![
            [-1_020_000i64, -1_020_000],
            [1_020_000, -1_020_000],
            [-1_020_000, 1_020_000],
            [1_020_000, 1_020_000],
        ];
        // Prove Part 1 at base scale (purely scale-invariant in BigRational!) and scale its
        // slice u-bounds by `s` so Parts 1 & 2 pass and Part 3 must fail closed on the cap.
        let mut p1 = prove_part1(&base_marks, base_unit, base_half, base_rad, 1024).unwrap();
        for iv in &mut p1.intervals {
            for sl in &mut iv.slices {
                sl.u_lo *= s;
                sl.u_hi *= s;
            }
        }
        let syms = discover_symmetries(&base_marks);
        let (num_subsets, orbits) = compute_canonical_orbits(4, 1, &syms);
        assert_eq!(num_subsets, 4);
        assert_eq!(orbits.len(), 1);

        let unit = base_unit * s; // 4.8e9 > i32::MAX
        let half_board = base_half * s;
        let own_radius = base_rad * s; // 2.16e9 > i32::MAX
        let marks: Vec<[i64; 2]> = base_marks.iter().map(|&[x, y]| [x * s, y * s]).collect();

        for (k_bins, q_den) in [(K128, Q128), (K256, Q256)] {
            let angle_bins = default_angle_bins(k_bins, q_den);
            let forged_core = CoreCert {
                id: 0,
                marks: vec![1, 2, 3],
                tree: ProofNode::Leaf {
                    reason: LeafReason::EmptyDomain { sq: 0 },
                },
            };
            let cert = Certificate {
                version: 1,
                n: 3,
                unit,
                half_board,
                own_radius,
                marks: marks.clone(),
                angle_bins: angle_bins.clone(),
                part1: p1.clone(),
                part2: Part2Cert {
                    symmetries: syms.clone(),
                    num_subsets,
                    num_orbits: orbits.len(),
                },
                part3: Part3Cert {
                    cores: vec![forged_core.clone()],
                },
            };
            let err_cert = verify_certificate(&cert).expect_err(&format!(
                "verifier (K={k_bins}) MUST reject 1200x-scaled forged-leaf certificate!"
            ));
            assert!(
                err_cert.contains("out of safe range"),
                "expected Part 3 safe-range rejection (after Parts 1 & 2 pass), got: {err_cert}"
            );
            let err_core = crate::verify::verify_single_core(
                &forged_core,
                &marks,
                &angle_bins,
                unit,
                half_board,
                own_radius,
            )
            .expect_err(&format!(
                "verify_single_core (K={k_bins}) MUST reject 1200x-scaled coordinates!"
            ));
            assert!(
                err_core.contains("out of safe range"),
                "expected safe-range rejection, got: {err_core}"
            );
        }
    }

    #[test]
    fn test_n42_single_core_solve_and_verify() {
        let marks = default_n42_marks();
        let spec = default_angle_bins(K128, Q128);
        let r_own = 1_972_000;
        let geom = GeomTable::build(&spec, N42_UNIT, N42_HALF_BOARD, r_own).unwrap();
        let pre = PrecomputedMarks::build(&marks, &geom);

        let core_marks: Vec<usize> = (3..45).collect();
        let tree = crate::solver::solve_core_portfolio(&core_marks, &pre, &geom)
            .expect("n=42, L=6.90 sample core (holes 0,1,2) must be proven UNSAT");
        let core = CoreCert {
            id: 0,
            marks: core_marks,
            tree,
        };
        let (leaves, _depth) = crate::verify::verify_single_core(
            &core,
            &marks,
            &spec,
            N42_UNIT,
            N42_HALF_BOARD,
            r_own,
        )
        .expect("independent raw-ray verifier must accept n=42, L=6.90 sample core");
        assert!(leaves >= 1);
    }

    #[test]
    fn test_n42_695_k256_single_core_solve_and_verify() {
        let t0 = std::time::Instant::now();
        let half = parse_side_to_half_ticks("139/20", N42_UNIT).unwrap();
        let marks = marks_45_for_side(N42_UNIT, half);
        let (r_own, p1) = find_own_radius_and_prove_part1(&marks, N42_UNIT, half, 8192)
            .expect("Part 1 cover must succeed for n=42, L=6.95");
        let t_p1 = t0.elapsed().as_secs_f64();
        assert!(verify_part1(&marks, N42_UNIT, half, r_own, &p1).is_ok());
        eprintln!(
            "[n42_695] Part 1: R={r_own}, qT={}, intervals={}, {:.2}s",
            p1.qt,
            p1.intervals.len(),
            t_p1
        );

        let t1 = std::time::Instant::now();
        let spec = default_angle_bins(K256, Q256);
        let geom = GeomTable::build(&spec, N42_UNIT, half, r_own).unwrap();
        let pre = PrecomputedMarks::build(&marks, &geom);
        eprintln!("[n42_695] Geom+Precomp: {:.2}s", t1.elapsed().as_secs_f64());

        let t2 = std::time::Instant::now();
        let core_marks: Vec<usize> = (3..45).collect();
        let (stage, tree) =
            crate::solver::solve_core_portfolio_with_stage(&core_marks, &pre, &geom, 4)
                .expect("n=42, L=6.95, K=256 sample core (holes 0,1,2) must be proven UNSAT");
        eprintln!(
            "[n42_695] Solve: stage={stage}, leaves={}, depth={}, {:.2}s",
            tree.count_leaves(),
            tree.max_depth(),
            t2.elapsed().as_secs_f64()
        );
        let core = CoreCert {
            id: 0,
            marks: core_marks,
            tree,
        };
        let t3 = std::time::Instant::now();
        let (leaves, _depth) =
            crate::verify::verify_single_core(&core, &marks, &spec, N42_UNIT, half, r_own)
                .expect("independent raw-ray K=256 verifier must accept n=42, L=6.95 sample core");
        eprintln!(
            "[n42_695] Verify: leaves={leaves}, {:.2}s",
            t3.elapsed().as_secs_f64()
        );
        assert!(leaves >= 1);
    }
}
