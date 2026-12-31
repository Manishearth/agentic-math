pub mod cert;
pub mod export_lean;
pub mod geom;
pub mod marks;
pub mod part1;
pub mod poly;
pub mod solver;
pub mod verify;

#[cfg(test)]
mod tests {
    use crate::cert::{Certificate, CoreCert, LeafReason, Part2Cert, Part3Cert, ProofNode};
    use crate::geom::{default_angle_bins, GeomTable, DEFAULT_K, DEFAULT_Q};
    use crate::marks::{
        compute_canonical_orbits, default_n42_marks, discover_symmetries, N42_HALF_BOARD, N42_UNIT,
    };
    use crate::part1::{prove_part1, verify_part1};
    use crate::poly::Poly;
    use crate::solver::{mine_all_orbits, solve_core, PrecomputedMarks};
    use crate::verify::verify_certificate;

    /// Simple deterministic LCG for reproducible geometry fuzzing.
    struct Rng(u64);
    impl Rng {
        fn next_u64(&mut self) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            self.0
        }
        fn range(&mut self, lo: i32, hi: i32) -> i32 {
            let span = (hi - lo + 1) as u64;
            lo + (self.next_u64() % span) as i32
        }
    }

    #[test]
    fn test_poly_clip_and_reduce_soundness() {
        let mut rng = Rng(0x1234_5678_9ABC_DEF0);

        // 1. Test vertex reduction from large point clouds down to <= MAX_VERTS vertices preserves containment.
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

        // 2. Test halfplane clip & union clip preserve every interior/boundary sample point satisfying constraints.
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

    #[test]
    fn test_geom_half_width_and_chord_soundness() {
        let spec = default_angle_bins(DEFAULT_K, DEFAULT_Q);
        let r_own = 1_976_000;
        let geom = GeomTable::build(&spec, N42_UNIT, N42_HALF_BOARD, r_own).unwrap();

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

                // Wall offset <= (U/2)*(cos + sin)
                assert!((geom.wall_off[b] as f64) <= 0.5 * u * (c + s) + 1e-6);
                // Own reach >= R*(cos + sin)
                assert!((geom.own_reach[b] as f64) >= r * (c + s) - 1e-6);

                // Check sampled rays
                for j in (0..4 * k).step_by(7) {
                    let rx = geom.ray_x[j] as f64;
                    let ry = geom.ray_y[j] as f64;
                    let rl = geom.ray_l[j] as f64;
                    let jm = j % k;
                    if jm == b || jm == (b + 1) % k {
                        let bound = 0.5 * u * rl * (0.5 * dth).cos();
                        assert!(
                            (geom.half_width[b][j] as f64) <= bound + 1e-4,
                            "incident W[{b}][{j}] too large"
                        );
                    } else {
                        let exact = 0.5 * u * ((rx * c + ry * s).abs() + (-rx * s + ry * c).abs());
                        assert!(
                            (geom.half_width[b][j] as f64) <= exact + 1e-4,
                            "non-incident W[{b}][{j}] too large"
                        );
                    }
                }

                // Check chord lower bound against true open chord length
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
                        "chord_lb({b}, {delta_i}) = {lb} > true {true_chord} at th={th}"
                    );
                }
            }

            // Check forbidden_slab_radius inverse property
            for slack in [0i64, 1_000_000, 3_500_000, 4_200_000, 6_000_000] {
                if let Some(df) = geom.forbidden_slab_radius(b, slack) {
                    assert!(
                        geom.chord_lb(b, df) > slack,
                        "forbidden_slab_radius({b}, {slack})={df} did not guarantee chord > slack"
                    );
                }
            }
        }
    }

    #[test]
    fn test_sat_separation_soundness_valid_touching_squares() {
        let spec = default_angle_bins(DEFAULT_K, DEFAULT_Q);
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

        // Test 500 pairs of valid non-overlapping touching squares at non-grid angles!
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

                // Place square 2 touching square 1 along normal e1, slid transversely by slide * U
                let h2_along_e1 = 0.5 * u * ((e1.0 * e2.0 + e1.1 * e2.1).abs()
                    + (e1.0 * e2p.0 + e1.1 * e2p.1).abs());
                let normal_dist = 0.5 * u + h2_along_e1;
                let slide = ((j as f64) - 9.5) * 0.12 * u;
                let dx = normal_dist * e1.0 + slide * e1p.0;
                let dy = normal_dist * e1.1 + slide * e1p.1;

                // At least one ray in J(b1, b2) MUST satisfy (p2 - p1) · r_j >= W[b1][j] + W[b2][j]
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
                    "SAT separation failed for valid touching pair th1={th1}, th2={th2}, slide={slide}"
                );
            }
        }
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
    fn test_part1_n42_strip_cover() {
        let marks = default_n42_marks();
        let own_radius = 1_976_000; // 0.494 * U < 0.5 * U
        let p1 = prove_part1(&marks, N42_UNIT, N42_HALF_BOARD, own_radius, 8192)
            .expect("Part 1 strip cover should succeed for n=42, L=6.90");
        let slices = verify_part1(&marks, N42_UNIT, N42_HALF_BOARD, own_radius, &p1)
            .expect("Part 1 verification should pass");
        assert!(!p1.intervals.is_empty());
        assert!(slices >= p1.intervals.len());
    }

    #[test]
    fn test_small_unsat_n2_l1_98() {
        // Prove s(2) >= 1.98: 2 unit squares cannot fit in [-0.99, 0.99]^2.
        // With K = 128, dtheta ~ 0.0123 < 0.02 margin, so both adjacent and diagonal pairs are UNSAT!
        let unit = 4_000_000i64;
        let half_board = 3_960_000i64; // L = 1.98
        let own_radius = 1_600_000i64; // 0.40 U < 0.5 U
        let marks = vec![
            [-1_000_000, -1_000_000],
            [1_000_000, -1_000_000],
            [-1_000_000, 1_000_000],
            [1_000_000, 1_000_000],
        ];
        let p1 = prove_part1(&marks, unit, half_board, own_radius, 1024).unwrap();
        let syms = discover_symmetries(&marks);
        assert_eq!(syms.len(), 8); // Full D4!
        let (num_subsets, orbits) = compute_canonical_orbits(4, 2, &syms);
        assert_eq!(num_subsets, 6);
        assert_eq!(orbits.len(), 2);

        let angle_bins = default_angle_bins(DEFAULT_K, DEFAULT_Q);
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
    fn test_negative_rejects_valid_packing_n4_l2_01() {
        // n = 4, L = 2.01 HAS a valid packing: 4 unit squares at (±0.5025, ±0.5025) with theta = 0!
        // Marks at (±0.255, ±0.255) are owned by the 4 squares with d_inf = 0.2475 < R = 0.45.
        let unit = 4_000_000i64;
        let half_board = 4_020_000i64; // L = 2.01
        let own_radius = 1_800_000i64; // 0.45 U < 0.5 U
        let marks = vec![
            [-1_020_000, -1_020_000],
            [1_020_000, -1_020_000],
            [-1_020_000, 1_020_000],
            [1_020_000, 1_020_000],
        ];
        let p1 = prove_part1(&marks, unit, half_board, own_radius, 1024).unwrap();
        let syms = discover_symmetries(&marks);
        let angle_bins = default_angle_bins(32, 1000);
        let geom = GeomTable::build(&angle_bins, unit, half_board, own_radius).unwrap();
        let pre = PrecomputedMarks::build(&marks, &geom);

        // Solver MUST NOT falsely refute the feasible 4-square packing!
        let res = solve_core(&[0, 1, 2, 3], &pre, &geom, 200, 10);
        assert!(
            res.is_none(),
            "SOUNDNESS BUG: solver falsely refuted valid packing n=4, L=2.01!"
        );

        // Independent verifier MUST reject a forged certificate claiming EmptyDomain or LineCut!
        let forged = Certificate {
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
                    tree: ProofNode::Leaf {
                        reason: LeafReason::EmptyDomain { sq: 0 },
                    },
                }],
            },
        };
        assert!(
            verify_certificate(&forged).is_err(),
            "verifier must reject forged EmptyDomain on valid packing!"
        );

        let forged_cut = Certificate {
            version: 1,
            n: 4,
            unit,
            half_board,
            own_radius,
            marks,
            angle_bins,
            part1: p1,
            part2: Part2Cert {
                symmetries: syms,
                num_subsets: 1,
                num_orbits: 1,
            },
            part3: Part3Cert {
                cores: vec![CoreCert {
                    id: 0,
                    marks: vec![0, 1, 2, 3],
                    tree: ProofNode::Leaf {
                        reason: LeafReason::LineCutV { c: 0 },
                    },
                }],
            },
        };
        assert!(
            verify_certificate(&forged_cut).is_err(),
            "verifier must reject forged LineCutV on valid packing!"
        );
    }

    #[test]
    fn test_n42_single_core_solve_and_verify() {
        let marks = default_n42_marks();
        let spec = default_angle_bins(DEFAULT_K, DEFAULT_Q);
        let r_own = 1_972_000;
        let geom = GeomTable::build(&spec, N42_UNIT, N42_HALF_BOARD, r_own).unwrap();
        let pre = PrecomputedMarks::build(&marks, &geom);

        let core_marks: Vec<usize> = (3..45).collect();
        let tree = crate::solver::solve_core_portfolio(&core_marks, &pre, &geom)
            .expect("n=42 sample core (holes 0,1,2) must be proven UNSAT");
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
        .expect("independent raw-ray verifier must accept n=42 sample core");
        assert!(leaves >= 1);
    }
}
