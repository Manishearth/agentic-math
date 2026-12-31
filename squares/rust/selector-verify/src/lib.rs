//! Zero-trust exact verifier for `#1485` directional-selector square-packing lower bounds.
//!
//! Architecture:
//! - [`witness`]: clean JSON schema and exact `BigRational` structural + total-mass checks.
//! - [`fixed`]: pure `i128` fixed-point arithmetic (`SCALE = 2^40`) with sound floor/ceil rounding.
//! - [`geometry`]: `D_4` symmetry group, 14-ray tables, exact cone interpolation, and compiled witness.
//! - [`verify`]: parallel 5-slab 3D adaptive 8-corner concave B&B verifier (including Step 6 charts).

pub mod fixed;
pub mod geometry;
pub mod verify;
pub mod witness;

use geometry::CompiledWitness;
use verify::{verify_coverage, VerificationReport, VerifyConfig};
use witness::{MassCheckReport, SelectorWitness};

/// Combined result of full end-to-end witness verification (mass + 3D coverage).
#[derive(Debug, Clone)]
pub struct FullVerificationResult {
    pub mass: MassCheckReport,
    pub coverage: VerificationReport,
}

/// Run the complete zero-trust verification pipeline on a `SelectorWitness`.
pub fn verify_witness(
    witness: &SelectorWitness,
    cfg: VerifyConfig,
) -> Result<FullVerificationResult, String> {
    let mass = witness.check_mass_exact()?;
    let compiled = CompiledWitness::compile(witness)?;
    let coverage = verify_coverage(&compiled, cfg);
    Ok(FullVerificationResult { mass, coverage })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fixed::{
        circumradius_bounds, circumradius_lower_chord, compute_bow_ceil, div_ceil, div_ceil_pow2,
        div_ceil_pow2_i64, div_ceil_scale, div_floor, div_floor_pow2, div_floor_pow2_i64,
        div_floor_scale, inv_t_bounds, isqrt_ceil, isqrt_floor, mul_inv_t_ceil, mul_inv_t_ceil_i64,
        mul_inv_t_floor, mul_inv_t_floor_i64, ray_half_width_lo, sqrt_one_plus_t2,
        steep_penalty_ceil, steep_penalty_fast, HALF_SCALE, SCALE,
    };
    use crate::geometry::{
        eval_cone_bounds, eval_cone_bounds_fast, CompiledWitness, SlopeCone, A9, B9, D4_ELEMENTS,
        DET8, LOG_A9, LOG_DET8,
    };
    use crate::verify::{build_step6_1d_charts, exact_ray_curvature_penalty};
    use crate::witness::{SegmentWitness, SelectorWitness};

    #[test]
    fn test_div_floor_and_ceil_soundness() {
        for a in -50i128..=50 {
            for b in 1i128..=13 {
                let fl = div_floor(a, b);
                let ce = div_ceil(a, b);
                assert!(fl * b <= a && a < (fl + 1) * b, "div_floor failed for {a}/{b}");
                assert!((ce - 1) * b < a && a <= ce * b, "div_ceil failed for {a}/{b}");
                if a % b == 0 {
                    assert_eq!(fl, ce);
                } else {
                    assert_eq!(ce, fl + 1);
                }
            }
        }
    }

    #[test]
    fn test_pow2_and_scale_shift_exactness() {
        for sh in [0u32, 1, 2, 3, 7, 8, 18, 40, 43] {
            let b = 1i128 << sh;
            let samples = [
                -3 * b - 1,
                -3 * b,
                -3 * b + 1,
                -b - 1,
                -b,
                -b + 1,
                -1,
                0,
                1,
                b - 1,
                b,
                b + 1,
                3 * b - 1,
                3 * b,
                3 * b + 1,
            ];
            for a in samples {
                assert_eq!(div_floor_pow2(a, sh), div_floor(a, b), "floor pow2 mismatch a={a} sh={sh}");
                assert_eq!(div_ceil_pow2(a, sh), div_ceil(a, b), "ceil pow2 mismatch a={a} sh={sh}");
                if sh <= 43 {
                    let a64 = a as i64;
                    assert_eq!(div_floor_pow2_i64(a64, sh) as i128, div_floor(a, b));
                    assert_eq!(div_ceil_pow2_i64(a64, sh) as i128, div_ceil(a, b));
                }
                if sh == 40 {
                    assert_eq!(div_floor_scale(a), div_floor(a, SCALE));
                    assert_eq!(div_ceil_scale(a), div_ceil(a, SCALE));
                }
            }
        }
        // Verify lookup tables match exact powers of two.
        for k in 0..8 {
            assert_eq!(1i128 << LOG_A9[k], A9[k]);
            assert_eq!(1i128 << LOG_DET8[k], DET8[k]);
        }
    }

    #[test]
    fn test_inv_t_and_bow_ceil_exact_soundness() {
        let t_samples = [
            SCALE / 128,
            SCALE / 128 + 137,
            SCALE / 64 + 99991,
            SCALE / 17,
            SCALE / 3,
            SCALE - 1,
            SCALE,
        ];
        let num_samples = [
            -12 * SCALE - 7,
            -HALF_SCALE - 1,
            -1,
            0,
            1,
            HALF_SCALE + 3,
            15 * SCALE + 19,
        ];
        for &t_s in &t_samples {
            let (ilo, ihi) = inv_t_bounds(t_s);
            for &num in &num_samples {
                let exact_fl = div_floor(num * SCALE, t_s);
                let exact_ce = div_ceil(num * SCALE, t_s);
                let fast_fl = mul_inv_t_floor(num, ilo, ihi, t_s);
                let fast_ce = mul_inv_t_ceil(num, ilo, ihi, t_s);
                assert!(fast_fl <= exact_fl, "mul_inv_t_floor unsound: {fast_fl} > {exact_fl}");
                assert!(fast_ce >= exact_ce, "mul_inv_t_ceil unsound: {fast_ce} < {exact_ce}");
                assert!(exact_fl - fast_fl <= 1, "mul_inv_t_floor too loose: diff={}", exact_fl - fast_fl);
                assert!(fast_ce - exact_ce <= 1, "mul_inv_t_ceil too loose: diff={}", fast_ce - exact_ce);
                assert_eq!(mul_inv_t_floor_i64(num as i64, ilo as i64, ihi as i64), fast_fl);
                assert_eq!(mul_inv_t_ceil_i64(num as i64, ilo as i64, ihi as i64), fast_ce);
            }
        }

        // Verify bow_ceil + steep_penalty_fast >= true rational penalty across all regimes.
        let slabs = [
            (SCALE / 128, SCALE / 128 + SCALE / 512),
            (SCALE / 64, SCALE / 32),
            (SCALE / 16, SCALE / 8),
            (SCALE / 2, SCALE),
        ];
        for (t0, t1) in slabs {
            let dt = t1 - t0;
            let bow = compute_bow_ceil(dt, t0);
            let bow64 = bow.and_then(|b| i64::try_from(b).ok());
            assert!(bow.is_some());
            assert!(bow64.is_some());
            for &n_s in &[0i128, 1, HALF_SCALE, 3 * SCALE + 17, 12 * SCALE] {
                let p_fast = steep_penalty_fast(n_s, bow64, bow, dt, t0);
                // Exact BigInt lower bound on true real penalty * SCALE:
                let num = num_bigint::BigInt::from(n_s)
                    * num_bigint::BigInt::from(dt)
                    * num_bigint::BigInt::from(dt)
                    * num_bigint::BigInt::from(SCALE);
                let den = num_bigint::BigInt::from(4)
                    * num_bigint::BigInt::from(t0)
                    * num_bigint::BigInt::from(t0)
                    * num_bigint::BigInt::from(t0);
                assert!(
                    num_bigint::BigInt::from(p_fast) * &den >= num,
                    "steep_penalty_fast unsound for t0={t0}, dt={dt}, n={n_s}"
                );
                let p_ref = steep_penalty_ceil(n_s, dt, t0);
                assert!(
                    (p_fast - p_ref).abs() <= 4,
                    "steep_penalty_fast diverged from reference: fast={p_fast} ref={p_ref}"
                );
            }
        }
    }

    #[test]
    fn test_isqrt_floor_and_ceil_soundness() {
        let mut cases: Vec<u128> = (0u128..=500).collect();
        cases.extend([
            (1u128 << 80) - 1,
            1u128 << 80,
            (1u128 << 80) + 1,
            (1u128 << 81) - 1,
            1u128 << 81,
            (1u128 << 120) + 123456789,
            u128::MAX - 1,
            u128::MAX,
        ]);
        for n in cases {
            let fl = isqrt_floor(n);
            let ce = isqrt_ceil(n);
            assert!(fl.checked_mul(fl).unwrap() <= n);
            assert!((fl + 1).checked_mul(fl + 1).map_or(true, |sq| sq > n));
            if fl * fl == n {
                assert_eq!(ce, fl);
            } else {
                assert_eq!(ce, fl + 1);
                assert!(ce.checked_mul(ce).map_or(true, |sq| sq >= n));
            }
        }
    }

    #[test]
    fn test_d4_group_and_chirality() {
        assert_eq!(D4_ELEMENTS.len(), 8);
        let odd_count = D4_ELEMENTS.iter().filter(|g| g.is_odd).count();
        let even_count = D4_ELEMENTS.iter().filter(|g| !g.is_odd).count();
        assert_eq!(odd_count, 4);
        assert_eq!(even_count, 4);
        // Check parity matches determinant sign: swapped ^ flip_u ^ flip_v == is_odd.
        for g in &D4_ELEMENTS {
            assert_eq!(g.swapped ^ g.flip_u ^ g.flip_v, g.is_odd, "bad parity on {}", g.name);
        }
    }

    #[test]
    fn test_14_ray_cone_interpolation_and_continuity() {
        // Verify exact ray values and continuity across all 8 cones in Quadrant I,
        // plus exact bit-for-bit equality between shift and non-shift cone paths.
        let f9: [i128; 9] = [0, -32, 16, -24, 48, 12, -40, 28, 0];
        let shift_den = 128i128;

        for k in 0..8 {
            let (l_lo, l_hi) = eval_cone_bounds(&f9, shift_den, k, A9[k] * SCALE, B9[k] * SCALE);
            let expected_l = (f9[k] * SCALE) / shift_den;
            assert_eq!(l_lo, expected_l);
            assert_eq!(l_hi, expected_l);

            let (r_lo, r_hi) =
                eval_cone_bounds(&f9, shift_den, k, A9[k + 1] * SCALE, B9[k + 1] * SCALE);
            let expected_r = (f9[k + 1] * SCALE) / shift_den;
            assert_eq!(r_lo, expected_r);
            assert_eq!(r_hi, expected_r);

            // Check interior point matches shift vs general division path identically.
            let vx = (A9[k] + A9[k + 1]) * HALF_SCALE + 13;
            let vy = (B9[k] + B9[k + 1]) * HALF_SCALE + 7;
            let a = eval_cone_bounds_fast(&f9, shift_den, Some(7), k, vx, vy);
            let b = eval_cone_bounds_fast(&f9, shift_den, None, k, vx, vy);
            assert_eq!(a, b);

            assert_eq!(DET8[k], A9[k] * B9[k + 1] - B9[k] * A9[k + 1]);
            assert!(DET8[k] > 0);
        }

        // Verify exact agreement at shared boundary rays between adjacent cones.
        for k in 0..7 {
            let vx = A9[k + 1] * SCALE;
            let vy = B9[k + 1] * SCALE;
            let a = eval_cone_bounds(&f9, shift_den, k, vx, vy);
            let b = eval_cone_bounds(&f9, shift_den, k + 1, vx, vy);
            assert_eq!(a, b);
        }
    }

    #[test]
    fn test_curvature_and_small_slope_bounds_soundness() {
        let s_f = SCALE as f64;

        // 1. Check R_lin(t) <= R(t) on all 4 regular slabs.
        let slabs = [
            (SCALE / 128, SCALE / 8),
            (SCALE / 8, SCALE / 4),
            (SCALE / 4, SCALE / 2),
            (SCALE / 2, SCALE),
        ];
        for (t0, t1) in slabs {
            let (a_r, b_r) = circumradius_lower_chord(t0, t1);
            for step in 0..=64 {
                let t = (t0 as f64 + (t1 - t0) as f64 * (step as f64 / 64.0)) / s_f;
                let r_true = (1.0 + t) / (2.0 * (1.0 + t * t).sqrt());
                let r_lin = (a_r as f64 + b_r as f64 * t) / s_f;
                assert!(r_lin <= r_true + 1e-15, "R_lin > R at t={t}: {r_lin} > {r_true}");
            }
        }

        // 2. Check exact zero-penalty concavity & `k = 4` chord bound against dense sampling
        // on EVERY cone (including sub-intervals below and above `1/sqrt(2)` in C3)!
        let ray_test_intervals = [
            (0, SCALE / 8, SlopeCone::C0),
            (SCALE / 128, SCALE / 8, SlopeCone::C0),
            (SCALE / 8, SCALE / 4, SlopeCone::C1),
            (SCALE / 4, SCALE / 2, SlopeCone::C2),
            (SCALE / 2, (SCALE * 7) / 10, SlopeCone::C3),
            ((SCALE * 7) / 10, SCALE, SlopeCone::C3),
            (SCALE / 2, SCALE, SlopeCone::C3),
        ];
        for (t0, t1, cone) in ray_test_intervals {
            let (_, r0_hi) = sqrt_one_plus_t2(t0);
            let (_, r1_hi) = sqrt_one_plus_t2(t1);

            for k in 1..=7 {
                let pen = exact_ray_curvature_penalty(k, t0, t1, cone);
                if k != 4 || cone != SlopeCone::C3 {
                    assert_eq!(pen, 0, "ray k={k} on {:?} must have 0 curvature penalty", cone);
                }
                let (h0_0, h1_0) = ray_half_width_lo(A9[k], B9[k], t0, r0_hi);
                let (h0_1, h1_1) = ray_half_width_lo(A9[k], B9[k], t1, r1_hi);
                let a = A9[k] as f64;
                let b = B9[k] as f64;

                for step in 0..=64 {
                    let lam = step as f64 / 64.0;
                    let t = ((1.0 - lam) * (t0 as f64) + lam * (t1 as f64)) / s_f;
                    let r = (1.0 + t * t).sqrt();
                    let h0_true = (a + b * t + (b - a * t).abs()) / (2.0 * a * r);
                    let h1_true = (b + a * t + (a - b * t).abs()) / (2.0 * a * r);

                    let h0_chord = ((1.0 - lam) * ((h0_0 - pen) as f64) + lam * ((h0_1 - pen) as f64)) / s_f;
                    let h1_chord = ((1.0 - lam) * ((h1_0 - pen) as f64) + lam * ((h1_1 - pen) as f64)) / s_f;
                    assert!(
                        h0_chord <= h0_true + 1e-14,
                        "H0 exact bound unsound at k={k}, cone={:?}, t={t}: {h0_chord} > {h0_true}",
                        cone
                    );
                    assert!(
                        h1_chord <= h1_true + 1e-14,
                        "H1 exact bound unsound at k={k}, cone={:?}, t={t}: {h1_chord} > {h1_true}",
                        cone
                    );
                }
            }
        }

        // 3. Check tighter HALF_SCALE + per-iv multilinear steep curvature bound across ALL 4 slabs!
        for (t0, t1) in slabs {
            let dt = t1 - t0;
            let bow = compute_bow_ceil(dt, t0);
            let bow64 = bow.and_then(|b| i64::try_from(b).ok());
            let t0_f = t0 as f64 / s_f;
            let t1_f = t1 as f64 / s_f;
            for &(a0, a1) in &[(-0.7f64, -0.3), (-0.5, 0.5), (-0.2, 0.6), (0.0, 1.0)] {
                let n0 = ((a0 * s_f) as i128 + HALF_SCALE).max(0);
                let n1 = ((a1 * s_f) as i128 + HALF_SCALE).max(0);
                let pen0 = steep_penalty_fast(n0, bow64, bow, dt, t0) as f64 / s_f;
                let pen1 = steep_penalty_fast(n1, bow64, bow, dt, t0) as f64 / s_f;
                let g = |a: f64, t: f64| (a + 0.5 * (1.0 + t * t).sqrt()) / t;
                let c00 = g(a0, t0_f) - pen0;
                let c01 = g(a0, t1_f) - pen0;
                let c10 = g(a1, t0_f) - pen1;
                let c11 = g(a1, t1_f) - pen1;
                for iv_step in 0..=16 {
                    let lv = iv_step as f64 / 16.0;
                    let a_val = (1.0 - lv) * a0 + lv * a1;
                    for it_step in 0..=16 {
                        let lt = it_step as f64 / 16.0;
                        let t = (1.0 - lt) * t0_f + lt * t1_f;
                        let bilinear = (1.0 - lv) * ((1.0 - lt) * c00 + lt * c01)
                            + lv * ((1.0 - lt) * c10 + lt * c11);
                        assert!(
                            bilinear <= g(a_val, t) + 1e-12,
                            "per-iv HALF_SCALE steep bound unsound at t={t}, a={a_val}: {bilinear} > {}",
                            g(a_val, t)
                        );
                    }
                }
            }
        }

        // 4. Check Step 6 bounds on (0, 1/128].
        for step in 1..=128 {
            let t_s = (SCALE / 128) * step / 128;
            let t = t_s as f64 / s_f;
            let r = (1.0 + t * t).sqrt();
            let cap = (1.0 + t) / (2.0 * r);
            let b1 = div_floor_pow2(65535 * t_s, 18) as f64 / s_f;
            let b2 = (HALF_SCALE - div_ceil_pow2(65 * t_s, 8)) as f64 / s_f;
            assert!(b1 <= (r - 1.0) / (2.0 * t) + 1e-15);
            assert!(b2 <= (cap - 0.5) / t + 1e-15);
            let (cap_lo, cap_hi) = circumradius_bounds(t_s);
            assert!(cap_lo as f64 / s_f <= cap + 1e-15);
            assert!(cap_hi as f64 / s_f >= cap - 1e-15);
        }
    }

    #[test]
    fn test_grouped_compilation_and_merged_step6_charts() {
        // Multi-piece witness sharing a single line with zero-shift + two chiral shift groups.
        let w = SelectorWitness {
            schema: "test".to_string(),
            n: 2,
            side_num: 15,
            side_den: 8,
            threshold_num: 1,
            threshold_den: 1,
            coord_denom: 64,
            weight_denom: 1,
            shift_denom: 128,
            segments: vec![
                SegmentWitness { h_num: 60, a_num: 56, b_num: 60, f_pos: [0; 7], f_neg: [0; 7], weight_num: 1 },
                SegmentWitness { h_num: 60, a_num: 60, b_num: 64, f_pos: [0; 7], f_neg: [0; 7], weight_num: 1 },
                SegmentWitness { h_num: 60, a_num: 58, b_num: 62, f_pos: [1, 0, -1, 0, 1, 0, -1], f_neg: [-1, 0, 1, 0, -1, 0, 1], weight_num: 1 },
                SegmentWitness { h_num: 52, a_num: 58, b_num: 62, f_pos: [0; 7], f_neg: [0; 7], weight_num: 1 },
            ],
        };
        let cw = CompiledWitness::compile(&w).expect("compile must succeed");
        assert_eq!(cw.shift_log, Some(7));
        assert_eq!(cw.lines.len(), 2);
        // Height 60 line must place zero-shift group first (2 pieces) and chiral group second (1 piece).
        let line60 = &cw.lines[1];
        assert_eq!(line60.shifts.len(), 2);
        assert!(line60.shifts[0].is_zero);
        assert_eq!(line60.shifts[0].pieces.len(), 2);
        assert!(!line60.shifts[1].is_zero);
        assert_eq!(line60.shifts[1].pieces.len(), 1);

        // Merged Step 6 charts must cover [1/2 + s_min*t, half_side_hi] with zero gaps
        // and merge interior critical height `c` into `[c - t, c + t]`.
        let (t_small, charts) = build_step6_1d_charts(&cw);
        assert!(t_small > 0);
        assert!(charts.iter().any(|ch| ch.a0 == ch.a1 && ch.b0 == -SCALE && ch.b1 == SCALE));
        // Bisecting a merged `[c - t, c + t]` chart yields exact `[c - t, c]` and `[c, c + t]`.
        let merged = charts
            .iter()
            .find(|ch| ch.a0 == ch.a1 && ch.b0 == -SCALE && ch.b1 == SCALE)
            .unwrap();
        let (l, r) = merged.bisect();
        assert_eq!((l.a0, l.b0, l.a1, l.b1), (merged.a0, -SCALE, merged.a0, 0));
        assert_eq!((r.a0, r.b0, r.a1, r.b1), (merged.a0, 0, merged.a0, SCALE));
    }

    fn make_n2_witness(side_num: u64, side_den: u64, weight_num: u64, with_shifts: bool) -> SelectorWitness {
        let coord_denom = 64u64;
        let half_num = (side_num * coord_denom / (2 * side_den)) as i64;
        let f_pos = if with_shifts { [1, 0, -1, 0, 1, 0, -1] } else { [0; 7] };
        let f_neg = if with_shifts { [-1, 0, 1, 0, -1, 0, 1] } else { [0; 7] };
        SelectorWitness {
            schema: "test".to_string(),
            n: 2,
            side_num,
            side_den,
            threshold_num: 1,
            threshold_den: 1,
            coord_denom,
            weight_denom: 1,
            shift_denom: 128,
            segments: vec![SegmentWitness {
                h_num: half_num,
                a_num: half_num - 2,
                b_num: half_num + 2,
                f_pos,
                f_neg,
                weight_num,
            }],
        }
    }

    #[test]
    fn test_synthetic_n2_valid_proof_passes() {
        let w = make_n2_witness(15, 8, 3, false);
        let res = verify_witness(&w, VerifyConfig { max_depth: 20, max_uncovered_report: 4, verbose: false })
            .expect("mass check should pass");
        assert!(res.coverage.passed, "valid n=2 witness must pass coverage");
        assert_eq!(res.coverage.total_uncovered, 0);
    }

    #[test]
    fn test_synthetic_n2_nonzero_shifts_valid_passes() {
        let w = make_n2_witness(15, 8, 3, true);
        let res = verify_witness(&w, VerifyConfig { max_depth: 20, max_uncovered_report: 4, verbose: false })
            .expect("mass check should pass");
        assert!(res.coverage.passed, "valid n=2 shifted witness must pass coverage");
        assert_eq!(res.coverage.total_uncovered, 0);
    }

    #[test]
    fn test_active_list_freezing_multi_piece_valid_and_invalid() {
        // Split the valid n=2 segment into 4 contiguous pieces on the same line (total length 4/64,
        // weight 3 -> total mass 1.5 < 2.0) to exercise multi-piece grouping, active-list inheritance,
        // and piece-level `base_acc` freezing down deep B&B trees!
        let mut valid_segs = Vec::new();
        for i in 0..4 {
            valid_segs.push(SegmentWitness {
                h_num: 60,
                a_num: 58 + i,
                b_num: 59 + i,
                f_pos: [1, 0, -1, 0, 1, 0, -1],
                f_neg: [-1, 0, 1, 0, -1, 0, 1],
                weight_num: 3,
            });
        }
        let w_valid = SelectorWitness {
            schema: "test".to_string(),
            n: 2,
            side_num: 15,
            side_den: 8,
            threshold_num: 1,
            threshold_den: 1,
            coord_denom: 64,
            weight_denom: 1,
            shift_denom: 128,
            segments: valid_segs.clone(),
        };
        let res_ok = verify_witness(
            &w_valid,
            VerifyConfig { max_depth: 20, max_uncovered_report: 4, verbose: false },
        )
        .expect("mass check passes");
        assert!(res_ok.coverage.passed, "split valid shifted witness must pass");

        // Same split witness at invalid side length L = 17/8 MUST still fail (freezing must not overcount!).
        let mut w_bad = w_valid;
        w_bad.side_num = 17;
        for s in &mut w_bad.segments {
            s.h_num = 68;
            s.a_num += 8;
            s.b_num += 8;
        }
        let res_bad = verify_witness(
            &w_bad,
            VerifyConfig { max_depth: 10, max_uncovered_report: 2, verbose: false },
        )
        .expect("mass check passes");
        assert!(!res_bad.coverage.passed, "split invalid L=2.125 witness MUST fail");
    }

    #[test]
    fn test_negative_invalid_side_length_rejected() {
        let w = make_n2_witness(17, 8, 3, false);
        let res = verify_witness(&w, VerifyConfig { max_depth: 10, max_uncovered_report: 2, verbose: false })
            .expect("mass check passes (1.5 < 2), coverage must fail");
        assert!(!res.coverage.passed, "invalid L=2.125 for n=2 MUST be rejected!");
        assert!(res.coverage.total_uncovered > 0);
    }

    #[test]
    fn test_negative_underweight_witness_rejected() {
        let w = make_n2_witness(15, 8, 1, false);
        let res = verify_witness(&w, VerifyConfig { max_depth: 8, max_uncovered_report: 2, verbose: false })
            .expect("mass check passes (0.5 < 2), coverage must fail");
        assert!(!res.coverage.passed, "under-weight witness MUST be rejected!");
        assert!(res.coverage.total_uncovered > 0);
    }

    #[test]
    fn test_negative_mass_exceeds_n_rejected() {
        let w = make_n2_witness(15, 8, 4, false);
        let err = w.check_mass_exact().expect_err("total_mass == n must be rejected");
        assert!(err.contains("mass bound failed"), "unexpected error: {err}");
    }

    #[test]
    fn test_negative_chiral_asymmetry_rejected() {
        let baseline = make_n2_witness(15, 8, 3, false);
        let base_res = verify_witness(
            &baseline,
            VerifyConfig { max_depth: 20, max_uncovered_report: 4, verbose: false },
        )
        .expect("baseline mass check should pass");
        assert!(base_res.coverage.passed, "zero-shift baseline must pass");

        let mut asym = baseline;
        asym.segments[0].f_pos = [0; 7];
        asym.segments[0].f_neg = [256; 7];
        let res = verify_witness(
            &asym,
            VerifyConfig { max_depth: 10, max_uncovered_report: 2, verbose: false },
        )
        .expect("asymmetric witness mass check passes (1.5 < 2), coverage must fail");
        assert!(!res.coverage.passed, "chiral asymmetric witness MUST be rejected");
        assert!(res.coverage.total_uncovered > 0);
    }

    #[test]
    fn test_negative_step6_small_slope_rejected() {
        let w = SelectorWitness {
            schema: "test".to_string(),
            n: 2,
            side_num: 15,
            side_den: 8,
            threshold_num: 1,
            threshold_den: 1,
            coord_denom: 512,
            weight_denom: 1,
            shift_denom: 128,
            segments: vec![SegmentWitness {
                h_num: 223,
                a_num: 464,
                b_num: 496,
                f_pos: [0; 7],
                f_neg: [0; 7],
                weight_num: 3,
            }],
        };
        let res = verify_witness(
            &w,
            VerifyConfig { max_depth: 12, max_uncovered_report: 2, verbose: false },
        )
        .expect("mass check passes (1.5 < 2), Step 6 slab must fail");
        assert!(!res.coverage.passed, "small-slope Step 6 failure MUST be rejected");
        assert!(
            !res.coverage.slabs[0].uncovered.is_empty(),
            "Slab 0 (Step 6) must report uncovered boxes"
        );
    }
}
