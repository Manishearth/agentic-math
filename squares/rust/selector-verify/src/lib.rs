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
        circumradius_bounds, circumradius_lower_chord, div_ceil, div_floor, isqrt_ceil,
        isqrt_floor, ray_half_width_lo, sqrt_one_plus_t2, steep_penalty_ceil, SCALE,
    };
    use crate::geometry::{eval_cone_bounds, A9, B9, D4_ELEMENTS, DET8, RAY_LEN100};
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
        // Verify exact ray values and continuity across all 8 cones in Quadrant I.
        let f9: [i128; 9] = [0, -32, 16, -24, 48, 12, -40, 28, 0];
        let shift_den = 128i128;

        for k in 0..8 {
            // Left ray of cone k: (A9[k], B9[k])
            let (l_lo, l_hi) = eval_cone_bounds(&f9, shift_den, k, A9[k] * SCALE, B9[k] * SCALE);
            let expected_l = (f9[k] * SCALE) / shift_den;
            assert_eq!(l_lo, expected_l);
            assert_eq!(l_hi, expected_l);

            // Right ray of cone k: (A9[k+1], B9[k+1])
            let (r_lo, r_hi) =
                eval_cone_bounds(&f9, shift_den, k, A9[k + 1] * SCALE, B9[k + 1] * SCALE);
            let expected_r = (f9[k + 1] * SCALE) / shift_den;
            assert_eq!(r_lo, expected_r);
            assert_eq!(r_hi, expected_r);

            // Verify determinant positivity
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

        // 2. Check ray curvature penalties against dense sampling on every slab and every ray.
        for (t0, t1) in slabs {
            let dt = t1 - t0;
            let dt2 = div_ceil(dt * dt, SCALE);
            let bend = (2 * t1).min(div_ceil(65 * SCALE, 100));
            let b_dt2 = div_ceil(bend * dt2, SCALE);
            let (_, r0_hi) = sqrt_one_plus_t2(t0);
            let (_, r1_hi) = sqrt_one_plus_t2(t1);

            for k in 1..=7 {
                let pen = div_ceil(RAY_LEN100[k] * b_dt2, 800 * A9[k]);
                let (h0_0, h1_0) = ray_half_width_lo(A9[k], B9[k], t0, r0_hi);
                let (h0_1, h1_1) = ray_half_width_lo(A9[k], B9[k], t1, r1_hi);
                let a = A9[k] as f64;
                let b = B9[k] as f64;

                for step in 0..=32 {
                    let lam = step as f64 / 32.0;
                    let t = ((1.0 - lam) * (t0 as f64) + lam * (t1 as f64)) / s_f;
                    let r = (1.0 + t * t).sqrt();
                    let h0_true = (a + b * t + (b - a * t).abs()) / (2.0 * a * r);
                    let h1_true = (b + a * t + (a - b * t).abs()) / (2.0 * a * r);

                    let h0_chord = ((1.0 - lam) * ((h0_0 - pen) as f64) + lam * ((h0_1 - pen) as f64)) / s_f;
                    let h1_chord = ((1.0 - lam) * ((h1_0 - pen) as f64) + lam * ((h1_1 - pen) as f64)) / s_f;
                    assert!(h0_chord <= h0_true + 1e-14, "H0 penalty unsound at k={k}, t={t}");
                    assert!(h1_chord <= h1_true + 1e-14, "H1 penalty unsound at k={k}, t={t}");
                }
            }
        }

        // 3. Check steep curvature penalty on (1/16, 1/8] for sample A values.
        let t0 = SCALE / 16;
        let t1 = SCALE / 8;
        let dt = t1 - t0;
        let (_, r1_hi) = sqrt_one_plus_t2(t1);
        for &a_val in &[-0.4f64, 0.0, 0.25, 0.6] {
            let a_s = (a_val * s_f) as i128;
            let n_s = (a_s + div_ceil(r1_hi, 2)).max(0);
            let pen = steep_penalty_ceil(n_s, dt, t0) as f64 / s_f;
            let t0_f = t0 as f64 / s_f;
            let t1_f = t1 as f64 / s_f;
            let g = |t: f64| (a_val + 0.5 * (1.0 + t * t).sqrt()) / t;
            let g0 = g(t0_f) - pen;
            let g1 = g(t1_f) - pen;
            for step in 0..=32 {
                let lam = step as f64 / 32.0;
                let t = (1.0 - lam) * t0_f + lam * t1_f;
                let chord = (1.0 - lam) * g0 + lam * g1;
                assert!(chord <= g(t) + 1e-12, "steep penalty unsound at A={a_val}, t={t}");
            }
        }

        // 4. Check Step 6 bounds on (0, 1/128].
        for step in 1..=128 {
            let t_s = (SCALE / 128) * step / 128;
            let t = t_s as f64 / s_f;
            let r = (1.0 + t * t).sqrt();
            let cap = (1.0 + t) / (2.0 * r);
            let b1 = div_floor(65535 * t_s, 262144) as f64 / s_f;
            let b2 = ((SCALE / 2) - div_ceil(65 * t_s, 256)) as f64 / s_f;
            assert!(b1 <= (r - 1.0) / (2.0 * t) + 1e-15);
            assert!(b2 <= (cap - 0.5) / t + 1e-15);
            let (cap_lo, cap_hi) = circumradius_bounds(t_s);
            assert!(cap_lo as f64 / s_f <= cap + 1e-15);
            assert!(cap_hi as f64 / s_f >= cap - 1e-15);
        }
    }

    fn make_n2_witness(side_num: u64, side_den: u64, weight_num: u64, with_shifts: bool) -> SelectorWitness {
        // Tiny segment centered at (L/2, L/2) on denominator 64:
        // For side = 15/8 = 120/64, L/2 = 60/64, segment [58/64, 62/64] (length 4/64 = 1/16).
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
        // s(2) = 2, so L = 15/8 = 1.875 is a valid lower bound for n = 2.
        // Total mass = 8 * 3 * (4/64) = 1.5 < 2.0, and every square claims weight 1.5 >= 1.0.
        let w = make_n2_witness(15, 8, 3, false);
        let res = verify_witness(&w, VerifyConfig { max_depth: 20, max_uncovered_report: 4, verbose: false })
            .expect("mass check should pass");
        assert!(res.coverage.passed, "valid n=2 witness must pass coverage");
        assert_eq!(res.coverage.total_uncovered, 0);
    }

    #[test]
    fn test_synthetic_n2_nonzero_shifts_valid_passes() {
        // Exercise the full 14-ray & `meets` clamp code path on a valid witness with nonzero shifts!
        let w = make_n2_witness(15, 8, 3, true);
        let res = verify_witness(&w, VerifyConfig { max_depth: 20, max_uncovered_report: 4, verbose: false })
            .expect("mass check should pass");
        assert!(res.coverage.passed, "valid n=2 shifted witness must pass coverage");
        assert_eq!(res.coverage.total_uncovered, 0);
    }

    #[test]
    fn test_negative_invalid_side_length_rejected() {
        // L = 17/8 = 2.125 > 2: two unit squares DO fit in [0, 2.125]^2, so coverage MUST FAIL!
        let w = make_n2_witness(17, 8, 3, false);
        let res = verify_witness(&w, VerifyConfig { max_depth: 10, max_uncovered_report: 2, verbose: false })
            .expect("mass check passes (1.5 < 2), coverage must fail");
        assert!(!res.coverage.passed, "invalid L=2.125 for n=2 MUST be rejected!");
        assert!(res.coverage.total_uncovered > 0);
    }

    #[test]
    fn test_negative_underweight_witness_rejected() {
        // Same valid L = 15/8, but weight = 1 -> claimed weight = 0.5 < 1.0 -> MUST FAIL!
        let w = make_n2_witness(15, 8, 1, false);
        let res = verify_witness(&w, VerifyConfig { max_depth: 8, max_uncovered_report: 2, verbose: false })
            .expect("mass check passes (0.5 < 2), coverage must fail");
        assert!(!res.coverage.passed, "under-weight witness MUST be rejected!");
        assert!(res.coverage.total_uncovered > 0);
    }

    #[test]
    fn test_negative_mass_exceeds_n_rejected() {
        // weight = 4 -> total mass = 8 * 4 * (4/64) = 2.0 == n -> MUST FAIL mass check!
        let w = make_n2_witness(15, 8, 4, false);
        let err = w.check_mass_exact().expect_err("total_mass == n must be rejected");
        assert!(err.contains("mass bound failed"), "unexpected error: {err}");
    }

    #[test]
    fn test_negative_chiral_asymmetry_rejected() {
        // Same valid geometry and mass (1.5 < 2.0) as `test_synthetic_n2_valid_proof_passes`,
        // but asymmetric chiral shifts (`f_pos != f_neg`) break odd/even `D_4` parity and miss
        // coverage on the fundamental domain, so the verifier MUST reject it.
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
        // L = 15/8 = 1.875, L/2 = 480/512 = 0.9375.
        // Place a single zero-shift segment at h = 223/512 = 0.435546875, so at y = L/2:
        // |y - h| = 0.501953125 > 0.5 (missed as t -> 0+), yet < R(1/128) ≈ 0.50389.
        // Total mass = 8 * 3 * (32/512) = 1.5 < 2.0; Slab 0 (0, 1/128] MUST reject it.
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
