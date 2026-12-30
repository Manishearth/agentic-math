//! `D_4` symmetry action, 14-ray geometry tables, exact cone interpolation, and compiled witness data.

use crate::fixed::{div_ceil, div_floor, rational_to_fixed_bounds, SCALE};
use crate::witness::SelectorWitness;
use num_bigint::BigInt;
use num_traits::ToPrimitive;

/// The 9 quadrant rays `(A9[k], B9[k])`:
/// `(1,0), (8,1), (4,1), (2,1), (1,1), (1,2), (1,4), (1,8), (0,1)`.
pub const A9: [i128; 9] = [1, 8, 4, 2, 1, 1, 1, 1, 0];
pub const B9: [i128; 9] = [0, 1, 1, 1, 1, 2, 4, 8, 1];

/// Cone determinants `DET8[k] = A9[k]*B9[k+1] - B9[k]*A9[k+1] > 0` for `k = 0..8`.
pub const DET8: [i128; 8] = [1, 4, 2, 1, 1, 2, 4, 1];

/// Upper-rounded `100 * sqrt((A9[k]^2 + B9[k]^2) / 2)` for the 7 interior rays `k = 1..=7`.
pub const RAY_LEN100: [i128; 9] = [0, 571, 292, 159, 100, 159, 292, 571, 0];

/// Slope-regime index corresponding to the 4 ray-cone intervals in `(0, 1]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SlopeCone {
    /// `t in (0, 1/8]`: flat cone 0, steep cone 7.
    C0 = 0,
    /// `t in (1/8, 1/4]`: flat cone 1, steep cone 6.
    C1 = 1,
    /// `t in (1/4, 1/2]`: flat cone 2, steep cone 5.
    C2 = 2,
    /// `t in (1/2, 1]`: flat cone 3, steep cone 4.
    C3 = 3,
}

impl SlopeCone {
    /// Cone index `k in 0..4` for flat normal `(1, t)`.
    #[inline]
    pub const fn flat_cone_idx(self) -> usize {
        self as usize
    }

    /// Cone index `k in 4..8` for steep normal `(t, 1)`.
    #[inline]
    pub const fn steep_cone_idx(self) -> usize {
        7 - (self as usize)
    }
}

/// Element of the dihedral group `D_4` acting on `[0, L]^2 x (0, pi/2)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct D4Element {
    pub name: &'static str,
    pub swapped: bool,
    pub flip_u: bool,
    pub flip_v: bool,
    pub is_odd: bool,
}

/// All 8 elements of `D_4` in canonical order.
pub const D4_ELEMENTS: [D4Element; 8] = [
    D4Element { name: "id",   swapped: false, flip_u: false, flip_v: false, is_odd: false },
    D4Element { name: "fx",   swapped: false, flip_u: true,  flip_v: false, is_odd: true  },
    D4Element { name: "fy",   swapped: false, flip_u: false, flip_v: true,  is_odd: true  },
    D4Element { name: "r180", swapped: false, flip_u: true,  flip_v: true,  is_odd: false },
    D4Element { name: "sw",   swapped: true,  flip_u: false, flip_v: false, is_odd: true  },
    D4Element { name: "r90",  swapped: true,  flip_u: true,  flip_v: false, is_odd: false },
    D4Element { name: "r270", swapped: true,  flip_u: false, flip_v: true,  is_odd: false },
    D4Element { name: "fd2",  swapped: true,  flip_u: true,  flip_v: true,  is_odd: true  },
];

/// Exact `(lo, hi)` bounds for `evalCone(f9, k, vx, vy)` in units of `SCALE`,
/// where `f9_num[j]` are raw integer numerators over `shift_denom`, `vx_s, vy_s` are in units
/// of `SCALE`, and `(vx_s, vy_s)` lies in cone `k`.
#[inline]
pub fn eval_cone_bounds(
    f9_num: &[i128; 9],
    shift_denom: i128,
    k: usize,
    vx_s: i128,
    vy_s: i128,
) -> (i128, i128) {
    let w0 = B9[k + 1] * vx_s - A9[k + 1] * vy_s;
    let w1 = A9[k] * vy_s - B9[k] * vx_s;
    debug_assert!(w0 >= 0 && w1 >= 0, "vector ({}, {}) outside cone {}", vx_s, vy_s, k);
    let num = w0 * f9_num[k] + w1 * f9_num[k + 1];
    let den = DET8[k] * shift_denom;
    (div_floor(num, den), div_ceil(num, den))
}

/// Exact `(lo, hi)` bounds in units of `SCALE` for the `t = 0` intercept `f0` of the affine
/// representation `f_steep(t) = f0 + f1 * t` on the given `SlopeCone`.
#[inline]
pub fn steep_intercept_bounds(f9_num: &[i128; 9], shift_denom: i128, cone: SlopeCone) -> (i128, i128) {
    match cone {
        // Cone 7: f(t, 1) = f9[7] * t -> intercept is 0.
        SlopeCone::C0 => (0, 0),
        // Cone 6: f(t, 1) = ((f9[7] - f9[6]) / 4) + (2*f9[6] - f9[7]) * t.
        SlopeCone::C1 => rational_to_fixed_bounds(f9_num[7] - f9_num[6], 4 * shift_denom),
        // Cone 5: f(t, 1) = ((f9[6] - f9[5]) / 2) + (2*f9[5] - f9[6]) * t.
        SlopeCone::C2 => rational_to_fixed_bounds(f9_num[6] - f9_num[5], 2 * shift_denom),
        // Cone 4: f(t, 1) = (f9[5] - f9[4]) + (2*f9[4] - f9[5]) * t.
        SlopeCone::C3 => rational_to_fixed_bounds(f9_num[5] - f9_num[4], shift_denom),
    }
}

/// Precompiled fixed-point representation of a single horizontal segment.
#[derive(Debug, Clone)]
pub struct CompiledSegment {
    /// Lower/upper bounds on segment height `h` in units of `SCALE`.
    pub h_lo: i128,
    pub h_hi: i128,
    /// Conservative inner interval `[a_hi, b_lo]` in units of `SCALE` (subset of true `[a, b]`).
    pub a_hi: i128,
    pub b_lo: i128,
    /// Full 9-entry raw integer numerators (`[0, f_pos[0..7], 0]`) over `shift_denom`.
    pub f_pos_num: [i128; 9],
    /// Full 9-entry raw integer numerators (`[0, f_neg[0..7], 0]`) over `shift_denom`.
    pub f_neg_num: [i128; 9],
    /// Exact `(lo, hi)` bounds for `f_pos[k] / A9[k]` in units of `SCALE`, `k = 1..=7`.
    pub f_pos_div_a_lo: [i128; 9],
    pub f_pos_div_a_hi: [i128; 9],
    /// Exact `(lo, hi)` bounds for `f_neg[k] / A9[k]` in units of `SCALE`, `k = 1..=7`.
    pub f_neg_div_a_lo: [i128; 9],
    pub f_neg_div_a_hi: [i128; 9],
    /// Exact `(lo, hi)` bounds for `f_pos[7]` and `f_neg[7]` (used in Step 6 steep bound).
    pub f_pos7_lo: i128,
    pub f_pos7_hi: i128,
    pub f_neg7_lo: i128,
    pub f_neg7_hi: i128,
    /// Exact weight lower/upper bounds in the accumulator's weight scale (`w_lo <= w_true <= w_hi`).
    pub w_lo: i128,
    pub w_hi: i128,
    /// True iff all 14 shifts are identically zero.
    pub is_zero: bool,
}

/// Complete compiled witness ready for fast parallel fixed-point verification.
#[derive(Debug, Clone)]
pub struct CompiledWitness {
    pub n: u64,
    pub side_lo: i128,
    pub side_hi: i128,
    /// Conservative upper bound `ceil((L / 2) * SCALE)` covering the fundamental domain upper edge.
    pub half_side_hi: i128,
    pub shift_denom: i128,
    /// Conservative upper bound on the required weighted sum in accumulator units.
    pub threshold_acc: i128,
    /// Accumulator scale denominator (`weight_scale * SCALE`, for diagnostic reporting only).
    pub weight_scale_den: i128,
    /// Segments sorted by `h_lo` ascending for binary-search height filtering.
    pub segments: Vec<CompiledSegment>,
    /// Prefix maximum of `h_hi` across `segments` (to make binary search 100% sound even if `h_lo != h_hi`).
    pub max_h_hi: i128,
    /// Sorted unique critical heights `c in [SCALE/2, half_side_hi]` for Step 6 small-slope charts.
    pub critical_heights: Vec<i128>,
}

impl CompiledWitness {
    /// Compile a validated `SelectorWitness` into exact fixed-point tables.
    pub fn compile(w: &SelectorWitness) -> Result<Self, String> {
        let side_num = w.side_num as i128;
        let side_den = w.side_den as i128;
        let (side_lo, side_hi) = rational_to_fixed_bounds(side_num, side_den);
        let (_, half_side_hi) = rational_to_fixed_bounds(side_num, 2 * side_den);

        let coord_denom = w.coord_denom as i128;
        let weight_denom = w.weight_denom as i128;
        let shift_denom = w.shift_denom as i128;

        // Choose exact weight-numerator accumulation whenever `weight_denom` and weights are moderate;
        // otherwise fall back to `SCALE`-scaled conservative `(w_lo, w_hi)` bounds.
        let max_w_num = w.segments.iter().map(|s| s.weight_num).max().unwrap_or(0);
        let use_exact_weight_num = weight_denom <= (1i128 << 30) && max_w_num <= (1u64 << 36);

        let weight_scale_den = if use_exact_weight_num { weight_denom } else { SCALE };

        // threshold_acc = ceil((threshold_num / threshold_den) * weight_scale_den * SCALE)
        let threshold_acc = {
            let num = BigInt::from(w.threshold_num)
                * BigInt::from(weight_scale_den)
                * BigInt::from(SCALE);
            let den = BigInt::from(w.threshold_den);
            let q: BigInt = (&num + &den - 1u32) / &den;
            q.to_i128()
                .ok_or_else(|| "threshold_acc overflows i128".to_string())?
        };

        let mut segments = Vec::with_capacity(w.segments.len());
        let mut crit_set: Vec<i128> = Vec::new();
        let half_s = SCALE / 2;
        crit_set.push(half_s);

        for seg in &w.segments {
            if seg.weight_num == 0 {
                continue;
            }
            let (h_lo, h_hi) = rational_to_fixed_bounds(seg.h_num as i128, coord_denom);
            let (_, a_hi) = rational_to_fixed_bounds(seg.a_num as i128, coord_denom);
            let (b_lo, _) = rational_to_fixed_bounds(seg.b_num as i128, coord_denom);
            if a_hi >= b_lo {
                // Degenerate after inner rounding: safely omit (dropping mass is conservative).
                continue;
            }

            let mut f_pos_num = [0i128; 9];
            let mut f_neg_num = [0i128; 9];
            let mut f_pos_div_a_lo = [0i128; 9];
            let mut f_pos_div_a_hi = [0i128; 9];
            let mut f_neg_div_a_lo = [0i128; 9];
            let mut f_neg_div_a_hi = [0i128; 9];

            for k in 1..=7 {
                let fp = seg.f_pos[k - 1] as i128;
                let fn_ = seg.f_neg[k - 1] as i128;
                f_pos_num[k] = fp;
                f_neg_num[k] = fn_;
                let (p_lo, p_hi) = rational_to_fixed_bounds(fp, A9[k] * shift_denom);
                let (n_lo, n_hi) = rational_to_fixed_bounds(fn_, A9[k] * shift_denom);
                f_pos_div_a_lo[k] = p_lo;
                f_pos_div_a_hi[k] = p_hi;
                f_neg_div_a_lo[k] = n_lo;
                f_neg_div_a_hi[k] = n_hi;
            }

            let (f_pos7_lo, f_pos7_hi) = rational_to_fixed_bounds(f_pos_num[7], shift_denom);
            let (f_neg7_lo, f_neg7_hi) = rational_to_fixed_bounds(f_neg_num[7], shift_denom);

            let (w_lo, w_hi) = if use_exact_weight_num {
                let wn = seg.weight_num as i128;
                (wn, wn)
            } else {
                rational_to_fixed_bounds(seg.weight_num as i128, weight_denom)
            };

            // Collect critical heights `h +/- 1/2` and `(L - h) +/- 1/2` inside `[1/2, L/2]`.
            let candidates = [
                h_lo - half_s,
                h_lo + half_s,
                h_hi - half_s,
                h_hi + half_s,
                side_lo - h_hi - half_s,
                side_lo - h_hi + half_s,
                side_hi - h_lo - half_s,
                side_hi - h_lo + half_s,
            ];
            for c in candidates {
                if c >= half_s && c <= half_side_hi {
                    crit_set.push(c);
                }
            }

            segments.push(CompiledSegment {
                h_lo,
                h_hi,
                a_hi,
                b_lo,
                f_pos_num,
                f_neg_num,
                f_pos_div_a_lo,
                f_pos_div_a_hi,
                f_neg_div_a_lo,
                f_neg_div_a_hi,
                f_pos7_lo,
                f_pos7_hi,
                f_neg7_lo,
                f_neg7_hi,
                w_lo,
                w_hi,
                is_zero: seg.is_zero_shift(),
            });
        }

        segments.sort_by_key(|s| s.h_lo);
        let max_h_hi = segments.iter().map(|s| s.h_hi).max().unwrap_or(0);

        crit_set.sort_unstable();
        crit_set.dedup();

        Ok(CompiledWitness {
            n: w.n,
            side_lo,
            side_hi,
            half_side_hi,
            shift_denom,
            threshold_acc,
            weight_scale_den,
            segments,
            max_h_hi,
            critical_heights: crit_set,
        })
    }

    /// Return the slice of segments that could possibly satisfy `h_hi > h_min_excl` and `h_lo < h_max_excl`.
    /// Because `segments` is sorted by `h_lo` and `h_hi - h_lo <= 1`, this binary search is exact and O(log M).
    #[inline]
    pub fn segments_in_height_band(&self, h_min_excl: i128, h_max_excl: i128) -> &[CompiledSegment] {
        // Any segment with h_hi > h_min_excl has h_lo >= h_hi - 1 >= h_min_excl (since h_hi - h_lo <= 1).
        let lo_bound = h_min_excl;
        let start = self.segments.partition_point(|s| s.h_lo < lo_bound);
        let end = self.segments.partition_point(|s| s.h_lo < h_max_excl);
        if start >= end {
            &[]
        } else {
            &self.segments[start..end]
        }
    }
}
