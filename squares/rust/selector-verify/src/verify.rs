//! Adaptive 3D 8-corner concave branch-and-bound verifier for directional-selector lower bounds.
//!
//! Covers the entire `D_4` fundamental domain:
//!   `t in (0, 1]`, `x in [R(t), L/2]`, `y in [R(t), L/2]`
//! using:
//! 1. Step 6 exact near-critical & gap charts on `(0, t_small]` (typically `t_small = 1/128`),
//! 2. Regular affine-boundary slabs on `(t_small, 1/8], (1/8, 1/4], (1/4, 1/2], (1/2, 1]`.
//!
//! Every numeric bound uses pure `i128` fixed-point arithmetic (`SCALE = 2^40`) with sound
//! floor/ceil rounding and zero floating-point decisions.

use crate::fixed::{
    circumradius_bounds, circumradius_lower_chord, div_ceil, div_floor, ray_half_width_lo,
    sqrt_one_plus_t2, steep_penalty_ceil, SCALE,
};
use crate::geometry::{
    eval_cone_bounds, steep_intercept_bounds, CompiledSegment, CompiledWitness, D4Element,
    SlopeCone, A9, B9, D4_ELEMENTS, RAY_LEN100,
};
use rayon::prelude::*;
use std::time::{Duration, Instant};

/// An affine interval `[a0 + b0 * t, a1 + b1 * t]` (in units of `SCALE`) over `t in [t0, t1]`.
#[derive(Debug, Clone, Copy)]
pub struct AffineInterval {
    pub a0: i128,
    pub b0: i128,
    pub a1: i128,
    pub b1: i128,
    /// True iff the lower edge `(a0, b0)` tracks the curved domain boundary `R(t)` and may be
    /// re-tightened to a tighter lower chord of `R(t)` after `t`-bisection.
    pub is_lower_boundary: bool,
}

impl AffineInterval {
    #[inline]
    pub fn edge(&self, idx: usize) -> (i128, i128) {
        if idx == 0 {
            (self.a0, self.b0)
        } else {
            (self.a1, self.b1)
        }
    }

    #[inline]
    pub fn eval_edge(a: i128, b: i128, t_s: i128) -> (i128, i128) {
        if b == 0 || t_s == 0 {
            (a, a)
        } else {
            let p = b * t_s;
            (a + div_floor(p, SCALE), a + div_ceil(p, SCALE))
        }
    }

    /// Bisect into two exact adjacent sub-intervals sharing the identical midpoint edge `(a_mid, b_mid)`.
    #[inline]
    pub fn bisect(&self) -> (Self, Self) {
        let a_mid = div_floor(self.a0 + self.a1, 2);
        let b_mid = div_floor(self.b0 + self.b1, 2);
        let left = AffineInterval {
            a0: self.a0,
            b0: self.b0,
            a1: a_mid,
            b1: b_mid,
            is_lower_boundary: self.is_lower_boundary,
        };
        let right = AffineInterval {
            a0: a_mid,
            b0: b_mid,
            a1: self.a1,
            b1: self.b1,
            is_lower_boundary: false,
        };
        (left, right)
    }

    /// True if bisecting this interval can still make strict progress.
    #[inline]
    pub fn can_bisect(&self) -> bool {
        (self.a1 - self.a0).abs() >= 2 || (self.b1 - self.b0).abs() >= 2
    }

    /// Effective width used for choosing which axis to split.
    #[inline]
    pub fn split_metric(&self, t0_s: i128, t1_s: i128, is_step6: bool) -> i128 {
        let (lo0, _) = Self::eval_edge(self.a0, self.b0, t0_s);
        let (_, hi0) = Self::eval_edge(self.a1, self.b1, t0_s);
        let (lo1, _) = Self::eval_edge(self.a0, self.b0, t1_s);
        let (_, hi1) = Self::eval_edge(self.a1, self.b1, t1_s);
        let phys = (hi0 - lo0).abs().max((hi1 - lo1).abs());
        if is_step6 && self.a0 == self.a1 {
            // Pinned near-critical chart `c + beta * t`: meaningful parameter is `beta` (scale O(1)).
            phys.max((self.b1 - self.b0).abs() / 4)
        } else {
            phys
        }
    }
}

/// A 3D verification box `x(lam_x, t) x y(lam_y, t) x [t0, t1]`.
#[derive(Debug, Clone, Copy)]
pub struct VerifyBox {
    pub x: AffineInterval,
    pub y: AffineInterval,
    pub t0_s: i128,
    pub t1_s: i128,
    pub cone: SlopeCone,
    pub is_step6: bool,
}

/// Diagnostic failure record when a box hits `max_depth` without certification.
#[derive(Debug, Clone)]
pub struct UncoveredBox {
    pub bx: VerifyBox,
    pub depth: u32,
    pub best_min_acc: i128,
    pub threshold_acc: i128,
    pub weight_scale_den: i128,
}

/// Per-slab verification statistics.
#[derive(Debug, Clone)]
pub struct SlabStats {
    pub name: String,
    pub root_boxes: u64,
    pub verified_boxes: u64,
    pub pruned_outside_domain: u64,
    pub max_depth: u32,
    pub uncovered: Vec<UncoveredBox>,
    pub elapsed: Duration,
}

/// Complete verification summary across all slabs.
#[derive(Debug, Clone)]
pub struct VerificationReport {
    pub passed: bool,
    pub slabs: Vec<SlabStats>,
    pub total_verified_boxes: u64,
    pub total_pruned_boxes: u64,
    pub max_depth: u32,
    pub total_uncovered: usize,
    pub elapsed: Duration,
}

/// Configuration for the B&B verifier.
#[derive(Debug, Clone, Copy)]
pub struct VerifyConfig {
    pub max_depth: u32,
    /// Maximum uncovered boxes to record before stopping early per task.
    pub max_uncovered_report: usize,
    /// Print per-slab progress lines to stderr as each slab completes.
    pub verbose: bool,
}

impl Default for VerifyConfig {
    fn default() -> Self {
        Self {
            max_depth: 48,
            max_uncovered_report: 8,
            verbose: false,
        }
    }
}

/// Precomputed `t`-dependent tables shared across all `D_4` elements and segments in one box.
struct BoxPrecomp {
    t_arr: [i128; 2],
    dt_s: i128,
    dt2_s: i128,
    r_hi: [i128; 2],
    r_half_lo: [i128; 2],
    cap_lo: [i128; 2],
    cap_hi: [i128; 2],
    steep_half_lo: [i128; 2],
    r_sub_lo: [i128; 2],
    r_half_slope_lo: [i128; 2],
    ray_h0_eff: [[i128; 9]; 2],
    ray_h1_eff: [[i128; 9]; 2],
    c_clamp: i128,
}

impl BoxPrecomp {
    fn new(bx: &VerifyBox) -> Self {
        let t_arr = [bx.t0_s, bx.t1_s];
        let dt_s = bx.t1_s - bx.t0_s;
        let dt2_s = div_ceil(dt_s * dt_s, SCALE);

        let mut r_lo = [0i128; 2];
        let mut r_hi = [0i128; 2];
        let mut r_half_lo = [0i128; 2];
        let mut cap_lo = [0i128; 2];
        let mut cap_hi = [0i128; 2];
        let mut steep_half_lo = [0i128; 2];
        let mut r_sub_lo = [0i128; 2];
        let mut r_half_slope_lo = [0i128; 2];

        for it in 0..2 {
            let (rl, rh) = sqrt_one_plus_t2(t_arr[it]);
            r_lo[it] = rl;
            r_hi[it] = rh;
            r_half_lo[it] = div_floor(rl, 2);
            let (cl, ch) = circumradius_bounds(t_arr[it]);
            cap_lo[it] = cl;
            cap_hi[it] = ch;
            if t_arr[it] > 0 {
                steep_half_lo[it] = div_floor(rl * SCALE, 2 * t_arr[it]);
            }
            // Step 6 bounds:
            // (r - 1)/(2t) >= (1 - 2^-16) * t / 4 = 65535 * t / 262144
            r_sub_lo[it] = div_floor(65535 * t_arr[it], 262144);
            // (R - 1/2)/t >= 1/2 - 65*t / 256
            r_half_slope_lo[it] = (SCALE / 2) - div_ceil(65 * t_arr[it], 256);
        }

        // Ray curvature penalties: c_ray(k) = (RAY_LEN100[k] / (100 * A9[k])) * min(2*t1, 65/100)
        // penalty = c_ray(k) * dt^2 / 8
        let bend_s = (2 * bx.t1_s).min(div_ceil(65 * SCALE, 100));
        let b_dt2_s = div_ceil(bend_s * dt2_s, SCALE);
        let mut ray_h0_eff = [[0i128; 9]; 2];
        let mut ray_h1_eff = [[0i128; 9]; 2];
        for k in 1..=7 {
            let pen_k = div_ceil(RAY_LEN100[k] * b_dt2_s, 800 * A9[k]);
            for it in 0..2 {
                let (h0, h1) = ray_half_width_lo(A9[k], B9[k], t_arr[it], r_hi[it]);
                ray_h0_eff[it][k] = h0 - pen_k;
                ray_h1_eff[it][k] = h1 - pen_k;
            }
        }

        let c_clamp = if bx.is_step6 {
            16
        } else {
            64i128.max(div_ceil(16 * SCALE, bx.t1_s))
        };

        BoxPrecomp {
            t_arr,
            dt_s,
            dt2_s,
            r_hi,
            r_half_lo,
            cap_lo,
            cap_hi,
            steep_half_lo,
            r_sub_lo,
            r_half_slope_lo,
            ray_h0_eff,
            ray_h1_eff,
            c_clamp,
        }
    }
}

/// Reusable scratch buffer per worker thread to avoid heap allocation during B&B recursion.
struct EvalScratch {
    mixed_pieces: Vec<[i128; 8]>,
}

impl EvalScratch {
    fn new() -> Self {
        Self {
            mixed_pieces: Vec::with_capacity(64),
        }
    }
}

/// Result of evaluating a single 3D box.
struct EvalResult {
    certified: bool,
    best_acc: [i128; 8],
    best_min_acc: i128,
    /// Total axis sensitivity from mixed-sign pieces (`[x_sens, y_sens, t_sens]`).
    mixed_sens: [i128; 3],
    /// Weighted sum of active steep/flat curvature penalties that actually tightened an interval.
    active_t_curv_loss: i128,
}

#[inline]
fn weighted_contrib(len_s: i128, w_lo: i128, w_hi: i128) -> i128 {
    if len_s >= 0 {
        len_s * w_lo
    } else {
        len_s * w_hi
    }
}

#[inline]
fn min8(a: &[i128; 8]) -> i128 {
    let mut m = a[0];
    for &v in &a[1..] {
        if v < m {
            m = v;
        }
    }
    m
}

/// Evaluate a sound 8-corner concave lower bound on `W(x, y, t)` over `bx`.
fn evaluate_box(cw: &CompiledWitness, bx: &VerifyBox, scratch: &mut EvalScratch) -> EvalResult {
    let pre = BoxPrecomp::new(bx);
    scratch.mixed_pieces.clear();

    // Evaluate x and y corners at (ix, it) and (iy, it).
    let mut x_lo = [[0i128; 2]; 2];
    let mut x_hi = [[0i128; 2]; 2];
    let mut y_lo = [[0i128; 2]; 2];
    let mut y_hi = [[0i128; 2]; 2];
    for it in 0..2 {
        for i in 0..2 {
            let (xa, xb) = bx.x.edge(i);
            let (xl, xh) = AffineInterval::eval_edge(xa, xb, pre.t_arr[it]);
            x_lo[i][it] = xl;
            x_hi[i][it] = xh;
            let (ya, yb) = bx.y.edge(i);
            let (yl, yh) = AffineInterval::eval_edge(ya, yb, pre.t_arr[it]);
            y_lo[i][it] = yl;
            y_hi[i][it] = yh;
        }
    }

    let mut acc_nonneg = [0i128; 8];
    let mut acc_sumpos = [0i128; 8];
    let mut acc_pos_cap = [0i128; 8];
    let mut active_t_curv_loss = 0i128;

    let r_max = pre.cap_hi[1];
    let r1_half_hi = div_ceil(pre.r_hi[1], 2);

    for g in &D4_ELEMENTS {
        // Compute (u_lo, u_hi) and (v_lo, v_hi) at all 8 corners `c = ix + 2*iy + 4*it`.
        let mut u_lo = [0i128; 8];
        let mut u_hi = [0i128; 8];
        let mut v_lo = [0i128; 8];
        let mut v_hi = [0i128; 8];
        let mut u_min = i128::MAX;
        let mut u_max = i128::MIN;
        let mut v_min = i128::MAX;
        let mut v_max = i128::MIN;

        for it in 0..2 {
            for iy in 0..2 {
                for ix in 0..2 {
                    let c = ix + (iy << 1) + (it << 2);
                    let (ru_lo, ru_hi, rv_lo, rv_hi) = if g.swapped {
                        (y_lo[iy][it], y_hi[iy][it], x_lo[ix][it], x_hi[ix][it])
                    } else {
                        (x_lo[ix][it], x_hi[ix][it], y_lo[iy][it], y_hi[iy][it])
                    };
                    let (ul, uh) = if g.flip_u {
                        (cw.side_lo - ru_hi, cw.side_hi - ru_lo)
                    } else {
                        (ru_lo, ru_hi)
                    };
                    let (vl, vh) = if g.flip_v {
                        (cw.side_lo - rv_hi, cw.side_hi - rv_lo)
                    } else {
                        (rv_lo, rv_hi)
                    };
                    u_lo[c] = ul;
                    u_hi[c] = uh;
                    v_lo[c] = vl;
                    v_hi[c] = vh;
                    if ul < u_min { u_min = ul; }
                    if uh > u_max { u_max = uh; }
                    if vl < v_min { v_min = vl; }
                    if vh > v_max { v_max = vh; }
                }
            }
        }

        // Exact v(iv, t) = v0(iv) + beta(iv) * t parameters for iv in {0, 1}.
        let v_int = if g.swapped { bx.x } else { bx.y };
        let mut v0_lo = [0i128; 2];
        let mut v0_hi = [0i128; 2];
        let mut v_beta = [0i128; 2];
        for iv in 0..2 {
            let (va, vb) = v_int.edge(iv);
            if g.flip_v {
                v0_lo[iv] = cw.side_lo - va;
                v0_hi[iv] = cw.side_hi - va;
                v_beta[iv] = -vb;
            } else {
                v0_lo[iv] = va;
                v0_hi[iv] = va;
                v_beta[iv] = vb;
            }
        }

        // Precompute box-constant flat curvature penalties for this `g`.
        let (c_hi_beta, c_lo_beta) = if !g.is_odd {
            // Even: -d(t)*t = -d0*t + beta*t^2 -> second deriv = +2*beta.
            (
                2 * 0i128.max(v_beta[0]).max(v_beta[1]),
                2 * 0i128.max(-v_beta[0]).max(-v_beta[1]),
            )
        } else {
            // Odd: +d(t)*t = +d0*t - beta*t^2 -> second deriv = -2*beta.
            (
                2 * 0i128.max(-v_beta[0]).max(-v_beta[1]),
                2 * 0i128.max(v_beta[0]).max(v_beta[1]),
            )
        };
        let pen_flat_hi = div_ceil((SCALE / 2 + c_hi_beta) * pre.dt2_s, 8 * SCALE);
        let pen_flat_lo = div_ceil((SCALE / 2 + c_lo_beta) * pre.dt2_s, 8 * SCALE);

        // Height band pre-filter: only segments with `h_hi > v_min - r_max` and `h_lo < v_max + r_max`.
        let active_segs = cw.segments_in_height_band(v_min - r_max, v_max + r_max);
        let u_lo_band = u_min - r_max;
        let u_hi_band = u_max + r_max;

        for seg in active_segs {
            if seg.b_lo <= u_lo_band || seg.a_hi >= u_hi_band {
                continue;
            }
            eval_segment_for_g(
                cw,
                bx,
                &pre,
                g,
                seg,
                &u_lo,
                &u_hi,
                &v_lo,
                &v_hi,
                &v0_lo,
                &v0_hi,
                &v_beta,
                pen_flat_hi,
                pen_flat_lo,
                r1_half_hi,
                &mut acc_nonneg,
                &mut acc_sumpos,
                &mut acc_pos_cap,
                &mut active_t_curv_loss,
                &mut scratch.mixed_pieces,
            );
        }
    }

    let min_nonneg = min8(&acc_nonneg);
    if min_nonneg >= cw.threshold_acc {
        return EvalResult {
            certified: true,
            best_acc: acc_nonneg,
            best_min_acc: min_nonneg,
            mixed_sens: [0; 3],
            active_t_curv_loss: 0,
        };
    }

    let min_sumpos = min8(&acc_sumpos);
    if min_sumpos >= cw.threshold_acc {
        return EvalResult {
            certified: true,
            best_acc: acc_sumpos,
            best_min_acc: min_sumpos,
            mixed_sens: [0; 3],
            active_t_curv_loss: 0,
        };
    }

    let (mut best_acc, mut best_min) = if min_sumpos > min_nonneg {
        (acc_sumpos, min_sumpos)
    } else {
        (acc_nonneg, min_nonneg)
    };

    // If upper bound of positive contributions cannot reach threshold, no subset of mixed pieces can.
    if min8(&acc_pos_cap) >= cw.threshold_acc && !scratch.mixed_pieces.is_empty() {
        // Greedy subset selection starting from `acc_nonneg`: sound because ANY subset of pieces
        // yields a valid concave lower bound!
        let mut cur = acc_nonneg;
        let mut cur_min = min_nonneg;
        let mut used = vec![false; scratch.mixed_pieces.len()];
        for _ in 0..scratch.mixed_pieces.len().min(32) {
            let mut best_idx = None;
            let mut best_next_min = cur_min;
            for (idx, contrib) in scratch.mixed_pieces.iter().enumerate() {
                if used[idx] {
                    continue;
                }
                let mut cand_min = i128::MAX;
                for c in 0..8 {
                    let v = cur[c] + contrib[c];
                    if v < cand_min {
                        cand_min = v;
                    }
                }
                if cand_min > best_next_min {
                    best_next_min = cand_min;
                    best_idx = Some(idx);
                }
            }
            if let Some(idx) = best_idx {
                used[idx] = true;
                for c in 0..8 {
                    cur[c] += scratch.mixed_pieces[idx][c];
                }
                cur_min = best_next_min;
                if cur_min > best_min {
                    best_min = cur_min;
                    best_acc = cur;
                }
                if cur_min >= cw.threshold_acc {
                    return EvalResult {
                        certified: true,
                        best_acc: cur,
                        best_min_acc: cur_min,
                        mixed_sens: [0; 3],
                        active_t_curv_loss: 0,
                    };
                }
            } else {
                break;
            }
        }
    }

    // Compute per-axis sensitivity across mixed-sign pieces to guide bisection straight onto
    // piece-transition boundaries.
    let mut mixed_sens = [0i128; 3];
    for m in &scratch.mixed_pieces {
        let mut mx = 0i128;
        let mut my = 0i128;
        let mut mt = 0i128;
        for it in 0..2 {
            for iy in 0..2 {
                let d = (m[1 + (iy << 1) + (it << 2)] - m[(iy << 1) + (it << 2)]).abs();
                if d > mx { mx = d; }
            }
        }
        for it in 0..2 {
            for ix in 0..2 {
                let d = (m[ix + 2 + (it << 2)] - m[ix + (it << 2)]).abs();
                if d > my { my = d; }
            }
        }
        for iy in 0..2 {
            for ix in 0..2 {
                let d = (m[ix + (iy << 1) + 4] - m[ix + (iy << 1)]).abs();
                if d > mt { mt = d; }
            }
        }
        mixed_sens[0] += mx;
        mixed_sens[1] += my;
        mixed_sens[2] += mt;
    }

    EvalResult {
        certified: false,
        best_acc,
        best_min_acc: best_min,
        mixed_sens,
        active_t_curv_loss,
    }
}

#[allow(clippy::too_many_arguments)]
#[inline]
fn eval_segment_for_g(
    cw: &CompiledWitness,
    bx: &VerifyBox,
    pre: &BoxPrecomp,
    g: &D4Element,
    seg: &CompiledSegment,
    u_lo: &[i128; 8],
    u_hi: &[i128; 8],
    v_lo: &[i128; 8],
    v_hi: &[i128; 8],
    v0_lo: &[i128; 2],
    v0_hi: &[i128; 2],
    v_beta: &[i128; 2],
    pen_flat_hi: i128,
    pen_flat_lo: i128,
    r1_half_hi: i128,
    acc_nonneg: &mut [i128; 8],
    acc_sumpos: &mut [i128; 8],
    acc_pos_cap: &mut [i128; 8],
    active_t_curv_loss: &mut i128,
    mixed_pieces: &mut Vec<[i128; 8]>,
) {
    // Check if Step 6 steep bound applies on this (box, g, seg).
    let mut use_step6_steep = false;
    let mut a_pos_lo = [0i128; 2];
    let mut a_neg_lo = [0i128; 2];
    if bx.is_step6 {
        let half_s = SCALE / 2;
        for iv in 0..2 {
            a_pos_lo[iv] = seg.h_lo + half_s - v0_hi[iv];
            a_neg_lo[iv] = v0_lo[iv] - (seg.h_hi - half_s);
        }
        if a_pos_lo[0] >= 0 && a_pos_lo[1] >= 0 && a_neg_lo[0] >= 0 && a_neg_lo[1] >= 0 {
            use_step6_steep = true;
        } else if bx.t0_s == 0 {
            // Cannot evaluate 1/t at t0 = 0 when A_+ < 0 or A_- < 0; soundly omit this piece.
            return;
        }
    }

    // 1. Initialize claim interval [lo, hi] from [a, b] and (for non-zero shift) axis (1, 0).
    let mut lo = [seg.a_hi; 8];
    let mut hi = [seg.b_lo; 8];
    if !seg.is_zero {
        for it in 0..2 {
            let cap = pre.cap_lo[it];
            let base = it << 2;
            for k in 0..4 {
                let c = base + k;
                let lx = u_hi[c] - cap;
                let hx = u_lo[c] + cap;
                if lx > lo[c] { lo[c] = lx; }
                if hx < hi[c] { hi[c] = hx; }
            }
        }
    }

    // 2. Flat normal constraint `(+-1, t)`.
    let mut ff_lo = [0i128; 2];
    let mut ff_hi = [0i128; 2];
    if !seg.is_zero {
        let f_arr = if g.is_odd { &seg.f_neg_num } else { &seg.f_pos_num };
        let fk = bx.cone.flat_cone_idx();
        for it in 0..2 {
            let (fl, fh) = eval_cone_bounds(f_arr, cw.shift_denom, fk, SCALE, pre.t_arr[it]);
            ff_lo[it] = fl;
            ff_hi[it] = fh;
        }
    }

    let mut d_lo_arr = [0i128; 8];
    let mut d_hi_arr = [0i128; 8];
    for it in 0..2 {
        let t_s = pre.t_arr[it];
        let rh = pre.r_half_lo[it];
        let base = it << 2;
        for k in 0..4 {
            let c = base + k;
            let dl = seg.h_lo - v_hi[c];
            let dh = seg.h_hi - v_lo[c];
            d_lo_arr[c] = dl;
            d_hi_arr[c] = dh;

            let (dt_lo, dt_hi) = if t_s == 0 {
                (0, 0)
            } else {
                (div_floor(dl * t_s, SCALE), div_ceil(dh * t_s, SCALE))
            };
            let (fl, fh) = if !g.is_odd {
                (
                    u_hi[c] - dt_lo - ff_lo[it] - rh + pen_flat_lo,
                    u_lo[c] - dt_hi - ff_hi[it] + rh - pen_flat_hi,
                )
            } else {
                (
                    u_hi[c] + dt_hi + ff_hi[it] - rh + pen_flat_lo,
                    u_lo[c] + dt_lo + ff_lo[it] + rh - pen_flat_hi,
                )
            };
            if fl > lo[c] { lo[c] = fl; }
            if fh < hi[c] { hi[c] = fh; }
        }
    }

    // 3. Steep normal constraint `(+-t, 1)`.
    let mut piece_t_pen_bound = 0i128;
    if use_step6_steep {
        let (f7_lo, f7_hi) = if g.is_odd {
            (seg.f_pos7_lo, seg.f_pos7_hi)
        } else {
            (seg.f_neg7_lo, seg.f_neg7_hi)
        };
        let mut s_pos = [[0i128; 2]; 2]; // [iv][it]
        let mut s_neg = [[0i128; 2]; 2];
        for iv in 0..2 {
            let ap = div_floor(a_pos_lo[iv] * SCALE, bx.t1_s) - v_beta[iv];
            let an = div_floor(a_neg_lo[iv] * SCALE, bx.t1_s) + v_beta[iv];
            for it in 0..2 {
                s_pos[iv][it] = ap + pre.r_sub_lo[it];
                s_neg[iv][it] = an + pre.r_sub_lo[it];
            }
        }
        for it in 0..2 {
            for iy in 0..2 {
                for ix in 0..2 {
                    let c = ix + (iy << 1) + (it << 2);
                    let iv = if g.swapped { ix } else { iy };
                    let (sl, sh) = if !g.is_odd {
                        (
                            u_hi[c] + f7_hi - s_neg[iv][it],
                            u_lo[c] + f7_lo + s_pos[iv][it],
                        )
                    } else {
                        (
                            u_hi[c] - f7_lo - s_pos[iv][it],
                            u_lo[c] - f7_hi + s_neg[iv][it],
                        )
                    };
                    if sl > lo[c] { lo[c] = sl; }
                    if sh < hi[c] { hi[c] = sh; }
                }
            }
        }
    } else {
        // Regular steep bound (requires t0_s > 0).
        let mut f0_lo = 0i128;
        let mut f0_hi = 0i128;
        let mut fs_lo = [0i128; 2];
        let mut fs_hi = [0i128; 2];
        if !seg.is_zero {
            let f_arr = if g.is_odd { &seg.f_pos_num } else { &seg.f_neg_num };
            let (i0l, i0h) = steep_intercept_bounds(f_arr, cw.shift_denom, bx.cone);
            f0_lo = i0l;
            f0_hi = i0h;
            let sk = bx.cone.steep_cone_idx();
            for it in 0..2 {
                let (fl, fh) = eval_cone_bounds(f_arr, cw.shift_denom, sk, pre.t_arr[it], SCALE);
                fs_lo[it] = fl;
                fs_hi[it] = fh;
            }
        }

        let d0_min = (seg.h_lo - v0_hi[0]).min(seg.h_lo - v0_hi[1]);
        let d0_max = (seg.h_hi - v0_lo[0]).max(seg.h_hi - v0_lo[1]);
        let (n_hi, n_lo) = if !g.is_odd {
            (
                (d0_max + f0_hi + r1_half_hi).max(0),
                (-(d0_min + f0_lo) + r1_half_hi).max(0),
            )
        } else {
            (
                (-(d0_min + f0_lo) + r1_half_hi).max(0),
                (d0_max + f0_hi + r1_half_hi).max(0),
            )
        };
        let pen_steep_hi = steep_penalty_ceil(n_hi, pre.dt_s, bx.t0_s);
        let pen_steep_lo = steep_penalty_ceil(n_lo, pre.dt_s, bx.t0_s);

        let mut steep_lo_hit = false;
        let mut steep_hi_hit = false;
        for it in 0..2 {
            let t_s = pre.t_arr[it];
            let shalf = pre.steep_half_lo[it];
            let base = it << 2;
            for k in 0..4 {
                let c = base + k;
                let num_lo = d_lo_arr[c] + fs_lo[it];
                let num_hi = d_hi_arr[c] + fs_hi[it];
                let q_lo = div_floor(num_lo * SCALE, t_s);
                let q_hi = div_ceil(num_hi * SCALE, t_s);
                let (sl, sh) = if !g.is_odd {
                    (
                        u_hi[c] + q_hi - shalf + pen_steep_lo,
                        u_lo[c] + q_lo + shalf - pen_steep_hi,
                    )
                } else {
                    (
                        u_hi[c] - q_lo - shalf + pen_steep_lo,
                        u_lo[c] - q_hi + shalf - pen_steep_hi,
                    )
                };
                if sl > lo[c] {
                    lo[c] = sl;
                    steep_lo_hit = true;
                }
                if sh < hi[c] {
                    hi[c] = sh;
                    steep_hi_hit = true;
                }
            }
        }
        if steep_lo_hit {
            piece_t_pen_bound += pen_steep_lo.min(seg.b_lo - seg.a_hi);
        }
        if steep_hi_hit {
            piece_t_pen_bound += pen_steep_hi.min(seg.b_lo - seg.a_hi);
        }
    }

    // Early exit: if hi <= lo at all 8 corners before even checking 14 rays, skip!
    let mut any_pos = false;
    for c in 0..8 {
        if hi[c] > lo[c] {
            any_pos = true;
            break;
        }
    }
    if !any_pos {
        if piece_t_pen_bound > 0 {
            *active_t_curv_loss += piece_t_pen_bound * seg.w_lo;
        }
        return;
    }

    // 4. 14-Ray constraints (only when shifts are non-zero).
    if !seg.is_zero {
        for k in 1..=7 {
            let ak = A9[k];
            let bk = B9[k];
            let fp_lo = seg.f_pos_div_a_lo[k];
            let fp_hi = seg.f_pos_div_a_hi[k];
            let fn_lo = seg.f_neg_div_a_lo[k];
            let fn_hi = seg.f_neg_div_a_hi[k];
            for it in 0..2 {
                let (hp, hn) = if g.is_odd {
                    (pre.ray_h1_eff[it][k], pre.ray_h0_eff[it][k])
                } else {
                    (pre.ray_h0_eff[it][k], pre.ray_h1_eff[it][k])
                };
                let base = it << 2;
                for j in 0..4 {
                    let c = base + j;
                    let db_lo = div_floor(d_lo_arr[c] * bk, ak);
                    let db_hi = div_ceil(d_hi_arr[c] * bk, ak);

                    // Positive ray (A_k, B_k): u - (d*B_k + f_pos[k])/A_k +/- hp
                    let hi_p = u_lo[c] - db_hi - fp_hi + hp;
                    let lo_p = u_hi[c] - db_lo - fp_lo - hp;
                    // Negative ray (-A_k, B_k): u + (d*B_k + f_neg[k])/A_k +/- hn
                    let hi_n = u_lo[c] + db_lo + fn_lo + hn;
                    let lo_n = u_hi[c] + db_hi + fn_hi - hn;

                    if lo_p > lo[c] { lo[c] = lo_p; }
                    if lo_n > lo[c] { lo[c] = lo_n; }
                    if hi_p < hi[c] { hi[c] = hi_p; }
                    if hi_n < hi[c] { hi[c] = hi_n; }
                }
            }
        }
    }

    // 5. Compute raw lengths and apply crossing-margin clamp `C * meets` if `!seg.is_zero`.
    let mut len = [0i128; 8];
    for c in 0..8 {
        len[c] = hi[c] - lo[c];
    }

    if !seg.is_zero {
        let mut meets = [0i128; 8];
        let mut all_meets_pos = true;
        if use_step6_steep {
            let mut m_iv_it = [[0i128; 2]; 2];
            for iv in 0..2 {
                let ap = div_floor(a_pos_lo[iv] * SCALE, bx.t1_s) - v_beta[iv];
                let an = div_floor(a_neg_lo[iv] * SCALE, bx.t1_s) + v_beta[iv];
                for it in 0..2 {
                    let slope = pre.r_half_slope_lo[it];
                    m_iv_it[iv][it] = (ap + slope).min(an + slope);
                }
            }
            for it in 0..2 {
                for iy in 0..2 {
                    for ix in 0..2 {
                        let c = ix + (iy << 1) + (it << 2);
                        let iv = if g.swapped { ix } else { iy };
                        let mv = m_iv_it[iv][it];
                        meets[c] = mv;
                        if mv <= 0 {
                            all_meets_pos = false;
                        }
                    }
                }
            }
        } else {
            for it in 0..2 {
                let cap = pre.cap_lo[it];
                let base = it << 2;
                for j in 0..4 {
                    let c = base + j;
                    let mv = (cap - d_hi_arr[c]).min(cap + d_lo_arr[c]);
                    meets[c] = mv;
                    if mv <= 0 {
                        all_meets_pos = false;
                    }
                }
            }
        }

        if !all_meets_pos {
            let c_clamp = pre.c_clamp;
            for c in 0..8 {
                let bound = c_clamp * meets[c];
                if bound < len[c] {
                    len[c] = bound;
                }
            }
        }
    }

    // 6. Accumulate into 8-corner concave lower bounds.
    let mut has_pos = false;
    let mut all_ge_zero = true;
    let mut sum = 0i128;
    for &v in &len {
        if v > 0 {
            has_pos = true;
        }
        if v < 0 {
            all_ge_zero = false;
        }
        sum += v;
    }
    if !has_pos {
        return;
    }

    let w_lo = seg.w_lo;
    let w_hi = seg.w_hi;
    if piece_t_pen_bound > 0 {
        *active_t_curv_loss += piece_t_pen_bound * w_lo;
    }
    let mut contrib = [0i128; 8];
    for c in 0..8 {
        let wc = weighted_contrib(len[c], w_lo, w_hi);
        contrib[c] = wc;
        if wc > 0 {
            acc_pos_cap[c] += wc;
        }
    }

    if all_ge_zero {
        for c in 0..8 {
            acc_nonneg[c] += contrib[c];
            acc_sumpos[c] += contrib[c];
        }
    } else {
        if sum > 0 {
            for c in 0..8 {
                acc_sumpos[c] += contrib[c];
            }
        }
        mixed_pieces.push(contrib);
    }
}

/// Check if a regular-slab box lies strictly outside `[R(t), L/2]^2` (i.e. `x_hi(t) < R(t)` or
/// `y_hi(t) < R(t)` for all `t in [t0, t1]`). Since `R(t) - x_hi(t)` is concave, checking both
/// endpoints `t0` and `t1` is 100% sound.
fn is_outside_domain(bx: &VerifyBox) -> bool {
    if bx.is_step6 {
        return false;
    }
    let (r0_lo, _) = circumradius_bounds(bx.t0_s);
    let (r1_lo, _) = circumradius_bounds(bx.t1_s);
    let (_, xhi0) = AffineInterval::eval_edge(bx.x.a1, bx.x.b1, bx.t0_s);
    let (_, xhi1) = AffineInterval::eval_edge(bx.x.a1, bx.x.b1, bx.t1_s);
    if xhi0 < r0_lo && xhi1 < r1_lo {
        return true;
    }
    let (_, yhi0) = AffineInterval::eval_edge(bx.y.a1, bx.y.b1, bx.t0_s);
    let (_, yhi1) = AffineInterval::eval_edge(bx.y.a1, bx.y.b1, bx.t1_s);
    if yhi0 < r0_lo && yhi1 < r1_lo {
        return true;
    }
    false
}

/// Re-tighten lower boundary edges `(a0, b0)` to the exact lower chord of `R(t)` on `[t0, t1]`
/// after a `t`-bisection. Sound because `R_lin_child(t) <= R(t)` on `[t0, t1]`.
fn tighten_boundary_after_t_split(mut bx: VerifyBox) -> VerifyBox {
    if bx.is_step6 {
        return bx;
    }
    let (a_r, b_r) = circumradius_lower_chord(bx.t0_s, bx.t1_s);
    let (_, r_end0_hi) = AffineInterval::eval_edge(a_r, b_r, bx.t0_s);
    let (_, r_end1_hi) = AffineInterval::eval_edge(a_r, b_r, bx.t1_s);

    if bx.x.is_lower_boundary {
        let (xhi0_lo, _) = AffineInterval::eval_edge(bx.x.a1, bx.x.b1, bx.t0_s);
        let (xhi1_lo, _) = AffineInterval::eval_edge(bx.x.a1, bx.x.b1, bx.t1_s);
        if r_end0_hi <= xhi0_lo && r_end1_hi <= xhi1_lo {
            bx.x.a0 = a_r;
            bx.x.b0 = b_r;
        }
    }
    if bx.y.is_lower_boundary {
        let (yhi0_lo, _) = AffineInterval::eval_edge(bx.y.a1, bx.y.b1, bx.t0_s);
        let (yhi1_lo, _) = AffineInterval::eval_edge(bx.y.a1, bx.y.b1, bx.t1_s);
        if r_end0_hi <= yhi0_lo && r_end1_hi <= yhi1_lo {
            bx.y.a0 = a_r;
            bx.y.b0 = b_r;
        }
    }
    bx
}

/// Choose bisection axis (`0 = x`, `1 = y`, `2 = t`) for an uncertified box.
fn choose_split_axis(
    bx: &VerifyBox,
    acc: &[i128; 8],
    mixed_sens: &[i128; 3],
    active_t_curv_loss: i128,
) -> Option<u8> {
    let can_x = bx.x.can_bisect();
    let can_y = bx.y.can_bisect();
    let can_t = bx.t1_s - bx.t0_s >= 2;
    if !can_x && !can_y && !can_t {
        return None;
    }

    // Corner spreads of `acc` along each axis.
    let mut sx = 0i128;
    let mut sy = 0i128;
    let mut st = 0i128;
    for it in 0..2 {
        for iy in 0..2 {
            let d = (acc[1 + (iy << 1) + (it << 2)] - acc[(iy << 1) + (it << 2)]).abs();
            if d > sx { sx = d; }
        }
    }
    for it in 0..2 {
        for ix in 0..2 {
            let d = (acc[ix + 2 + (it << 2)] - acc[ix + (it << 2)]).abs();
            if d > sy { sy = d; }
        }
    }
    for iy in 0..2 {
        for ix in 0..2 {
            let d = (acc[ix + (iy << 1) + 4] - acc[ix + (iy << 1)]).abs();
            if d > st { st = d; }
        }
    }

    // Total sensitivity per axis (all in the exact same accumulator units!):
    // - `sx/sy/st`: variation of certified lower bound across corners
    // - `2 * mixed_sens`: piece-transition sensitivity (drops by ~2x on splitting that axis)
    // - `2 * active_t_curv_loss`: actual binding steep-curvature penalty (drops by ~4x on splitting t!)
    let sens_x = if can_x { sx + 2 * mixed_sens[0] } else { -1 };
    let sens_y = if can_y { sy + 2 * mixed_sens[1] } else { -1 };
    let sens_t = if can_t { st + 2 * mixed_sens[2] + 2 * active_t_curv_loss } else { -1 };

    let max_sens = sens_x.max(sens_y).max(sens_t);
    if max_sens > 0 {
        if sens_t >= sens_x && sens_t >= sens_y {
            return Some(2);
        } else if sens_x >= sens_y {
            return Some(0);
        } else {
            return Some(1);
        }
    }

    // Fallback when all corner spreads and curvature losses are zero: split largest geometric width.
    let dt = bx.t1_s - bx.t0_s;
    let wx = if can_x { bx.x.split_metric(bx.t0_s, bx.t1_s, bx.is_step6) } else { -1 };
    let wy = if can_y { bx.y.split_metric(bx.t0_s, bx.t1_s, bx.is_step6) } else { -1 };
    let wt = if can_t { dt } else { -1 };

    if wt >= wx && wt >= wy {
        Some(2)
    } else if wx >= wy {
        Some(0)
    } else {
        Some(1)
    }
}

/// Local statistics accumulated for one root task.
struct TaskStats {
    verified: u64,
    pruned: u64,
    max_depth: u32,
    uncovered: Vec<UncoveredBox>,
}

/// Verify one root box iteratively with an explicit DFS stack.
fn verify_root_box(cw: &CompiledWitness, root: VerifyBox, cfg: VerifyConfig) -> TaskStats {
    let mut scratch = EvalScratch::new();
    let mut stack: Vec<(VerifyBox, u32)> = Vec::with_capacity(64);
    stack.push((root, 0));

    let mut stats = TaskStats {
        verified: 0,
        pruned: 0,
        max_depth: 0,
        uncovered: Vec::new(),
    };

    while let Some((bx, depth)) = stack.pop() {
        if depth > stats.max_depth {
            stats.max_depth = depth;
        }
        if is_outside_domain(&bx) {
            stats.pruned += 1;
            continue;
        }

        let res = evaluate_box(cw, &bx, &mut scratch);
        if res.certified {
            stats.verified += 1;
            continue;
        }

        if depth >= cfg.max_depth {
            if stats.uncovered.len() < cfg.max_uncovered_report {
                stats.uncovered.push(UncoveredBox {
                    bx,
                    depth,
                    best_min_acc: res.best_min_acc,
                    threshold_acc: cw.threshold_acc,
                    weight_scale_den: cw.weight_scale_den,
                });
            }
            if stats.uncovered.len() >= cfg.max_uncovered_report {
                return stats;
            }
            continue;
        }

        match choose_split_axis(&bx, &res.best_acc, &res.mixed_sens, res.active_t_curv_loss) {
            Some(0) => {
                let (xl, xr) = bx.x.bisect();
                stack.push((VerifyBox { x: xr, ..bx }, depth + 1));
                stack.push((VerifyBox { x: xl, ..bx }, depth + 1));
            }
            Some(1) => {
                let (yl, yr) = bx.y.bisect();
                stack.push((VerifyBox { y: yr, ..bx }, depth + 1));
                stack.push((VerifyBox { y: yl, ..bx }, depth + 1));
            }
            Some(2) => {
                let t_mid = div_floor(bx.t0_s + bx.t1_s, 2);
                let left = tighten_boundary_after_t_split(VerifyBox { t1_s: t_mid, ..bx });
                let right = tighten_boundary_after_t_split(VerifyBox { t0_s: t_mid, ..bx });
                stack.push((right, depth + 1));
                stack.push((left, depth + 1));
            }
            _ => {
                if stats.uncovered.len() < cfg.max_uncovered_report {
                    stats.uncovered.push(UncoveredBox {
                        bx,
                        depth,
                        best_min_acc: res.best_min_acc,
                        threshold_acc: cw.threshold_acc,
                        weight_scale_den: cw.weight_scale_den,
                    });
                }
            }
        }
    }

    stats
}

/// Build the exact 1D Step 6 chart partition of `[R(t), half_side_hi]` for `t in (0, t_small]`.
/// Returns `(t_small, charts_1d)`.
pub fn build_step6_1d_charts(cw: &CompiledWitness) -> (i128, Vec<AffineInterval>) {
    let half_s = SCALE / 2;
    let crits = &cw.critical_heights;
    assert!(!crits.is_empty() && crits[0] == half_s);

    // Choose largest power-of-two `t_small <= 1/128` such that all near-critical strips are disjoint
    // and the top strip does not cross `half_side_hi`.
    let mut t_small = SCALE / 128;
    let mut min_gap = i128::MAX;
    for pair in crits.windows(2) {
        let g = pair[1] - pair[0];
        if g < min_gap {
            min_gap = g;
        }
    }
    let last_c = *crits.last().unwrap();
    let top_gap = if last_c < cw.half_side_hi {
        cw.half_side_hi - last_c
    } else {
        i128::MAX
    };
    while (min_gap < 2 * t_small || top_gap < t_small) && t_small > 4 {
        t_small /= 2;
    }

    // Sound lower slope `s_min <= (R(t) - 1/2) / t` for all `t in (0, t_small]`:
    // `(R(t) - 1/2)/t >= 1/2 - 65*t/256 >= 1/2 - 65*t_small/256`.
    let s_min = half_s - div_ceil(65 * t_small, 256);

    let mut charts = Vec::new();
    // Right near-critical chart at `c = 1/2`: `[1/2 + s_min*t, 1/2 + t]`.
    if half_s < cw.half_side_hi {
        charts.push(AffineInterval {
            a0: half_s,
            b0: s_min,
            a1: half_s,
            b1: SCALE,
            is_lower_boundary: false,
        });
    } else {
        // Degenerate case L <= 1 (nothing in [R(t), L/2]).
        return (t_small, charts);
    }

    for pair in crits.windows(2) {
        let c_prev = pair[0];
        let c_next = pair[1];
        // Gap chart `[c_prev + t, c_next - t]`.
        charts.push(AffineInterval {
            a0: c_prev,
            b0: SCALE,
            a1: c_next,
            b1: -SCALE,
            is_lower_boundary: false,
        });
        // Left near-critical chart `[c_next - t, c_next]`.
        charts.push(AffineInterval {
            a0: c_next,
            b0: -SCALE,
            a1: c_next,
            b1: 0,
            is_lower_boundary: false,
        });
        // Right near-critical chart `[c_next, c_next + t]` (only if strictly below `half_side_hi`).
        if c_next < cw.half_side_hi {
            charts.push(AffineInterval {
                a0: c_next,
                b0: 0,
                a1: c_next,
                b1: SCALE,
                is_lower_boundary: false,
            });
        }
    }

    // Top gap chart `[last_c + t, half_side_hi]` if `last_c < half_side_hi`.
    if last_c < cw.half_side_hi {
        charts.push(AffineInterval {
            a0: last_c,
            b0: SCALE,
            a1: cw.half_side_hi,
            b1: 0,
            is_lower_boundary: false,
        });
    }

    // Runtime soundness self-audit: exact edge-to-edge coverage with ZERO gaps!
    assert!(!charts.is_empty());
    assert_eq!(charts[0].a0, half_s);
    assert!(charts[0].b0 <= s_min);
    for pair in charts.windows(2) {
        assert_eq!(pair[0].a1, pair[1].a0, "Step 6 1D chart gap in a!");
        assert_eq!(pair[0].b1, pair[1].b0, "Step 6 1D chart gap in b!");
    }
    let last = charts.last().unwrap();
    assert!(last.a1 >= cw.half_side_hi && last.b1 >= 0, "Step 6 top edge below L/2!");
    for ch in &charts {
        let (l0, _) = AffineInterval::eval_edge(ch.a0, ch.b0, 0);
        let (_, h0) = AffineInterval::eval_edge(ch.a1, ch.b1, 0);
        let (l1, _) = AffineInterval::eval_edge(ch.a0, ch.b0, t_small);
        let (_, h1) = AffineInterval::eval_edge(ch.a1, ch.b1, t_small);
        assert!(l0 <= h0 && l1 <= h1, "Inverted Step 6 chart: {:?}", ch);
    }

    (t_small, charts)
}

/// Build an exact gap-free grid of root boxes for a regular slab `[t0_s, t1_s]`.
fn build_regular_slab_boxes(
    cw: &CompiledWitness,
    t0_s: i128,
    t1_s: i128,
    cone: SlopeCone,
    t_slices: usize,
    xy_splits: usize,
) -> Vec<VerifyBox> {
    let mut boxes = Vec::new();
    // Exact integer t-partition from t0_s to t1_s.
    let mut t_pts = Vec::with_capacity(t_slices + 1);
    for i in 0..=t_slices {
        let t = t0_s + ((t1_s - t0_s) * (i as i128)) / (t_slices as i128);
        t_pts.push(t);
    }
    assert_eq!(*t_pts.first().unwrap(), t0_s);
    assert_eq!(*t_pts.last().unwrap(), t1_s);

    for pair in t_pts.windows(2) {
        let a = pair[0];
        let b = pair[1];
        if a >= b {
            continue;
        }
        let (r0_lo, _) = circumradius_bounds(a);
        let (r1_lo, _) = circumradius_bounds(b);
        // If L/2 < R(t) on the entire t-slice, no unit square fits in [0, L]^2 at these slopes!
        if cw.half_side_hi < r0_lo && cw.half_side_hi < r1_lo {
            continue;
        }
        let (a_r, b_r) = circumradius_lower_chord(a, b);
        let (_, r1_hi) = circumradius_bounds(b);
        // Separate the narrow curved boundary strip `[R_lin(t), R_hi(b)]` from the pure
        // axis-aligned interior `[R_hi(b), L/2]` (where `b0 = b1 = 0`, zero drift and zero beta curvature!).
        let mut ints = Vec::new();
        if r1_hi < cw.half_side_hi {
            ints.push(AffineInterval {
                a0: a_r,
                b0: b_r,
                a1: r1_hi,
                b1: 0,
                is_lower_boundary: true,
            });
            let mut interior = vec![AffineInterval {
                a0: r1_hi,
                b0: 0,
                a1: cw.half_side_hi,
                b1: 0,
                is_lower_boundary: false,
            }];
            for _ in 0..xy_splits {
                let mut next = Vec::with_capacity(interior.len() * 2);
                for iv in interior {
                    if iv.can_bisect() {
                        let (l, r) = iv.bisect();
                        next.push(l);
                        next.push(r);
                    } else {
                        next.push(iv);
                    }
                }
                interior = next;
            }
            ints.extend(interior);
        } else {
            ints.push(AffineInterval {
                a0: a_r,
                b0: b_r,
                a1: cw.half_side_hi,
                b1: 0,
                is_lower_boundary: true,
            });
        }
        for &xi in &ints {
            for &yi in &ints {
                boxes.push(VerifyBox {
                    x: xi,
                    y: yi,
                    t0_s: a,
                    t1_s: b,
                    cone,
                    is_step6: false,
                });
            }
        }
    }
    boxes
}

/// Run a slab's root boxes in parallel using `rayon` and aggregate statistics.
fn run_slab(cw: &CompiledWitness, name: String, roots: Vec<VerifyBox>, cfg: VerifyConfig) -> SlabStats {
    let start = Instant::now();
    let root_boxes = roots.len() as u64;
    let results: Vec<TaskStats> = roots
        .into_par_iter()
        .map(|root| verify_root_box(cw, root, cfg))
        .collect();

    let mut verified_boxes = 0u64;
    let mut pruned_outside_domain = 0u64;
    let mut max_depth = 0u32;
    let mut uncovered = Vec::new();
    for r in results {
        verified_boxes += r.verified;
        pruned_outside_domain += r.pruned;
        if r.max_depth > max_depth {
            max_depth = r.max_depth;
        }
        for u in r.uncovered {
            if uncovered.len() < cfg.max_uncovered_report {
                uncovered.push(u);
            }
        }
    }

    let stats = SlabStats {
        name,
        root_boxes,
        verified_boxes,
        pruned_outside_domain,
        max_depth,
        uncovered,
        elapsed: start.elapsed(),
    };
    if cfg.verbose {
        let status = if stats.uncovered.is_empty() { "PASS" } else { "FAIL" };
        eprintln!(
            "  [{status}] {:<36} | roots: {:>7} | verified: {:>9} | pruned: {:>6} | max_depth: {:>2} | uncovered: {:>2} | {:.3}s",
            stats.name,
            stats.root_boxes,
            stats.verified_boxes,
            stats.pruned_outside_domain,
            stats.max_depth,
            stats.uncovered.len(),
            stats.elapsed.as_secs_f64()
        );
    }
    stats
}

/// Independently verify the complete 3D coverage condition `W(x, y, t) >= threshold` across all
/// `t in (0, 1]` and `x, y in [R(t), L/2]`.
pub fn verify_coverage(cw: &CompiledWitness, cfg: VerifyConfig) -> VerificationReport {
    let total_start = Instant::now();
    let mut slabs = Vec::new();

    // 1. Small-slope Step 6 slab `(0, t_small]`.
    let (t_small, charts_1d) = build_step6_1d_charts(cw);
    let mut step6_roots = Vec::with_capacity(charts_1d.len() * charts_1d.len());
    for &xi in &charts_1d {
        for &yi in &charts_1d {
            step6_roots.push(VerifyBox {
                x: xi,
                y: yi,
                t0_s: 0,
                t1_s: t_small,
                cone: SlopeCone::C0,
                is_step6: true,
            });
        }
    }
    let denom_small = SCALE / t_small;
    slabs.push(run_slab(
        cw,
        format!("Slab 0 (Step 6): (0, 1/{}]", denom_small),
        step6_roots,
        cfg,
    ));

    // Optional bridge regular slab if `t_small < 1/128`.
    let t_1_128 = SCALE / 128;
    if t_small < t_1_128 {
        let roots = build_regular_slab_boxes(cw, t_small, t_1_128, SlopeCone::C0, 4, 2);
        slabs.push(run_slab(
            cw,
            format!("Slab 0b (Regular): (1/{}, 1/128]", denom_small),
            roots,
            cfg,
        ));
    }

    // 2. Four standard regular slabs respecting all 14-ray cone boundaries.
    // Split Slab 1 geometrically at dyadic boundaries (1/128 -> 1/64 -> 1/32 -> 1/16 -> 1/8)
    // so the steep-curvature region near 1/128 is cleanly isolated from larger slopes.
    let regular_specs = [
        ("Slab 1a (Regular): (1/128, 1/64]", t_1_128,   SCALE / 64, SlopeCone::C0, 4, 2),
        ("Slab 1b (Regular): (1/64, 1/32]",  SCALE / 64, SCALE / 32, SlopeCone::C0, 4, 2),
        ("Slab 1c (Regular): (1/32, 1/16]",  SCALE / 32, SCALE / 16, SlopeCone::C0, 4, 2),
        ("Slab 1d (Regular): (1/16, 1/8]",   SCALE / 16, SCALE / 8,  SlopeCone::C0, 4, 2),
        ("Slab 2  (Regular): (1/8, 1/4]",    SCALE / 8,  SCALE / 4,  SlopeCone::C1, 4, 2),
        ("Slab 3  (Regular): (1/4, 1/2]",    SCALE / 4,  SCALE / 2,  SlopeCone::C2, 4, 2),
        ("Slab 4  (Regular): (1/2, 1]",      SCALE / 2,  SCALE,      SlopeCone::C3, 4, 2),
    ];

    for (name, t0, t1, cone, t_slices, xy_splits) in regular_specs {
        let roots = build_regular_slab_boxes(cw, t0, t1, cone, t_slices, xy_splits);
        slabs.push(run_slab(cw, name.to_string(), roots, cfg));
    }

    let total_verified_boxes = slabs.iter().map(|s| s.verified_boxes).sum();
    let total_pruned_boxes = slabs.iter().map(|s| s.pruned_outside_domain).sum();
    let max_depth = slabs.iter().map(|s| s.max_depth).max().unwrap_or(0);
    let total_uncovered: usize = slabs.iter().map(|s| s.uncovered.len()).sum();
    let passed = total_uncovered == 0;

    VerificationReport {
        passed,
        slabs,
        total_verified_boxes,
        total_pruned_boxes,
        max_depth,
        total_uncovered,
        elapsed: total_start.elapsed(),
    }
}
