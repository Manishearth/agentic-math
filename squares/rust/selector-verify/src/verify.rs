//! Adaptive 3D 8-corner concave branch-and-bound verifier for directional-selector lower bounds.
//!
//! Covers the entire `D_4` fundamental domain:
//!   `t in (0, 1]`, `x in [R(t), L/2]`, `y in [R(t), L/2]`
//! using:
//! 1. Step 6 exact near-critical & gap charts on `(0, t_small]` (typically `t_small = 1/128`),
//! 2. Regular affine-boundary slabs on `(t_small, 1/8], (1/8, 1/4], (1/4, 1/2], (1/2, 1]`.
//!
//! Every numeric bound uses pure exact integer fixed-point arithmetic (`SCALE = 2^40`, `i64`
//! hot coordinates with `i128` products and accumulators) with sound floor/ceil rounding and
//! zero floating-point decisions.

use crate::fixed::{
    circumradius_bounds, circumradius_lower_chord, compute_bow_ceil, div_ceil, div_ceil_pow2,
    div_ceil_pow2_i64, div_ceil_scale, div_floor, div_floor_pow2, div_floor_pow2_i64,
    div_floor_scale, inv_t_bounds, mul_inv_t_ceil, mul_inv_t_ceil_i64, mul_inv_t_floor,
    mul_inv_t_floor_i64, ray_half_width_lo, sqrt_one_plus_t2, steep_penalty_fast, HALF_SCALE,
    SCALE, SCALE_U128, SHIFT,
};
use crate::geometry::{
    eval_cone_bounds_i64, CompiledLine, CompiledWitness, D4Element, SlopeCone, A9, B9, B9_I64,
    D4_ELEMENTS, LOG_A9,
};
use rayon::prelude::*;
use std::time::{Duration, Instant};

/// Safe symmetric bound (`2^60 ≈ 1.05e6 * SCALE`) for `i64` interval endpoints `lo[c], hi[c]`.
/// Since `2 * COORD_LIMIT = i64::MAX / 2`, any difference `hi[c] - lo[c]` never overflows `i64`.
const COORD_LIMIT: i128 = 1i128 << 60;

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
    #[inline(always)]
    pub fn edge(&self, idx: usize) -> (i128, i128) {
        if idx == 0 {
            (self.a0, self.b0)
        } else {
            (self.a1, self.b1)
        }
    }

    #[inline(always)]
    pub fn eval_edge(a: i128, b: i128, t_s: i128) -> (i128, i128) {
        if b == 0 || t_s == 0 {
            (a, a)
        } else {
            let p = if b.abs() <= i64::MAX as i128 && t_s <= i64::MAX as i128 {
                ((b as i64) as i128) * ((t_s as i64) as i128)
            } else {
                b * t_s
            };
            (a + div_floor_scale(p), a + div_ceil_scale(p))
        }
    }

    /// Bisect into two exact adjacent sub-intervals sharing the identical midpoint edge `(a_mid, b_mid)`.
    #[inline(always)]
    pub fn bisect(&self) -> (Self, Self) {
        let a_mid = div_floor_pow2(self.a0 + self.a1, 1);
        let b_mid = div_floor_pow2(self.b0 + self.b1, 1);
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
    #[inline(always)]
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
            phys.max((self.b1 - self.b0).abs() >> 2)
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

/// Exact ray half-width curvature penalty for ray `k in 1..=7` on `[t0_s, t1_s]` within `cone`.
///
/// Algebraically, every ray kink `t = b/a` or `t = a/b` lies on a cone boundary `{1/8, 1/4, 1/2, 1}`,
/// so inside each `SlopeCone` both `H0(t)` and `H1(t)` are smooth of the form
/// `(p + q*t) / (2*a*sqrt(1 + t^2))`, whose second derivative has numerator `Q(t) = 2*p*t^2 - 3*q*t - p`.
/// By convexity of `Q`, checking endpoints proves `H0''(t) <= 0` and `H1''(t) <= 0` (concave -> 0 penalty)
/// for ALL 14 rays except `k = 4` (`(1, 1)`, `H(t) = 1/sqrt(1+t^2)`) on `t > 1/sqrt(2)`, where
/// `0 < H''(t) = (2*t^2 - 1)/(1 + t^2)^{5/2} <= 1/(4*sqrt(2)) < 9/50`, giving exact chord error
/// `<= (1/8) * (9/50) * dt^2 = (9/400) * dt^2`.
#[inline]
pub fn exact_ray_curvature_penalty(k: usize, t0_s: i128, t1_s: i128, cone: SlopeCone) -> i128 {
    let (c_lo, c_hi) = cone.t_bounds();
    assert!(
        t0_s >= c_lo && t1_s <= c_hi && t0_s <= t1_s,
        "box slope [{t0_s}, {t1_s}] crosses cone {:?} bounds [{c_lo}, {c_hi}]",
        cone
    );
    if k == 4 {
        let t1_u = t1_s as u128;
        if 2u128 * t1_u * t1_u > SCALE_U128 * SCALE_U128 {
            let dt_s = t1_s - t0_s;
            let dt2_s = div_ceil_scale(dt_s * dt_s);
            return div_ceil(9 * dt2_s, 400);
        }
    }
    0
}

/// Precomputed `t`-dependent tables shared across all `D_4` elements and segments in one box
/// (and cached across boxes with identical `(t0_s, t1_s, cone, is_step6)`).
#[derive(Clone)]
struct BoxPrecomp {
    t_arr: [i128; 2],
    t_arr_i64: [i64; 2],
    cone: SlopeCone,
    is_step6: bool,
    dt_s: i128,
    dt2_s: i128,
    inv_t_lo: [i128; 2],
    inv_t_hi: [i128; 2],
    inv_t_i64: [Option<(i64, i64)>; 2],
    bow_ceil: Option<i128>,
    bow_ceil_i64: Option<i64>,
    r_half_lo: [i64; 2],
    cap_lo: [i64; 2],
    cap_hi: [i64; 2],
    steep_half_lo: [i128; 2],
    r_sub_lo: [i128; 2],
    r_half_slope_lo: [i128; 2],
    ray_h0_eff: [[i64; 9]; 2],
    ray_h1_eff: [[i64; 9]; 2],
    c_clamp: i128,
    c_clamp_i64: Option<i64>,
}

impl BoxPrecomp {
    fn new(t0_s: i128, t1_s: i128, cone: SlopeCone, is_step6: bool) -> Self {
        let (c_lo, c_hi) = cone.t_bounds();
        assert!(
            t0_s >= c_lo && t1_s <= c_hi && t0_s <= t1_s,
            "BoxPrecomp slope [{t0_s}, {t1_s}] outside cone {:?}",
            cone
        );

        let t_arr = [t0_s, t1_s];
        let t_arr_i64 = [t0_s as i64, t1_s as i64];
        let dt_s = t1_s - t0_s;
        let dt2_s = div_ceil_scale(dt_s * dt_s);

        let mut r_hi = [0i128; 2];
        let mut r_half_lo = [0i64; 2];
        let mut cap_lo = [0i64; 2];
        let mut cap_hi = [0i64; 2];
        let mut steep_half_lo = [0i128; 2];
        let mut inv_t_lo = [0i128; 2];
        let mut inv_t_hi = [0i128; 2];
        let mut inv_t_i64 = [None; 2];
        let mut r_sub_lo = [0i128; 2];
        let mut r_half_slope_lo = [0i128; 2];

        for it in 0..2 {
            let t_s = t_arr[it];
            let (rl, rh) = sqrt_one_plus_t2(t_s);
            r_hi[it] = rh;
            r_half_lo[it] = div_floor_pow2(rl, 1) as i64;
            let (cl, ch) = circumradius_bounds(t_s);
            cap_lo[it] = cl as i64;
            cap_hi[it] = ch as i64;
            if t_s > 0 {
                let (ilo, ihi) = inv_t_bounds(t_s);
                inv_t_lo[it] = ilo;
                inv_t_hi[it] = ihi;
                if ihi <= i64::MAX as i128 {
                    inv_t_i64[it] = Some((ilo as i64, ihi as i64));
                }
                steep_half_lo[it] = div_floor(rl * SCALE, 2 * t_s);
            }
            // Step 6 bounds:
            // (r - 1)/(2t) >= (1 - 2^-16) * t / 4 = 65535 * t / 2^18
            r_sub_lo[it] = div_floor_pow2(65535 * t_s, 18);
            // (R - 1/2)/t >= 1/2 - 65*t / 2^8
            r_half_slope_lo[it] = HALF_SCALE - div_ceil_pow2(65 * t_s, 8);
        }

        let bow_ceil = if t0_s > 0 {
            compute_bow_ceil(dt_s, t0_s)
        } else {
            None
        };
        let bow_ceil_i64 = bow_ceil.and_then(|b| i64::try_from(b).ok());

        let mut ray_h0_eff = [[0i64; 9]; 2];
        let mut ray_h1_eff = [[0i64; 9]; 2];
        for k in 1..=7 {
            let pen_k = exact_ray_curvature_penalty(k, t0_s, t1_s, cone);
            for it in 0..2 {
                let (h0, h1) = ray_half_width_lo(A9[k], B9[k], t_arr[it], r_hi[it]);
                ray_h0_eff[it][k] = (h0 - pen_k) as i64;
                ray_h1_eff[it][k] = (h1 - pen_k) as i64;
            }
        }

        let c_clamp = if is_step6 {
            16
        } else {
            64i128.max(div_ceil(16 * SCALE, t1_s))
        };
        let c_clamp_i64 = i64::try_from(c_clamp).ok();

        BoxPrecomp {
            t_arr,
            t_arr_i64,
            cone,
            is_step6,
            dt_s,
            dt2_s,
            inv_t_lo,
            inv_t_hi,
            inv_t_i64,
            bow_ceil,
            bow_ceil_i64,
            r_half_lo,
            cap_lo,
            cap_hi,
            steep_half_lo,
            r_sub_lo,
            r_half_slope_lo,
            ray_h0_eff,
            ray_h1_eff,
            c_clamp,
            c_clamp_i64,
        }
    }
}

/// Tiny per-worker ring cache of recent `BoxPrecomp` tables (hits on ~100% of `Slab 0` roots
/// and on every `x`/`y` bisection or sibling return in regular slabs).
struct PrecompCache {
    slots: [Option<BoxPrecomp>; 4],
    next_slot: usize,
}

impl PrecompCache {
    fn new() -> Self {
        Self {
            slots: [None, None, None, None],
            next_slot: 0,
        }
    }

    #[inline]
    fn get_or_insert(&mut self, t0_s: i128, t1_s: i128, cone: SlopeCone, is_step6: bool) -> &BoxPrecomp {
        for idx in 0..4 {
            if let Some(ref pre) = self.slots[idx] {
                if pre.t_arr[0] == t0_s
                    && pre.t_arr[1] == t1_s
                    && pre.cone == cone
                    && pre.is_step6 == is_step6
                {
                    return self.slots[idx].as_ref().unwrap();
                }
            }
        }
        let slot = self.next_slot;
        self.next_slot = (self.next_slot + 1) & 3;
        self.slots[slot] = Some(BoxPrecomp::new(t0_s, t1_s, cone, is_step6));
        self.slots[slot].as_ref().unwrap()
    }
}

/// Compact active shift-group descriptor stored in a flat DFS arena (16 bytes).
#[derive(Clone, Copy)]
struct ActiveShift {
    /// Bitmask of pieces in `cw.lines[li].shifts[si].pieces` still active (not dropped or frozen).
    piece_mask: u64,
    li: u32,
    si: u16,
    g: u8,
}

/// DFS stack frame referencing an active slice inside `EvalScratch::arena`.
struct StackFrame {
    bx: VerifyBox,
    depth: u32,
    base_acc: i128,
    /// `None` at depth 0 (scans height band directly); `Some((start, len, owns))` at depth >= 1.
    arena_slice: Option<(usize, usize, bool)>,
}

/// Reusable scratch buffers per worker thread to achieve zero heap allocations and zero
/// per-line stack zeroing during B&B.
struct EvalScratch {
    mixed_pieces: Vec<[i128; 8]>,
    used: Vec<bool>,
    arena: Vec<ActiveShift>,
    next_active: Vec<ActiveShift>,
    stack: Vec<StackFrame>,
    /// Reusable line-shared 14-ray base tables for `k = 1..=7` (indexed `0..7`), avoiding
    /// 2.3 KB of stack zero-initialization on every `(g, line)` call.
    ray_hi_p: [[i64; 8]; 7],
    ray_lo_p: [[i64; 8]; 7],
    ray_hi_n: [[i64; 8]; 7],
    ray_lo_n: [[i64; 8]; 7],
}

impl EvalScratch {
    fn new() -> Self {
        Self {
            mixed_pieces: Vec::with_capacity(64),
            used: Vec::with_capacity(64),
            arena: Vec::with_capacity(2048),
            next_active: Vec::with_capacity(256),
            stack: Vec::with_capacity(64),
            ray_hi_p: [[0; 8]; 7],
            ray_lo_p: [[0; 8]; 7],
            ray_hi_n: [[0; 8]; 7],
            ray_lo_n: [[0; 8]; 7],
        }
    }
}

/// Non-generic shift source for `eval_line_for_g` so LLVM emits one compact copy fitting in L1i.
enum ShiftSource<'a> {
    All(usize),
    Active(&'a [ActiveShift]),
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
    /// Monotonically accumulated guaranteed mass from pieces strictly fully covered on this box.
    next_base_acc: i128,
}

#[inline(always)]
fn full_piece_mask(len: usize) -> u64 {
    debug_assert!(len > 0 && len <= 64);
    if len == 64 {
        u64::MAX
    } else {
        (1u64 << len) - 1
    }
}

#[inline(always)]
fn weighted_contrib_i64(len_s: i64, w_lo: i64, w_hi: i64) -> i128 {
    let w = if len_s >= 0 { w_lo } else { w_hi };
    (len_s as i128) * (w as i128)
}

#[inline(always)]
fn weighted_contrib(len_s: i128, w_lo: i64, w_hi: i64) -> i128 {
    let w = if len_s >= 0 { w_lo } else { w_hi };
    if len_s.abs() <= i64::MAX as i128 {
        ((len_s as i64) as i128) * (w as i128)
    } else {
        len_s * (w as i128)
    }
}

#[inline(always)]
fn min8(a: &[i128; 8]) -> i128 {
    let mut m = a[0];
    for &v in &a[1..] {
        if v < m {
            m = v;
        }
    }
    m
}

/// Per-`g` precomputed `i64` corner coordinates and flat curvature bounds.
struct GGeom {
    u_lo: [i64; 8],
    u_hi: [i64; 8],
    v_lo: [i64; 8],
    v_hi: [i64; 8],
    v0_lo: [i128; 2],
    v0_hi: [i128; 2],
    v_beta: [i128; 2],
    pen_flat_hi: [i64; 2],
    pen_flat_lo: [i64; 2],
    u_lo_band: i64,
    u_hi_band: i64,
    v_lo_band: i64,
    v_hi_band: i64,
}

impl GGeom {
    #[inline]
    fn compute(
        cw: &CompiledWitness,
        bx: &VerifyBox,
        pre: &BoxPrecomp,
        g: &D4Element,
        x_lo: &[[i64; 2]; 2],
        x_hi: &[[i64; 2]; 2],
        y_lo: &[[i64; 2]; 2],
        y_hi: &[[i64; 2]; 2],
    ) -> Self {
        let mut u_lo = [0i64; 8];
        let mut u_hi = [0i64; 8];
        let mut v_lo = [0i64; 8];
        let mut v_hi = [0i64; 8];
        let mut u_min = i64::MAX;
        let mut u_max = i64::MIN;
        let mut v_min = i64::MAX;
        let mut v_max = i64::MIN;

        let s_lo = cw.side_lo_i64;
        let s_hi = cw.side_hi_i64;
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
                        (s_lo - ru_hi, s_hi - ru_lo)
                    } else {
                        (ru_lo, ru_hi)
                    };
                    let (vl, vh) = if g.flip_v {
                        (s_lo - rv_hi, s_hi - rv_lo)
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

        let v_int = if g.swapped { bx.x } else { bx.y };
        let mut v0_lo = [0i128; 2];
        let mut v0_hi = [0i128; 2];
        let mut v_beta = [0i128; 2];
        let mut pen_flat_hi = [0i64; 2];
        let mut pen_flat_lo = [0i64; 2];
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
            let (c_hi_b, c_lo_b) = if !g.is_odd {
                (2 * v_beta[iv].max(0), 2 * (-v_beta[iv]).max(0))
            } else {
                (2 * (-v_beta[iv]).max(0), 2 * v_beta[iv].max(0))
            };
            pen_flat_hi[iv] = div_ceil_pow2((HALF_SCALE + c_hi_b) * pre.dt2_s, SHIFT + 3) as i64;
            pen_flat_lo[iv] = div_ceil_pow2((HALF_SCALE + c_lo_b) * pre.dt2_s, SHIFT + 3) as i64;
        }

        let r_max = pre.cap_hi[1];
        GGeom {
            u_lo,
            u_hi,
            v_lo,
            v_hi,
            v0_lo,
            v0_hi,
            v_beta,
            pen_flat_hi,
            pen_flat_lo,
            u_lo_band: u_min - r_max,
            u_hi_band: u_max + r_max,
            v_lo_band: v_min - r_max,
            v_hi_band: v_max + r_max,
        }
    }
}

/// Evaluate all active shift groups on a single horizontal line `cw.lines[li]` for symmetry `g`.
/// Single non-generic implementation (compact L1i footprint) using native 64-bit `i64` exact
/// `2^-40` coordinates, reusable scratch 14-ray bases (zero per-line stack memset), early
/// `meets <= 0` skip before 14 rays, and piece-level `base_acc` freezing.
#[allow(clippy::too_many_arguments)]
fn eval_line_for_g(
    cw: &CompiledWitness,
    bx: &VerifyBox,
    pre: &BoxPrecomp,
    g_idx: u8,
    g: &D4Element,
    gg: &GGeom,
    li: usize,
    line: &CompiledLine,
    shift_src: ShiftSource<'_>,
    acc_nonneg: &mut [i128; 8],
    acc_sumpos: &mut [i128; 8],
    acc_pos_cap: &mut [i128; 8],
    next_base_acc: &mut i128,
    active_t_curv_loss: &mut i128,
    mixed_pieces: &mut Vec<[i128; 8]>,
    next_active: &mut Vec<ActiveShift>,
    ray_hi_p: &mut [[i64; 8]; 7],
    ray_lo_p: &mut [[i64; 8]; 7],
    ray_hi_n: &mut [[i64; 8]; 7],
    ray_lo_n: &mut [[i64; 8]; 7],
) {
    if line.h_hi <= gg.v_lo_band
        || line.h_lo >= gg.v_hi_band
        || line.last_b_lo <= gg.u_lo_band
        || line.first_a_hi >= gg.u_hi_band
    {
        return;
    }

    let shift_count = match shift_src {
        ShiftSource::All(n) => n,
        ShiftSource::Active(sl) => sl.len(),
    };
    let get_shift = |idx: usize| -> (usize, u64) {
        match shift_src {
            ShiftSource::All(_) => (idx, full_piece_mask(line.shifts[idx].pieces.len())),
            ShiftSource::Active(sl) => {
                let e = sl[idx];
                (e.si as usize, e.piece_mask)
            }
        }
    };

    let h_lo_128 = line.h_lo as i128;
    let h_hi_128 = line.h_hi as i128;

    // Step 6 steep applicability check (once per `(g, line)`).
    let mut use_step6_steep = false;
    let mut a_pos_lo = [0i128; 2];
    let mut a_neg_lo = [0i128; 2];
    if bx.is_step6 {
        for iv in 0..2 {
            a_pos_lo[iv] = h_lo_128 + HALF_SCALE - gg.v0_hi[iv];
            a_neg_lo[iv] = gg.v0_lo[iv] - (h_hi_128 - HALF_SCALE);
        }
        if a_pos_lo[0] >= 0 && a_pos_lo[1] >= 0 && a_neg_lo[0] >= 0 && a_neg_lo[1] >= 0 {
            use_step6_steep = true;
        } else if bx.t0_s == 0 {
            for s_idx in 0..shift_count {
                let (si, mask) = get_shift(s_idx);
                let sg = &line.shifts[si];
                if sg.last_b_lo <= gg.u_lo_band || sg.first_a_hi >= gg.u_hi_band {
                    continue;
                }
                let mut keep_mask = 0u64;
                let mut m = mask;
                while m != 0 {
                    let pi = m.trailing_zeros() as usize;
                    m &= m - 1;
                    let p = &sg.pieces[pi];
                    if p.b_lo > gg.u_lo_band && p.a_hi < gg.u_hi_band {
                        keep_mask |= 1u64 << pi;
                    }
                }
                if keep_mask != 0 {
                    next_active.push(ActiveShift {
                        piece_mask: keep_mask,
                        li: li as u32,
                        si: si as u16,
                        g: g_idx,
                    });
                }
            }
            return;
        }
    }

    // Precompute line-shared `i64` `d_lo`, `d_hi`, and flat baseline `[flat_base_lo, flat_base_hi]`.
    let mut d_lo = [0i64; 8];
    let mut d_hi = [0i64; 8];
    let mut flat_base_lo = [0i64; 8];
    let mut flat_base_hi = [0i64; 8];
    for it in 0..2 {
        let t_s64 = pre.t_arr_i64[it];
        let rh = pre.r_half_lo[it];
        for iy in 0..2 {
            for ix in 0..2 {
                let c = ix + (iy << 1) + (it << 2);
                let iv = if g.swapped { ix } else { iy };
                let dl = line.h_lo - gg.v_hi[c];
                let dh = line.h_hi - gg.v_lo[c];
                d_lo[c] = dl;
                d_hi[c] = dh;

                let (dt_lo, dt_hi) = if t_s64 == 0 {
                    (0i64, 0i64)
                } else {
                    (
                        div_floor_scale((dl as i128) * (t_s64 as i128)) as i64,
                        div_ceil_scale((dh as i128) * (t_s64 as i128)) as i64,
                    )
                };
                if !g.is_odd {
                    flat_base_lo[c] = gg.u_hi[c] - dt_lo - rh + gg.pen_flat_lo[iv];
                    flat_base_hi[c] = gg.u_lo[c] - dt_hi + rh - gg.pen_flat_hi[iv];
                } else {
                    flat_base_lo[c] = gg.u_hi[c] + dt_hi - rh + gg.pen_flat_lo[iv];
                    flat_base_hi[c] = gg.u_lo[c] + dt_lo + rh - gg.pen_flat_hi[iv];
                }
            }
        }
    }

    // Precompute line-shared Step 6 steep terms OR regular `d0` bounds.
    let mut s_pos_base = [0i128; 2];
    let mut s_neg_base = [0i128; 2];
    let mut d0_min = [0i128; 2];
    let mut d0_max = [0i128; 2];
    if use_step6_steep {
        let inv_t1_lo = pre.inv_t_lo[1];
        let inv_t1_hi = pre.inv_t_hi[1];
        for iv in 0..2 {
            s_pos_base[iv] =
                mul_inv_t_floor(a_pos_lo[iv], inv_t1_lo, inv_t1_hi, bx.t1_s) - gg.v_beta[iv];
            s_neg_base[iv] =
                mul_inv_t_floor(a_neg_lo[iv], inv_t1_lo, inv_t1_hi, bx.t1_s) + gg.v_beta[iv];
        }
    } else {
        for iv in 0..2 {
            d0_min[iv] = h_lo_128 - gg.v0_hi[iv];
            d0_max[iv] = h_hi_128 - gg.v0_lo[iv];
        }
    }

    // Lazily computed line-shared `meets` (checked BEFORE 14 rays!) and 14-ray `i64` bases.
    let mut meets_computed = false;
    let mut clamp_bound = [0i128; 8];
    let mut any_meets_pos = true;
    let mut all_meets_pos = true;
    let mut all_meets_ge2 = true;
    let mut ray_base_computed = false;

    let cone_idx = bx.cone as usize;
    let fk = bx.cone.flat_cone_idx();
    let sk = bx.cone.steep_cone_idx();

    for s_idx in 0..shift_count {
        let (si, mask) = get_shift(s_idx);
        let sg = &line.shifts[si];
        if sg.last_b_lo <= gg.u_lo_band || sg.first_a_hi >= gg.u_hi_band {
            continue;
        }

        // Filter piece bitmask by geometric u-reach and compute tight live span `[grp_a_hi, grp_b_lo]`.
        let mut live_mask = 0u64;
        let mut grp_a_hi = i64::MAX;
        let mut grp_b_lo = i64::MIN;
        let mut grp_w_lo_sum = 0i128;
        let mut m = mask;
        while m != 0 {
            let pi = m.trailing_zeros() as usize;
            m &= m - 1;
            let p = &sg.pieces[pi];
            if p.b_lo > gg.u_lo_band && p.a_hi < gg.u_hi_band {
                live_mask |= 1u64 << pi;
                if p.a_hi < grp_a_hi { grp_a_hi = p.a_hi; }
                if p.b_lo > grp_b_lo { grp_b_lo = p.b_lo; }
                grp_w_lo_sum += p.w_lo as i128;
            }
        }
        if live_mask == 0 {
            continue;
        }

        // For chiral groups, check line-shared `meets` FIRST: if `meets[c] <= 0` at ALL 8 corners,
        // `clamp_bound[c] = c_clamp * meets[c] <= 0` forces `len[c] <= 0` everywhere — skip flat,
        // steep, 14-rays, and piece loops completely!
        if !sg.is_zero {
            if !meets_computed {
                meets_computed = true;
                any_meets_pos = false;
                all_meets_pos = true;
                all_meets_ge2 = true;
                let mut meets = [0i128; 8];
                if use_step6_steep {
                    let mut m_iv_it = [[0i128; 2]; 2];
                    for iv in 0..2 {
                        for it in 0..2 {
                            let slope = pre.r_half_slope_lo[it];
                            m_iv_it[iv][it] = (s_pos_base[iv] + slope).min(s_neg_base[iv] + slope);
                        }
                    }
                    for it in 0..2 {
                        for iy in 0..2 {
                            for ix in 0..2 {
                                let c = ix + (iy << 1) + (it << 2);
                                let iv = if g.swapped { ix } else { iy };
                                let mv = m_iv_it[iv][it];
                                meets[c] = mv;
                                if mv > 0 { any_meets_pos = true; }
                                if mv <= 0 { all_meets_pos = false; }
                                if mv < 2 { all_meets_ge2 = false; }
                            }
                        }
                    }
                } else {
                    for it in 0..2 {
                        let cap = pre.cap_lo[it];
                        let base = it << 2;
                        for j in 0..4 {
                            let c = base + j;
                            let mv = ((cap - d_hi[c]).min(cap + d_lo[c])) as i128;
                            meets[c] = mv;
                            if mv > 0 { any_meets_pos = true; }
                            if mv <= 0 { all_meets_pos = false; }
                            if mv < 2 { all_meets_ge2 = false; }
                        }
                    }
                }
                if !all_meets_pos && any_meets_pos {
                    if let Some(cc64) = pre.c_clamp_i64 {
                        for c in 0..8 {
                            let mv = meets[c];
                            clamp_bound[c] = if mv.abs() <= i64::MAX as i128 {
                                (cc64 as i128) * ((mv as i64) as i128)
                            } else {
                                pre.c_clamp * mv
                            };
                        }
                    } else {
                        let c_clamp = pre.c_clamp;
                        for c in 0..8 {
                            clamp_bound[c] = c_clamp * meets[c];
                        }
                    }
                }
            }
            if !any_meets_pos {
                next_active.push(ActiveShift {
                    piece_mask: live_mask,
                    li: li as u32,
                    si: si as u16,
                    g: g_idx,
                });
                continue;
            }
        }

        // 1 & 2. Initialize `i64` `[lo, hi]` from flat constraint (and axis `(1, 0)` if chiral).
        let mut lo = [0i64; 8];
        let mut hi = [0i64; 8];
        if sg.is_zero {
            lo = flat_base_lo;
            hi = flat_base_hi;
        } else {
            let f_arr = if g.is_odd { &sg.f_neg_num } else { &sg.f_pos_num };
            for it in 0..2 {
                let (fl, fh) = eval_cone_bounds_i64(
                    f_arr,
                    cw.shift_denom,
                    cw.shift_log,
                    fk,
                    SCALE as i64,
                    pre.t_arr_i64[it],
                );
                let cap = pre.cap_lo[it];
                let base = it << 2;
                for k in 0..4 {
                    let c = base + k;
                    let (f_lo, f_hi) = if !g.is_odd {
                        (flat_base_lo[c] - fl, flat_base_hi[c] - fh)
                    } else {
                        (flat_base_lo[c] + fh, flat_base_hi[c] + fl)
                    };
                    lo[c] = f_lo.max(gg.u_hi[c] - cap);
                    hi[c] = f_hi.min(gg.u_lo[c] + cap);
                }
            }
        }

        // 3. Steep normal constraint `(+-t, 1)`.
        let mut steep_lo_hit = false;
        let mut steep_hi_hit = false;
        let mut max_pen_lo = 0i128;
        let mut max_pen_hi = 0i128;
        let mut extreme_neg_corner = false;

        if use_step6_steep {
            let (f7_lo, f7_hi) = if g.is_odd {
                (sg.f_pos7_lo as i128, sg.f_pos7_hi as i128)
            } else {
                (sg.f_neg7_lo as i128, sg.f_neg7_hi as i128)
            };
            'step6_steep: for it in 0..2 {
                let r_sub = pre.r_sub_lo[it];
                for iy in 0..2 {
                    for ix in 0..2 {
                        let c = ix + (iy << 1) + (it << 2);
                        let iv = if g.swapped { ix } else { iy };
                        let sp = s_pos_base[iv] + r_sub;
                        let sn = s_neg_base[iv] + r_sub;
                        let (sl_128, sh_128) = if !g.is_odd {
                            ((gg.u_hi[c] as i128) + f7_hi - sn, (gg.u_lo[c] as i128) + f7_lo + sp)
                        } else {
                            ((gg.u_hi[c] as i128) - f7_lo - sp, (gg.u_lo[c] as i128) - f7_hi + sn)
                        };
                        if sl_128 > COORD_LIMIT || sh_128 < -COORD_LIMIT {
                            extreme_neg_corner = true;
                            break 'step6_steep;
                        }
                        if sl_128 >= -COORD_LIMIT {
                            let sl = sl_128 as i64;
                            if sl > lo[c] { lo[c] = sl; }
                        }
                        if sh_128 <= COORD_LIMIT {
                            let sh = sh_128 as i64;
                            if sh < hi[c] { hi[c] = sh; }
                        }
                    }
                }
            }
        } else {
            // Regular steep bound (t0_s > 0).
            let (f0_lo, f0_hi) = if sg.is_zero {
                (0, 0)
            } else if g.is_odd {
                (sg.steep_f0_pos_lo[cone_idx], sg.steep_f0_pos_hi[cone_idx])
            } else {
                (sg.steep_f0_neg_lo[cone_idx], sg.steep_f0_neg_hi[cone_idx])
            };

            let mut fs_lo = [0i64; 2];
            let mut fs_hi = [0i64; 2];
            if !sg.is_zero {
                let f_arr = if g.is_odd { &sg.f_pos_num } else { &sg.f_neg_num };
                for it in 0..2 {
                    let (fl, fh) = eval_cone_bounds_i64(
                        f_arr,
                        cw.shift_denom,
                        cw.shift_log,
                        sk,
                        pre.t_arr_i64[it],
                        SCALE as i64,
                    );
                    fs_lo[it] = fl;
                    fs_hi[it] = fh;
                }
            }

            let mut pen_steep_hi = [0i128; 2];
            let mut pen_steep_lo = [0i128; 2];
            for iv in 0..2 {
                let (n_hi, n_lo) = if !g.is_odd {
                    (
                        (d0_max[iv] + f0_hi + HALF_SCALE).max(0),
                        (-(d0_min[iv] + f0_lo) + HALF_SCALE).max(0),
                    )
                } else {
                    (
                        (-(d0_min[iv] + f0_lo) + HALF_SCALE).max(0),
                        (d0_max[iv] + f0_hi + HALF_SCALE).max(0),
                    )
                };
                pen_steep_hi[iv] =
                    steep_penalty_fast(n_hi, pre.bow_ceil_i64, pre.bow_ceil, pre.dt_s, bx.t0_s);
                pen_steep_lo[iv] =
                    steep_penalty_fast(n_lo, pre.bow_ceil_i64, pre.bow_ceil, pre.dt_s, bx.t0_s);
            }
            max_pen_lo = pen_steep_lo[0].max(pen_steep_lo[1]);
            max_pen_hi = pen_steep_hi[0].max(pen_steep_hi[1]);

            'reg_steep: for it in 0..2 {
                let t_s = pre.t_arr[it];
                let shalf = pre.steep_half_lo[it];
                let fsl = fs_lo[it];
                let fsh = fs_hi[it];
                let inv_i64 = pre.inv_t_i64[it];
                let ilo = pre.inv_t_lo[it];
                let ihi = pre.inv_t_hi[it];
                for iy in 0..2 {
                    for ix in 0..2 {
                        let c = ix + (iy << 1) + (it << 2);
                        let iv = if g.swapped { ix } else { iy };
                        let (q_lo, q_hi) = if let Some((ilo64, ihi64)) = inv_i64 {
                            (
                                mul_inv_t_floor_i64(d_lo[c] + fsl, ilo64, ihi64),
                                mul_inv_t_ceil_i64(d_hi[c] + fsh, ilo64, ihi64),
                            )
                        } else {
                            (
                                mul_inv_t_floor((d_lo[c] as i128) + (fsl as i128), ilo, ihi, t_s),
                                mul_inv_t_ceil((d_hi[c] as i128) + (fsh as i128), ilo, ihi, t_s),
                            )
                        };
                        let (sl_128, sh_128) = if !g.is_odd {
                            (
                                (gg.u_hi[c] as i128) + q_hi - shalf + pen_steep_lo[iv],
                                (gg.u_lo[c] as i128) + q_lo + shalf - pen_steep_hi[iv],
                            )
                        } else {
                            (
                                (gg.u_hi[c] as i128) - q_lo - shalf + pen_steep_lo[iv],
                                (gg.u_lo[c] as i128) - q_hi + shalf - pen_steep_hi[iv],
                            )
                        };
                        if sl_128 > COORD_LIMIT || sh_128 < -COORD_LIMIT {
                            extreme_neg_corner = true;
                            break 'reg_steep;
                        }
                        if sl_128 >= -COORD_LIMIT {
                            let sl = sl_128 as i64;
                            if sl > lo[c] {
                                if sl > lo[c].max(grp_a_hi) {
                                    steep_lo_hit = true;
                                }
                                lo[c] = sl;
                            }
                        }
                        if sh_128 <= COORD_LIMIT {
                            let sh = sh_128 as i64;
                            if sh < hi[c] {
                                if sh < hi[c].min(grp_b_lo) {
                                    steep_hi_hit = true;
                                }
                                hi[c] = sh;
                            }
                        }
                    }
                }
            }
        }

        if extreme_neg_corner {
            // Sound conservative drop of this shift group on this box (one corner has len < -2^60).
            next_active.push(ActiveShift {
                piece_mask: live_mask,
                li: li as u32,
                si: si as u16,
                g: g_idx,
            });
            continue;
        }

        // Early exit BEFORE 14 rays if `[lo, hi]` does not positively overlap `[grp_a_hi, grp_b_lo]`.
        let mut any_pos = false;
        for c in 0..8 {
            if hi[c].min(grp_b_lo) > lo[c].max(grp_a_hi) {
                any_pos = true;
                break;
            }
        }
        if !any_pos {
            let span = (grp_b_lo - grp_a_hi) as i128;
            let mut pen_bound = 0i128;
            if steep_lo_hit { pen_bound += max_pen_lo.min(span); }
            if steep_hi_hit { pen_bound += max_pen_hi.min(span); }
            if pen_bound > 0 {
                *active_t_curv_loss += pen_bound * grp_w_lo_sum;
            }
            next_active.push(ActiveShift {
                piece_mask: live_mask,
                li: li as u32,
                si: si as u16,
                g: g_idx,
            });
            continue;
        }

        // 4. 14-Ray constraints in pure 64-bit `i64` with reusable scratch line-shared bases.
        if !sg.is_zero {
            if !ray_base_computed {
                ray_base_computed = true;
                for k in 1..=7 {
                    let r = k - 1;
                    let bk = B9_I64[k];
                    let sh = LOG_A9[k];
                    for c in 0..8 {
                        let db_lo = div_floor_pow2_i64(d_lo[c] * bk, sh);
                        let db_hi = div_ceil_pow2_i64(d_hi[c] * bk, sh);
                        ray_hi_p[r][c] = gg.u_lo[c] - db_hi;
                        ray_lo_p[r][c] = gg.u_hi[c] - db_lo;
                        ray_hi_n[r][c] = gg.u_lo[c] + db_lo;
                        ray_lo_n[r][c] = gg.u_hi[c] + db_hi;
                    }
                }
            }

            for k in 1..=7 {
                let r = k - 1;
                let fp_lo = sg.f_pos_div_a_lo[k];
                let fp_hi = sg.f_pos_div_a_hi[k];
                let fn_lo = sg.f_neg_div_a_lo[k];
                let fn_hi = sg.f_neg_div_a_hi[k];
                let b_hi_p = &ray_hi_p[r];
                let b_lo_p = &ray_lo_p[r];
                let b_hi_n = &ray_hi_n[r];
                let b_lo_n = &ray_lo_n[r];
                for it in 0..2 {
                    let (hp, hn) = if g.is_odd {
                        (pre.ray_h1_eff[it][k], pre.ray_h0_eff[it][k])
                    } else {
                        (pre.ray_h0_eff[it][k], pre.ray_h1_eff[it][k])
                    };
                    let c_hi_p = hp - fp_hi;
                    let c_lo_p = -(fp_lo + hp);
                    let c_hi_n = fn_lo + hn;
                    let c_lo_n = fn_hi - hn;
                    let base = it << 2;
                    for j in 0..4 {
                        let c = base + j;
                        let hi_p = b_hi_p[c] + c_hi_p;
                        let lo_p = b_lo_p[c] + c_lo_p;
                        let hi_n = b_hi_n[c] + c_hi_n;
                        let lo_n = b_lo_n[c] + c_lo_n;
                        lo[c] = lo[c].max(lo_p).max(lo_n);
                        hi[c] = hi[c].min(hi_p).min(hi_n);
                    }
                }
            }
        }

        // Compute summary extrema of `[lo, hi]` once for fast per-piece freeze/skip tests.
        let mut lo_min = lo[0];
        let mut lo_max = lo[0];
        let mut hi_min = hi[0];
        let mut hi_max = hi[0];
        for c in 1..8 {
            if lo[c] < lo_min { lo_min = lo[c]; }
            if lo[c] > lo_max { lo_max = lo[c]; }
            if hi[c] < hi_min { hi_min = hi[c]; }
            if hi[c] > hi_max { hi_max = hi[c]; }
        }
        let can_freeze_meets = sg.is_zero || all_meets_ge2;
        let apply_clamp = !sg.is_zero && !all_meets_pos;

        // 5 & 6. Evaluate each live piece in this shift group, freezing strictly full pieces.
        let mut next_mask = 0u64;
        let mut m = live_mask;
        while m != 0 {
            let pi = m.trailing_zeros() as usize;
            m &= m - 1;
            let p = &sg.pieces[pi];

            // Full-coverage freeze with 2-ULP safety margin.
            if can_freeze_meets && lo_max <= p.a_hi - 2 && hi_min >= p.b_lo + 2 {
                let fc = p.full_contrib_lo;
                for c in 0..8 {
                    acc_nonneg[c] += fc;
                    acc_sumpos[c] += fc;
                    acc_pos_cap[c] += fc;
                }
                *next_base_acc += fc;
                continue;
            }

            next_mask |= 1u64 << pi;

            if hi_max <= p.a_hi || lo_min >= p.b_lo {
                continue;
            }

            let mut len = [0i128; 8];
            let mut has_pos = false;
            let mut all_ge_zero = true;
            let mut sum = 0i128;
            if apply_clamp {
                for c in 0..8 {
                    let mut l = (hi[c].min(p.b_lo) - lo[c].max(p.a_hi)) as i128;
                    if clamp_bound[c] < l {
                        l = clamp_bound[c];
                    }
                    len[c] = l;
                    if l > 0 { has_pos = true; }
                    if l < 0 { all_ge_zero = false; }
                    sum += l;
                }
            } else {
                for c in 0..8 {
                    let l = (hi[c].min(p.b_lo) - lo[c].max(p.a_hi)) as i128;
                    len[c] = l;
                    if l > 0 { has_pos = true; }
                    if l < 0 { all_ge_zero = false; }
                    sum += l;
                }
            }
            if !has_pos {
                continue;
            }

            let w_lo = p.w_lo;
            let w_hi = p.w_hi;
            if steep_lo_hit || steep_hi_hit {
                let fl = p.full_len_lo as i128;
                let mut pb = 0i128;
                if steep_lo_hit { pb += max_pen_lo.min(fl); }
                if steep_hi_hit { pb += max_pen_hi.min(fl); }
                if pb > 0 {
                    *active_t_curv_loss += pb * (w_lo as i128);
                }
            }

            let mut contrib = [0i128; 8];
            if apply_clamp {
                for c in 0..8 {
                    let wc = weighted_contrib(len[c], w_lo, w_hi);
                    contrib[c] = wc;
                    if wc > 0 {
                        acc_pos_cap[c] += wc;
                    }
                }
            } else {
                for c in 0..8 {
                    let wc = weighted_contrib_i64(len[c] as i64, w_lo, w_hi);
                    contrib[c] = wc;
                    if wc > 0 {
                        acc_pos_cap[c] += wc;
                    }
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

        if next_mask != 0 {
            next_active.push(ActiveShift {
                piece_mask: next_mask,
                li: li as u32,
                si: si as u16,
                g: g_idx,
            });
        }
    }
}

/// Evaluate a sound 8-corner concave lower bound on `W(x, y, t)` over `bx`.
fn evaluate_box(
    cw: &CompiledWitness,
    bx: &VerifyBox,
    pre: &BoxPrecomp,
    base_acc: i128,
    active_range: Option<(usize, usize)>,
    scratch: &mut EvalScratch,
) -> EvalResult {
    if base_acc >= cw.threshold_acc {
        return EvalResult {
            certified: true,
            best_acc: [base_acc; 8],
            best_min_acc: base_acc,
            mixed_sens: [0; 3],
            active_t_curv_loss: 0,
            next_base_acc: base_acc,
        };
    }

    scratch.mixed_pieces.clear();
    scratch.next_active.clear();

    let mut x_lo = [[0i64; 2]; 2];
    let mut x_hi = [[0i64; 2]; 2];
    let mut y_lo = [[0i64; 2]; 2];
    let mut y_hi = [[0i64; 2]; 2];
    for it in 0..2 {
        let t_s = pre.t_arr[it];
        for i in 0..2 {
            let (xa, xb) = bx.x.edge(i);
            let (xl, xh) = AffineInterval::eval_edge(xa, xb, t_s);
            x_lo[i][it] = xl as i64;
            x_hi[i][it] = xh as i64;
            let (ya, yb) = bx.y.edge(i);
            let (yl, yh) = AffineInterval::eval_edge(ya, yb, t_s);
            y_lo[i][it] = yl as i64;
            y_hi[i][it] = yh as i64;
        }
    }

    let mut acc_nonneg = [base_acc; 8];
    let mut acc_sumpos = [base_acc; 8];
    let mut acc_pos_cap = [base_acc; 8];
    let mut next_base_acc = base_acc;
    let mut active_t_curv_loss = 0i128;

    match active_range {
        None => {
            for (g_idx, g) in D4_ELEMENTS.iter().enumerate() {
                let gg = GGeom::compute(cw, bx, pre, g, &x_lo, &x_hi, &y_lo, &y_hi);
                let line_range = cw.line_index_range_in_height_band(gg.v_lo_band, gg.v_hi_band);
                for li in line_range {
                    let line = &cw.lines[li];
                    eval_line_for_g(
                        cw,
                        bx,
                        pre,
                        g_idx as u8,
                        g,
                        &gg,
                        li,
                        line,
                        ShiftSource::All(line.shifts.len()),
                        &mut acc_nonneg,
                        &mut acc_sumpos,
                        &mut acc_pos_cap,
                        &mut next_base_acc,
                        &mut active_t_curv_loss,
                        &mut scratch.mixed_pieces,
                        &mut scratch.next_active,
                        &mut scratch.ray_hi_p,
                        &mut scratch.ray_lo_p,
                        &mut scratch.ray_hi_n,
                        &mut scratch.ray_lo_n,
                    );
                }
                let m = min8(&acc_nonneg);
                if m >= cw.threshold_acc {
                    return EvalResult {
                        certified: true,
                        best_acc: acc_nonneg,
                        best_min_acc: m,
                        mixed_sens: [0; 3],
                        active_t_curv_loss: 0,
                        next_base_acc,
                    };
                }
            }
        }
        Some((start, len)) => {
            let end = start + len;
            let mut idx = start;
            while idx < end {
                let g_idx = scratch.arena[idx].g;
                let g = &D4_ELEMENTS[g_idx as usize];
                let gg = GGeom::compute(cw, bx, pre, g, &x_lo, &x_hi, &y_lo, &y_hi);

                while idx < end && scratch.arena[idx].g == g_idx {
                    let li = scratch.arena[idx].li as usize;
                    let l_start = idx;
                    while idx < end
                        && scratch.arena[idx].g == g_idx
                        && scratch.arena[idx].li as usize == li
                    {
                        idx += 1;
                    }
                    let line = &cw.lines[li];
                    eval_line_for_g(
                        cw,
                        bx,
                        pre,
                        g_idx,
                        g,
                        &gg,
                        li,
                        line,
                        ShiftSource::Active(&scratch.arena[l_start..idx]),
                        &mut acc_nonneg,
                        &mut acc_sumpos,
                        &mut acc_pos_cap,
                        &mut next_base_acc,
                        &mut active_t_curv_loss,
                        &mut scratch.mixed_pieces,
                        &mut scratch.next_active,
                        &mut scratch.ray_hi_p,
                        &mut scratch.ray_lo_p,
                        &mut scratch.ray_hi_n,
                        &mut scratch.ray_lo_n,
                    );
                }

                let m = min8(&acc_nonneg);
                if m >= cw.threshold_acc {
                    return EvalResult {
                        certified: true,
                        best_acc: acc_nonneg,
                        best_min_acc: m,
                        mixed_sens: [0; 3],
                        active_t_curv_loss: 0,
                        next_base_acc,
                    };
                }
            }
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
            next_base_acc,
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
            next_base_acc,
        };
    }

    let (mut best_acc, mut best_min) = if min_sumpos > min_nonneg {
        (acc_sumpos, min_sumpos)
    } else {
        (acc_nonneg, min_nonneg)
    };

    if min8(&acc_pos_cap) >= cw.threshold_acc && !scratch.mixed_pieces.is_empty() {
        let mut cur = acc_nonneg;
        let mut cur_min = min_nonneg;
        let mp_len = scratch.mixed_pieces.len();
        scratch.used.clear();
        scratch.used.resize(mp_len, false);
        for _ in 0..mp_len.min(32) {
            let mut best_idx = None;
            let mut best_next_min = cur_min;
            for (idx, contrib) in scratch.mixed_pieces.iter().enumerate() {
                if scratch.used[idx] {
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
                scratch.used[idx] = true;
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
                        next_base_acc,
                    };
                }
            } else {
                break;
            }
        }
    }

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
        next_base_acc,
    }
}

/// Check if a regular-slab box lies strictly outside `[R(t), L/2]^2`.
#[inline]
fn is_outside_domain(bx: &VerifyBox, pre: &BoxPrecomp) -> bool {
    if bx.is_step6 {
        return false;
    }
    let r0_lo = pre.cap_lo[0] as i128;
    let r1_lo = pre.cap_lo[1] as i128;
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
/// after a `t`-bisection.
fn tighten_boundary_after_t_split(mut bx: VerifyBox) -> VerifyBox {
    if bx.is_step6 || (!bx.x.is_lower_boundary && !bx.y.is_lower_boundary) {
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

/// Verify one root box iteratively with an explicit DFS stack and flat active-list arena.
fn verify_root_box(
    cw: &CompiledWitness,
    root: VerifyBox,
    cfg: VerifyConfig,
    scratch: &mut EvalScratch,
    pre_cache: &mut PrecompCache,
) -> TaskStats {
    scratch.arena.clear();
    scratch.stack.clear();
    scratch.stack.push(StackFrame {
        bx: root,
        depth: 0,
        base_acc: 0,
        arena_slice: None,
    });

    let mut stats = TaskStats {
        verified: 0,
        pruned: 0,
        max_depth: 0,
        uncovered: Vec::new(),
    };

    while let Some(frame) = scratch.stack.pop() {
        let bx = frame.bx;
        let depth = frame.depth;
        if depth > stats.max_depth {
            stats.max_depth = depth;
        }
        if let Some((start, len, _)) = frame.arena_slice {
            debug_assert_eq!(scratch.arena.len(), start + len);
        }

        let pre = pre_cache.get_or_insert(bx.t0_s, bx.t1_s, bx.cone, bx.is_step6);

        if is_outside_domain(&bx, pre) {
            if let Some((start, _, true)) = frame.arena_slice {
                scratch.arena.truncate(start);
            }
            stats.pruned += 1;
            continue;
        }

        let active_range = frame.arena_slice.map(|(s, l, _)| (s, l));
        let res = evaluate_box(cw, &bx, pre, frame.base_acc, active_range, scratch);
        if res.certified {
            if let Some((start, _, true)) = frame.arena_slice {
                scratch.arena.truncate(start);
            }
            stats.verified += 1;
            continue;
        }

        if depth >= cfg.max_depth {
            if let Some((start, _, true)) = frame.arena_slice {
                scratch.arena.truncate(start);
            }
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
                scratch.arena.clear();
                scratch.stack.clear();
                return stats;
            }
            continue;
        }

        let split_opt =
            choose_split_axis(&bx, &res.best_acc, &res.mixed_sens, res.active_t_curv_loss);
        if let Some(axis) = split_opt {
            if let Some((start, _, true)) = frame.arena_slice {
                scratch.arena.truncate(start);
            }
            let child_start = scratch.arena.len();
            scratch.arena.extend_from_slice(&scratch.next_active);
            let child_len = scratch.next_active.len();
            let child_base = res.next_base_acc;

            let (left, right) = match axis {
                0 => {
                    let (xl, xr) = bx.x.bisect();
                    (VerifyBox { x: xl, ..bx }, VerifyBox { x: xr, ..bx })
                }
                1 => {
                    let (yl, yr) = bx.y.bisect();
                    (VerifyBox { y: yl, ..bx }, VerifyBox { y: yr, ..bx })
                }
                _ => {
                    let t_mid = div_floor_pow2(bx.t0_s + bx.t1_s, 1);
                    let l = tighten_boundary_after_t_split(VerifyBox { t1_s: t_mid, ..bx });
                    let r = tighten_boundary_after_t_split(VerifyBox { t0_s: t_mid, ..bx });
                    (l, r)
                }
            };

            scratch.stack.push(StackFrame {
                bx: right,
                depth: depth + 1,
                base_acc: child_base,
                arena_slice: Some((child_start, child_len, true)),
            });
            scratch.stack.push(StackFrame {
                bx: left,
                depth: depth + 1,
                base_acc: child_base,
                arena_slice: Some((child_start, child_len, false)),
            });
        } else {
            if let Some((start, _, true)) = frame.arena_slice {
                scratch.arena.truncate(start);
            }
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

    debug_assert!(scratch.arena.is_empty());
    stats
}

/// Build the exact 1D Step 6 chart partition of `[R(t), half_side_hi]` for `t in (0, t_small]`.
/// Returns `(t_small, charts_1d)`.
pub fn build_step6_1d_charts(cw: &CompiledWitness) -> (i128, Vec<AffineInterval>) {
    let half_s = HALF_SCALE;
    let crits = &cw.critical_heights;
    assert!(!crits.is_empty() && crits[0] == half_s);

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

    let s_min = half_s - div_ceil_pow2(65 * t_small, 8);

    let mut charts = Vec::new();
    if half_s < cw.half_side_hi {
        charts.push(AffineInterval {
            a0: half_s,
            b0: s_min,
            a1: half_s,
            b1: SCALE,
            is_lower_boundary: false,
        });
    } else {
        return (t_small, charts);
    }

    for pair in crits.windows(2) {
        let c_prev = pair[0];
        let c_next = pair[1];
        charts.push(AffineInterval {
            a0: c_prev,
            b0: SCALE,
            a1: c_next,
            b1: -SCALE,
            is_lower_boundary: false,
        });
        if c_next < cw.half_side_hi {
            charts.push(AffineInterval {
                a0: c_next,
                b0: -SCALE,
                a1: c_next,
                b1: SCALE,
                is_lower_boundary: false,
            });
        } else {
            charts.push(AffineInterval {
                a0: c_next,
                b0: -SCALE,
                a1: c_next,
                b1: 0,
                is_lower_boundary: false,
            });
        }
    }

    if last_c < cw.half_side_hi {
        charts.push(AffineInterval {
            a0: last_c,
            b0: SCALE,
            a1: cw.half_side_hi,
            b1: 0,
            is_lower_boundary: false,
        });
    }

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
        if cw.half_side_hi < r0_lo && cw.half_side_hi < r1_lo {
            continue;
        }
        let (a_r, b_r) = circumradius_lower_chord(a, b);
        let (_, r1_hi) = circumradius_bounds(b);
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

/// Run a slab's root boxes in parallel using `rayon` (reusing per-thread scratch & `BoxPrecomp` cache).
fn run_slab(cw: &CompiledWitness, name: String, roots: Vec<VerifyBox>, cfg: VerifyConfig) -> SlabStats {
    let start = Instant::now();
    let root_boxes = roots.len() as u64;
    let results: Vec<TaskStats> = roots
        .into_par_iter()
        .map_init(
            || (EvalScratch::new(), PrecompCache::new()),
            |(scratch, pre_cache), root| verify_root_box(cw, root, cfg, scratch, pre_cache),
        )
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

    // Optional dyadic bridge regular slabs if `t_small < 1/128`.
    let t_1_128 = SCALE / 128;
    let mut cur_t = t_small;
    let mut bridge_idx = 0usize;
    while cur_t < t_1_128 {
        let next_t = (cur_t * 2).min(t_1_128);
        let roots = build_regular_slab_boxes(cw, cur_t, next_t, SlopeCone::C0, 1, 3);
        let d0 = SCALE / cur_t;
        let d1 = SCALE / next_t;
        let prefix = if bridge_idx == 0 && next_t == t_1_128 {
            "Slab 0b".to_string()
        } else {
            format!("Slab 0b.{}", bridge_idx + 1)
        };
        slabs.push(run_slab(
            cw,
            format!("{prefix} (Regular): (1/{d0}, 1/{d1}]"),
            roots,
            cfg,
        ));
        cur_t = next_t;
        bridge_idx += 1;
    }

    // 2. Four standard regular slabs respecting all 14-ray cone boundaries.
    // Keep `t_slices = 1` so easy `(x, y)` subtrees are NOT duplicated across forced `t`-slices
    // (adaptive `choose_split_axis` splits `t` only where steep curvature actually binds!), while
    // `xy_splits = 3` (`9 x 9 = 81` roots/slab) provides full parallel load balance across workers.
    let regular_specs = [
        ("Slab 1a (Regular): (1/128, 1/64]", t_1_128,   SCALE / 64, SlopeCone::C0, 1, 3),
        ("Slab 1b (Regular): (1/64, 1/32]",  SCALE / 64, SCALE / 32, SlopeCone::C0, 1, 3),
        ("Slab 1c (Regular): (1/32, 1/16]",  SCALE / 32, SCALE / 16, SlopeCone::C0, 1, 3),
        ("Slab 1d (Regular): (1/16, 1/8]",   SCALE / 16, SCALE / 8,  SlopeCone::C0, 1, 3),
        ("Slab 2  (Regular): (1/8, 1/4]",    SCALE / 8,  SCALE / 4,  SlopeCone::C1, 1, 3),
        ("Slab 3  (Regular): (1/4, 1/2]",    SCALE / 4,  SCALE / 2,  SlopeCone::C2, 1, 3),
        ("Slab 4  (Regular): (1/2, 1]",      SCALE / 2,  SCALE,      SlopeCone::C3, 1, 3),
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
