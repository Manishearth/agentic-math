use num_bigint::BigInt;
use num_traits::ToPrimitive;
use std::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign, Not};

use crate::cert::AngleBinSpec;

/// Standard K = 128 and K = 256 Weierstrass angle bin parameters.
pub const K128: usize = 128;
pub const Q128: i64 = 2000;
pub const K256: usize = 256;
pub const Q256: i64 = 4000;

/// Maximum supported angle bins in a single binary (both K = 128 and K = 256 supported at runtime).
pub const MAX_K: usize = 256;
pub const MAX_RAYS: usize = 4 * MAX_K;
pub const MAX_ANCHORS: usize = 256;
pub const MAX_COARSE: usize = 128;
pub const MAX_CHUNKS: usize = 32;

#[cfg(not(feature = "k256"))]
pub const DEFAULT_K: usize = K128;
#[cfg(not(feature = "k256"))]
pub const DEFAULT_Q: i64 = Q128;

#[cfg(feature = "k256")]
pub const DEFAULT_K: usize = K256;
#[cfg(feature = "k256")]
pub const DEFAULT_Q: i64 = Q256;

/// Default Q denominator for a given bin count K.
#[inline]
pub fn default_q_for_k(k: usize) -> i64 {
    if k > 128 {
        Q256
    } else {
        Q128
    }
}

/// Exact 256-bit angle-bin bitmask backed by `[u128; 2]`.
///
/// Zero-overhead for `K <= 128` (upper `u128` stays 0, skipped by `n_words = 2` or single branch)
/// while natively supporting `K = 256` (`4K = 1024` rays) in the same binary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Hash)]
pub struct AngleMask(pub [u128; 2]);

impl AngleMask {
    pub const EMPTY: Self = Self([0, 0]);
    pub const ALL_256: Self = Self([u128::MAX, u128::MAX]);

    #[inline(always)]
    pub const fn from_u128(lo: u128) -> Self {
        Self([lo, 0])
    }

    #[inline(always)]
    pub const fn bit(b: usize) -> Self {
        debug_assert!(b < MAX_K);
        if b < 128 {
            Self([1u128 << b, 0])
        } else {
            Self([0, 1u128 << (b - 128)])
        }
    }

    /// Mask with bits `0..t` set (clamped to `0..=256`).
    #[inline(always)]
    pub const fn mask_below(t: usize) -> Self {
        if t == 0 {
            Self::EMPTY
        } else if t < 128 {
            Self([(1u128 << t) - 1, 0])
        } else if t == 128 {
            Self([u128::MAX, 0])
        } else if t < 256 {
            Self([u128::MAX, (1u128 << (t - 128)) - 1])
        } else {
            Self::ALL_256
        }
    }

    #[inline(always)]
    pub const fn all_below(k: usize) -> Self {
        Self::mask_below(k)
    }

    #[inline(always)]
    pub const fn is_empty(self) -> bool {
        (self.0[0] | self.0[1]) == 0
    }

    #[inline(always)]
    pub const fn contains(self, b: usize) -> bool {
        debug_assert!(b < MAX_K);
        ((self.0[b >> 7] >> (b & 127)) & 1) != 0
    }

    #[inline(always)]
    pub fn set(&mut self, b: usize) {
        debug_assert!(b < MAX_K);
        self.0[b >> 7] |= 1u128 << (b & 127);
    }

    #[inline(always)]
    pub fn clear(&mut self, b: usize) {
        debug_assert!(b < MAX_K);
        self.0[b >> 7] &= !(1u128 << (b & 127));
    }

    #[inline(always)]
    pub const fn count_ones(self) -> u32 {
        self.0[0].count_ones() + self.0[1].count_ones()
    }

    #[inline(always)]
    pub const fn and_not(self, other: Self) -> Self {
        Self([self.0[0] & !other.0[0], self.0[1] & !other.0[1]])
    }

    /// Extract four native 64-bit words for single-instruction `tzcnt`/`blsr` iteration.
    #[inline(always)]
    pub const fn words64(self) -> [u64; 4] {
        [
            self.0[0] as u64,
            (self.0[0] >> 64) as u64,
            self.0[1] as u64,
            (self.0[1] >> 64) as u64,
        ]
    }

    #[inline(always)]
    pub const fn first_bit(self) -> Option<usize> {
        if self.0[0] != 0 {
            Some(self.0[0].trailing_zeros() as usize)
        } else if self.0[1] != 0 {
            Some(128 + self.0[1].trailing_zeros() as usize)
        } else {
            None
        }
    }

    #[inline(always)]
    pub const fn last_bit(self) -> Option<usize> {
        if self.0[1] != 0 {
            Some(255 - self.0[1].leading_zeros() as usize)
        } else if self.0[0] != 0 {
            Some(127 - self.0[0].leading_zeros() as usize)
        } else {
            None
        }
    }

    /// Return the 0-indexed `n`-th set bit, skipping whole 64-bit words in O(1).
    #[inline(always)]
    pub fn nth_set_bit(self, mut n: u32) -> Option<usize> {
        let ws = self.words64();
        for (wi, &word) in ws.iter().enumerate() {
            let c = word.count_ones();
            if n < c {
                let mut w = word;
                while n > 0 {
                    w &= w - 1;
                    n -= 1;
                }
                return Some((wi << 6) + w.trailing_zeros() as usize);
            }
            n -= c;
        }
        None
    }

    #[inline(always)]
    pub fn for_each_bit(self, n_words: usize, mut f: impl FnMut(usize)) {
        let ws = self.words64();
        let nw = n_words.min(4);
        for wi in 0..nw {
            let mut bits = ws[wi];
            let base = wi << 6;
            while bits != 0 {
                let b = base + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                f(b);
            }
        }
    }
}

impl BitAnd for AngleMask {
    type Output = Self;
    #[inline(always)]
    fn bitand(self, rhs: Self) -> Self {
        Self([self.0[0] & rhs.0[0], self.0[1] & rhs.0[1]])
    }
}

impl BitAndAssign for AngleMask {
    #[inline(always)]
    fn bitand_assign(&mut self, rhs: Self) {
        self.0[0] &= rhs.0[0];
        self.0[1] &= rhs.0[1];
    }
}

impl BitOr for AngleMask {
    type Output = Self;
    #[inline(always)]
    fn bitor(self, rhs: Self) -> Self {
        Self([self.0[0] | rhs.0[0], self.0[1] | rhs.0[1]])
    }
}

impl BitOrAssign for AngleMask {
    #[inline(always)]
    fn bitor_assign(&mut self, rhs: Self) {
        self.0[0] |= rhs.0[0];
        self.0[1] |= rhs.0[1];
    }
}

impl Not for AngleMask {
    type Output = Self;
    #[inline(always)]
    fn not(self) -> Self {
        Self([!self.0[0], !self.0[1]])
    }
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Exact floor division of `a * b / den` with `den > 0`, using `i128` fast path
/// and exact `BigInt` fallback if `a * b` would overflow `i128`.
#[inline]
pub fn mul_div_euclid_i128(a: i128, b: i128, den: i128) -> i128 {
    debug_assert!(den > 0);
    if let Some(prod) = a.checked_mul(b) {
        prod.div_euclid(den)
    } else {
        let num = BigInt::from(a) * BigInt::from(b);
        let d = BigInt::from(den);
        let q = &num / &d;
        let r = &num % &d;
        let res = if r < BigInt::from(0) { q - BigInt::from(1) } else { q };
        res.to_i128().expect("mul_div_euclid_i128 result overflow")
    }
}

/// Build the default rational Weierstrass grid t_k = grid[k] / Q on [0, 1],
/// spaced nearly uniformly in angle theta = 2 * atan(t) in [0, pi/2].
/// Supports any `4 <= k <= 256` (e.g. `K = 128, Q = 2000` or `K = 256, Q = 4000`).
pub fn default_angle_bins(k: usize, q: i64) -> AngleBinSpec {
    assert!(k >= 4 && k <= MAX_K && q >= k as i64 * 4);
    let mut grid = Vec::with_capacity(k + 1);
    grid.push(0);
    for i in 1..k {
        let theta = (i as f64) * std::f64::consts::FRAC_PI_2 / (k as f64);
        let mut g = ((q as f64) * (theta * 0.5).tan()).round() as i64;
        if g <= *grid.last().unwrap() {
            g = *grid.last().unwrap() + 1;
        }
        grid.push(g);
    }
    grid.push(q);
    assert!(grid[k - 1] < grid[k], "grid not strictly increasing");
    AngleBinSpec { k, q, grid }
}

/// Exact integer geometry tables precomputed from `AngleBinSpec`, `unit`, `half_board`, `own_radius`.
/// Zero floating-point operations are used in any bound calculation.
#[derive(Debug, Clone)]
pub struct GeomTable {
    pub k: usize,
    /// Number of active 64-bit words in `AngleMask` (`(k + 63) / 64`, 2 for K<=128, 4 for K=256).
    pub n_words: usize,
    pub q: i64,
    pub unit: i64,
    pub half_board: i64,
    pub own_radius: i64,
    /// Endpoint Pythagorean vectors P_k = (c_k, s_k) with exact Euclidean norm l_k, for k = 0..=K.
    pub end_c: Vec<i64>,
    pub end_s: Vec<i64>,
    pub end_l: Vec<i64>,
    /// 4*K directed rays covering [0, 2*pi).
    pub ray_x: Vec<i64>,
    pub ray_y: Vec<i64>,
    pub ray_l: Vec<i64>,
    /// Exact integer Lemma-2 relaxation tolerance per ray: floor(3 * ray_l[j] * unit / 10_000).
    pub tolk_ticks: Vec<i64>,
    /// Exact integer half-width lower bound W[bin][ray] (size K x 4K), kept for compatibility.
    pub half_width: Vec<Vec<i64>>,
    /// Compact 90-degree periodic flat table W_quad[bin * K + (ray % K)] (size K * K: 4x smaller!).
    pub half_width_quad_flat: Vec<i64>,
    /// Exact min and max of half_width[b][j] over all b in 0..K (90-deg periodic, size K).
    pub min_half_width_quad: Vec<i64>,
    pub max_half_width_quad: Vec<i64>,
    /// Exact board wall offset per bin: min_{theta in B_b} floor((U/2)*(cos+sin)).
    pub wall_off: Vec<i64>,
    /// Exact own-mark C2 reach upper bound per bin: ceil(R * max_{theta in B_b} (cos+sin)).
    pub own_reach: Vec<i64>,
    /// Exact chord plateau lower bound per bin: min_{theta in B_b} floor(U / max(cos, sin)).
    pub chord_plateau: Vec<i64>,
    /// Per-endpoint exact plateau floor(U * l_k / max(c_k, s_k)) for k = 0..=K.
    pub end_plateau: Vec<i64>,
    /// Per-endpoint exact outer half-extent ceil(U * (c_k + s_k) / (2 * l_k)) for fast zero-check.
    pub end_xout: Vec<i64>,
    /// Per-endpoint shift-24 sound lower-bound coefficients: (chord_a - chord_b * delta) >> 24.
    pub end_chord_a: Vec<i64>,
    pub end_chord_b: Vec<i64>,
    /// Whether bin b strictly contains theta = pi/4.
    pub contains_pi4: Vec<bool>,
    /// Exact floor(U * sqrt(2)).
    pub u_sqrt2_floor: i64,

    /// Exact positive-cone sector-envelope tables for zero-loss hierarchical ray filtering.
    pub anchor_stride: usize,
    pub n_anchors: usize,
    pub anchors_per_quad: usize,
    pub anchor_ray: Vec<usize>,
    pub anchor_rx: Vec<i64>,
    pub anchor_ry: Vec<i64>,
    pub anchor_rl: Vec<i64>,
    /// Per-sector interior-ray lower bounds W_sec_a[b][m], W_sec_b[b][m] (size K x M).
    pub w_sec_a: Vec<Vec<i64>>,
    pub w_sec_b: Vec<Vec<i64>>,
    pub min_w_sec_a: Vec<i64>,
    pub min_w_sec_b: Vec<i64>,
    /// Unified zero-slope-loss per-anchor half-width table W_env[b][a] (size K x M).
    pub w_env: Vec<Vec<i64>>,
    /// Compact 90-degree periodic flat table W_env_quad[b * (M/4) + (a % (M/4))] (64 KB for K=256!).
    pub w_env_quad_flat: Vec<i64>,
    pub min_w_env: Vec<i64>,
    pub max_w_env: Vec<i64>,
    /// For each sector m, bitmask of the `anchor_stride` bins b1 whose incident rays fall strictly inside sector m.
    pub sector_bin_mask: Vec<AngleMask>,
    /// For each ray j in sector m, minimal non-negative slack such that for all b1 NOT in sector_bin_mask[m]:
    /// A_j * W[b1][ja] + B_j * W[b1][jb] - sector_out_slack[j] <= D_j * W[b1][j].
    pub sector_out_slack: Vec<i128>,
    /// Per-ray exact positive-cone decomposition: A_j * r_a + B_j * r_b == D_j * r_j,
    /// with den_j = A_j * l_a + B_j * l_b.
    pub cone_a: Vec<i128>,
    pub cone_b: Vec<i128>,
    pub cone_d: Vec<i128>,
    pub cone_den: Vec<i128>,
    pub cone_num_a: Vec<i128>,
    pub cone_den_a: Vec<i128>,
    pub cone_num_b: Vec<i128>,
    pub cone_den_b: Vec<i128>,

    /// Chunked angular bins for chunk-pruned exact s_all[j] (90-deg periodic [chunk][j % k]).
    pub n_chunks: usize,
    pub chunk_masks: Vec<AngleMask>,
    pub chunk_min_w_quad: Vec<Vec<i64>>, // [chunk][j % k]

    /// Coarse all-sector positive-cone tables (32 anchors -> 8 per quadrant)
    /// for ultra-fast sound Phase A convergence before exact Phase B polish.
    pub coarse_stride: usize,
    pub n_coarse: usize,
    pub coarse_per_quad: usize,
    pub coarse_rx: Vec<i64>,
    pub coarse_ry: Vec<i64>,
    pub coarse_rl: Vec<i64>,
    pub c_cone_a: Vec<i128>,
    pub c_cone_b: Vec<i128>,
    pub c_cone_d: Vec<i128>,
    pub c_cone_den: Vec<i128>,
    pub c_cone_num_a: Vec<i128>,
    pub c_cone_den_a: Vec<i128>,
    pub c_cone_num_b: Vec<i128>,
    pub c_cone_den_b: Vec<i128>,
    /// Compact 90-degree periodic flat table W_coarse_quad[b * (n_coarse/4) + (m % (n_coarse/4))] (16 KB!).
    pub w_coarse_quad_flat: Vec<i64>,
    pub min_w_coarse: Vec<i64>,
    pub max_w_coarse: Vec<i64>,
}

impl GeomTable {
    pub fn build(
        spec: &AngleBinSpec,
        unit: i64,
        half_board: i64,
        own_radius: i64,
    ) -> Result<Self, String> {
        Self::build_with_anchor_stride(spec, unit, half_board, own_radius, None)
    }

    /// Build geometry tables with an optional explicit `anchor_stride_override` (useful for benchmarking
    /// stride 4 vs stride 8 at K = 256).
    pub fn build_with_anchor_stride(
        spec: &AngleBinSpec,
        unit: i64,
        half_board: i64,
        own_radius: i64,
        anchor_stride_override: Option<usize>,
    ) -> Result<Self, String> {
        let k = spec.k;
        let q = spec.q;
        if k < 4 || k > MAX_K {
            return Err(format!("angle bin count K={k} must be in 4..={MAX_K}"));
        }
        let n_words = (k + 63) >> 6;
        if spec.grid.len() != k + 1 {
            return Err(format!(
                "angle grid length {} != K+1 ({})",
                spec.grid.len(),
                k + 1
            ));
        }
        if spec.grid[0] != 0 || spec.grid[k] != q || q <= 0 {
            return Err("angle grid must start at 0 and end at Q > 0".to_string());
        }
        for i in 0..k {
            if spec.grid[i] >= spec.grid[i + 1] {
                return Err(format!("angle grid not strictly increasing at index {i}"));
            }
        }
        if unit <= 0 || half_board <= 0 || own_radius <= 0 || 2 * own_radius >= unit {
            return Err("invalid unit / half_board / own_radius".to_string());
        }

        // Exact reduced Pythagorean endpoints for k = 0..=K.
        let mut end_c = Vec::with_capacity(k + 1);
        let mut end_s = Vec::with_capacity(k + 1);
        let mut end_l = Vec::with_capacity(k + 1);
        for &g in &spec.grid {
            let c_raw = q * q - g * g;
            let s_raw = 2 * q * g;
            let l_raw = q * q + g * g;
            let d = gcd_i64(c_raw, gcd_i64(s_raw, l_raw));
            let c = c_raw / d;
            let s = s_raw / d;
            let l = l_raw / d;
            debug_assert_eq!(
                (c as i128) * (c as i128) + (s as i128) * (s as i128),
                (l as i128) * (l as i128)
            );
            end_c.push(c);
            end_s.push(s);
            end_l.push(l);
        }

        // 4*K rays around the circle.
        let n_rays = 4 * k;
        let mut ray_x = vec![0i64; n_rays];
        let mut ray_y = vec![0i64; n_rays];
        let mut ray_l = vec![0i64; n_rays];
        for i in 0..k {
            let c = end_c[i];
            let s = end_s[i];
            let l = end_l[i];
            ray_x[i] = c;
            ray_y[i] = s;
            ray_l[i] = l;

            ray_x[i + k] = -s;
            ray_y[i + k] = c;
            ray_l[i + k] = l;

            ray_x[i + 2 * k] = -c;
            ray_y[i + 2 * k] = -s;
            ray_l[i + 2 * k] = l;

            ray_x[i + 3 * k] = s;
            ray_y[i + 3 * k] = -c;
            ray_l[i + 3 * k] = l;
        }
        let tolk_ticks: Vec<i64> = ray_l
            .iter()
            .map(|&l| ((3i128 * (l as i128) * (unit as i128)) / 10_000) as i64)
            .collect();

        // Exact half-width table W[b][j] exploiting 90-degree square rotational symmetry:
        // compute only j in 0..K, then tile identically to all 4 quadrants.
        let mut half_width_quad_flat = vec![0i64; k * k];
        let big_u = BigInt::from(unit);
        let big_q = BigInt::from(q);
        for b in 0..k {
            let gb0 = BigInt::from(spec.grid[b]);
            let gb1 = BigInt::from(spec.grid[b + 1]);
            // tau_b = a_b / d_b = tan(dtheta_b / 2)
            let a_b = &big_q * (&gb1 - &gb0);
            let d_b = &big_q * &big_q + &gb0 * &gb1;
            let denom = BigInt::from(4) * (&a_b * &a_b + &d_b * &d_b);

            let b_next_mod = (b + 1) % k;
            let row_off = b * k;
            for j in 0..k {
                if j == b || j == b_next_mod {
                    // Incident ray: exact floor(0.5 * U * l_j * cos(dtheta_b / 2))
                    // = isqrt(floor((U * l_j * d_b)^2 / (4 * (a_b^2 + d_b^2))))
                    let num_base = &big_u * BigInt::from(ray_l[j]) * &d_b;
                    let radicand = (&num_base * &num_base) / &denom;
                    let w = radicand.sqrt().to_i64().expect("half_width overflow");
                    half_width_quad_flat[row_off + j] = w;
                } else {
                    // Non-incident ray: concave 2-endpoint exact minimum
                    let rx = ray_x[j] as i128;
                    let ry = ray_y[j] as i128;
                    let mut best = i128::MAX;
                    for ep in [b, b + 1] {
                        let cx = end_c[ep] as i128;
                        let sy = end_s[ep] as i128;
                        let lp = end_l[ep] as i128;
                        let d1 = (rx * cx + ry * sy).abs();
                        let d2 = (-rx * sy + ry * cx).abs();
                        let val = ((unit as i128) * (d1 + d2)) / (2 * lp);
                        if val < best {
                            best = val;
                        }
                    }
                    half_width_quad_flat[row_off + j] = best as i64;
                }
            }
        }

        let mut half_width = vec![vec![0i64; n_rays]; k];
        for b in 0..k {
            let quad = &half_width_quad_flat[b * k..(b + 1) * k];
            for quad_idx in 0..4 {
                half_width[b][quad_idx * k..(quad_idx + 1) * k].copy_from_slice(quad);
            }
        }

        let mut min_half_width_quad = vec![i64::MAX; k];
        let mut max_half_width_quad = vec![0i64; k];
        for b in 0..k {
            let quad = &half_width_quad_flat[b * k..(b + 1) * k];
            for j in 0..k {
                let w = quad[j];
                if w < min_half_width_quad[j] {
                    min_half_width_quad[j] = w;
                }
                if w > max_half_width_quad[j] {
                    max_half_width_quad[j] = w;
                }
            }
        }

        // Exact wall_off, own_reach, chord_plateau, and shift-24 chord coefficients per bin.
        let mut wall_off = vec![0i64; k];
        let mut own_reach = vec![0i64; k];
        let mut chord_plateau = vec![0i64; k];
        let mut end_plateau = vec![0i64; k + 1];
        let mut end_xout = vec![0i64; k + 1];
        let mut end_chord_a = vec![0i64; k + 1];
        let mut end_chord_b = vec![0i64; k + 1];
        let mut contains_pi4 = vec![false; k];

        let two_q2 = 2 * (q as i128) * (q as i128);
        let r_sqrt2_ceil = {
            let two_r2 = BigInt::from(2) * BigInt::from(own_radius) * BigInt::from(own_radius);
            let s = (&two_r2 - BigInt::from(1)).sqrt() + BigInt::from(1);
            s.to_i64().unwrap()
        };
        let u_sqrt2_floor = {
            let two_u2 = BigInt::from(2) * BigInt::from(unit) * BigInt::from(unit);
            two_u2.sqrt().to_i64().unwrap()
        };

        const CHORD_SHIFT: u32 = 24;
        let shift_scale = BigInt::from(1u64 << CHORD_SHIFT);
        for ep in 0..=k {
            let c = end_c[ep] as i128;
            let s = end_s[ep] as i128;
            let l = end_l[ep] as i128;
            end_plateau[ep] = (((unit as i128) * l) / c.max(s)) as i64;
            end_xout[ep] = (((unit as i128) * (c + s) + 2 * l - 1) / (2 * l)) as i64;
            if c > 0 && s > 0 {
                let bc = BigInt::from(end_c[ep]);
                let bs = BigInt::from(end_s[ep]);
                let bl = BigInt::from(end_l[ep]);
                let bu = BigInt::from(unit);
                let two_cs = BigInt::from(2) * &bc * &bs;
                let a_num = &bu * (&bc + &bs) * &bl * &shift_scale;
                let a_val = (&a_num / &two_cs).to_i64().expect("chord_a overflow");
                let cs = &bc * &bs;
                let b_num = &bl * &bl * &shift_scale + &cs - BigInt::from(1);
                let b_val = (&b_num / &cs).to_i64().expect("chord_b overflow");
                // Verify b_val * end_xout[ep] never overflows i64 in chord_at_endpoint.
                b_val
                    .checked_mul(end_xout[ep])
                    .expect("chord_b * end_xout overflow");
                end_chord_a[ep] = a_val;
                end_chord_b[ep] = b_val;
            }
        }

        for b in 0..k {
            let mut w_min = i64::MAX;
            let mut r_max = 0i64;
            for ep in [b, b + 1] {
                let c = end_c[ep] as i128;
                let s = end_s[ep] as i128;
                let l = end_l[ep] as i128;
                let wv = (((unit as i128) * (c + s)) / (2 * l)) as i64;
                if wv < w_min {
                    w_min = wv;
                }
                let rv = (((own_radius as i128) * (c + s) + l - 1) / l) as i64;
                if rv > r_max {
                    r_max = rv;
                }
            }
            wall_off[b] = w_min;
            chord_plateau[b] = end_plateau[b].min(end_plateau[b + 1]);

            let lhs = ((spec.grid[b] + q) as i128).pow(2);
            let rhs = ((spec.grid[b + 1] + q) as i128).pow(2);
            if lhs <= two_q2 && two_q2 <= rhs {
                own_reach[b] = r_sqrt2_ceil;
                contains_pi4[b] = true;
            } else {
                own_reach[b] = r_max;
            }
        }

        // Keep anchor spacing at ~2.81 deg (128 anchors = 32 per quadrant, 0.03% cone loss):
        // K=256 -> stride 8 (128 anchors), K=128 -> stride 4 (128 anchors), K=64 -> stride 2, K<=32 -> 1.
        let anchor_stride = if let Some(ov) = anchor_stride_override {
            assert!(ov >= 1 && k % ov == 0 && (n_rays / ov) <= MAX_ANCHORS);
            ov
        } else if k >= 256 && k % 8 == 0 {
            8
        } else if k >= 128 && k % 4 == 0 {
            4
        } else if k >= 64 && k % 2 == 0 {
            2
        } else {
            1
        };
        let n_anchors = n_rays / anchor_stride;
        let anchors_per_quad = k / anchor_stride;
        assert!(n_anchors <= MAX_ANCHORS);
        let mut anchor_ray = Vec::with_capacity(n_anchors);
        let mut anchor_rx = Vec::with_capacity(n_anchors);
        let mut anchor_ry = Vec::with_capacity(n_anchors);
        let mut anchor_rl = Vec::with_capacity(n_anchors);
        for m in 0..n_anchors {
            let jr = m * anchor_stride;
            anchor_ray.push(jr);
            anchor_rx.push(ray_x[jr]);
            anchor_ry.push(ray_y[jr]);
            anchor_rl.push(ray_l[jr]);
        }

        let gcd_i128 = |mut a: i128, mut b: i128| -> i128 {
            a = a.abs();
            b = b.abs();
            while b != 0 {
                let t = a % b;
                a = b;
                b = t;
            }
            a.max(1)
        };

        let mut cone_a = vec![0i128; n_rays];
        let mut cone_b = vec![0i128; n_rays];
        let mut cone_d = vec![1i128; n_rays];
        let mut cone_den = vec![1i128; n_rays];
        let mut cone_num_a = vec![1i128; n_rays];
        let mut cone_den_a = vec![1i128; n_rays];
        let mut cone_num_b = vec![0i128; n_rays];
        let mut cone_den_b = vec![1i128; n_rays];
        let mut w_sec_a = vec![vec![0i64; n_anchors]; k];
        let mut w_sec_b = vec![vec![0i64; n_anchors]; k];

        for m in 0..n_anchors {
            let m_next = (m + 1) % n_anchors;
            let ja = anchor_ray[m];
            let jb = anchor_ray[m_next];
            let rxa = ray_x[ja] as i128;
            let rya = ray_y[ja] as i128;
            let rla = ray_l[ja] as i128;
            let rxb = ray_x[jb] as i128;
            let ryb = ray_y[jb] as i128;
            let rlb = ray_l[jb] as i128;

            let det = rxa * ryb - rya * rxb;
            assert!(det > 0, "anchor sector {m} must have strictly positive angle < pi");

            for off in 1..anchor_stride {
                let j = ja + off;
                let rxj = ray_x[j] as i128;
                let ryj = ray_y[j] as i128;
                let a_raw = rxj * ryb - ryj * rxb;
                let b_raw = rxa * ryj - rya * rxj;
                assert!(a_raw > 0 && b_raw > 0, "ray {j} not strictly inside cone {m}");
                assert_eq!(a_raw * rxa + b_raw * rxb, det * rxj);
                assert_eq!(a_raw * rya + b_raw * ryb, det * ryj);

                let g = gcd_i128(det, gcd_i128(a_raw, b_raw));
                let a_coef = a_raw / g;
                let b_coef = b_raw / g;
                let d_coef = det / g;
                let den = a_coef * rla + b_coef * rlb;

                cone_a[j] = a_coef;
                cone_b[j] = b_coef;
                cone_d[j] = d_coef;
                cone_den[j] = den;

                let na_raw = d_coef * rla;
                let ga = gcd_i128(na_raw, den);
                cone_num_a[j] = na_raw / ga;
                cone_den_a[j] = den / ga;

                let nb_raw = d_coef * rlb;
                let gb = gcd_i128(nb_raw, den);
                cone_num_b[j] = nb_raw / gb;
                cone_den_b[j] = den / gb;
            }

            // Zero-slope-loss per-sector W bounds.
            for b in 0..k {
                let wa0 = half_width[b][ja] as i128;
                let wb0 = half_width[b][jb] as i128;
                let mut max_du = 0i128;
                for off in 1..anchor_stride {
                    let j = ja + off;
                    let exc = cone_a[j] * wa0 + cone_b[j] * wb0
                        - cone_d[j] * (half_width[b][j] as i128);
                    if exc > 0 {
                        let du = (exc + cone_den[j] - 1) / cone_den[j];
                        if du > max_du {
                            max_du = du;
                        }
                    }
                }
                w_sec_a[b][m] = (wa0 - max_du * rla) as i64;
                w_sec_b[b][m] = (wb0 - max_du * rlb) as i64;
            }
        }

        // Soundness self-check: verify A_j * w_sec_a[b][m] + B_j * w_sec_b[b][m] <= D_j * W[b][j].
        for m in 0..n_anchors {
            let ja = anchor_ray[m];
            for off in 1..anchor_stride {
                let j = ja + off;
                for b in 0..k {
                    let lhs = cone_a[j] * (w_sec_a[b][m] as i128)
                        + cone_b[j] * (w_sec_b[b][m] as i128);
                    let rhs = cone_d[j] * (half_width[b][j] as i128);
                    assert!(
                        lhs <= rhs,
                        "w_sec soundness check failed at b={b}, j={j}: {lhs} > {rhs}"
                    );
                }
            }
        }

        // Build w_env using ONLY non-incident sectors of bin b (zero V-corner loss: <= 1 tick!).
        let mut min_w_sec_a = vec![i64::MAX; n_anchors];
        let mut min_w_sec_b = vec![i64::MAX; n_anchors];
        let mut w_env = vec![vec![0i64; n_anchors]; k];
        let mut min_w_env = vec![i64::MAX; n_anchors];
        let mut max_w_env = vec![0i64; n_anchors];
        let sectors_per_quad = k / anchor_stride;
        for b in 0..k {
            let inc_sec_mod = b / anchor_stride;
            for m in 0..n_anchors {
                if w_sec_a[b][m] < min_w_sec_a[m] {
                    min_w_sec_a[m] = w_sec_a[b][m];
                }
                if w_sec_b[b][m] < min_w_sec_b[m] {
                    min_w_sec_b[m] = w_sec_b[b][m];
                }
                let prev = (m + n_anchors - 1) % n_anchors;
                let mut w = half_width[b][m * anchor_stride];
                if anchor_stride > 1 {
                    if m % sectors_per_quad != inc_sec_mod {
                        w = w.min(w_sec_a[b][m]);
                    }
                    if prev % sectors_per_quad != inc_sec_mod {
                        w = w.min(w_sec_b[b][prev]);
                    }
                }
                w_env[b][m] = w;
                if w < min_w_env[m] {
                    min_w_env[m] = w;
                }
                if w > max_w_env[m] {
                    max_w_env[m] = w;
                }
            }
        }

        // Verify exact 90-degree periodicity of w_env and build compact K x anchors_per_quad table.
        let mut w_env_quad_flat = Vec::with_capacity(k * anchors_per_quad);
        for b in 0..k {
            for m in 0..n_anchors {
                assert_eq!(
                    w_env[b][m],
                    w_env[b][m % anchors_per_quad],
                    "w_env 90-deg periodicity failed at b={b}, m={m}"
                );
            }
            w_env_quad_flat.extend_from_slice(&w_env[b][..anchors_per_quad]);
        }

        // Soundness self-check for w_env on ALL non-incident sectors!
        if anchor_stride > 1 {
            for b in 0..k {
                let inc_sec_mod = b / anchor_stride;
                for m in 0..n_anchors {
                    if m % sectors_per_quad == inc_sec_mod {
                        continue;
                    }
                    let m_next = (m + 1) % n_anchors;
                    let ja = anchor_ray[m];
                    for off in 1..anchor_stride {
                        let j = ja + off;
                        let lhs = cone_a[j] * (w_env[b][m] as i128)
                            + cone_b[j] * (w_env[b][m_next] as i128);
                        let rhs = cone_d[j] * (half_width[b][j] as i128);
                        assert!(lhs <= rhs, "w_env non-incident soundness failed at b={b}, j={j}");
                    }
                }
            }
        }

        // Exact sector_bin_mask[m] and verified sector_out_slack[j] for O(S) sound s_all[j]!
        let mut sector_bin_mask = vec![AngleMask::EMPTY; n_anchors];
        let mut sector_out_slack = vec![0i128; n_rays];
        for m in 0..n_anchors {
            let m_next = (m + 1) % n_anchors;
            let ja = anchor_ray[m];
            let jb = anchor_ray[m_next];
            let a0 = ja % k;
            let mut smask = AngleMask::EMPTY;
            for off in 0..anchor_stride {
                smask.set((a0 + off) % k);
            }
            sector_bin_mask[m] = smask;

            for off in 1..anchor_stride {
                let j = ja + off;
                let mut max_exc = 0i128;
                for b1 in 0..k {
                    if smask.contains(b1) {
                        continue;
                    }
                    let lhs = cone_a[j] * (half_width[b1][ja] as i128)
                        + cone_b[j] * (half_width[b1][jb] as i128);
                    let rhs = cone_d[j] * (half_width[b1][j] as i128);
                    if lhs > rhs {
                        let exc = lhs - rhs;
                        if exc > max_exc {
                            max_exc = exc;
                        }
                    }
                }
                sector_out_slack[j] = max_exc;
                for b1 in 0..k {
                    if smask.contains(b1) {
                        continue;
                    }
                    let lhs = cone_a[j] * (half_width[b1][ja] as i128)
                        + cone_b[j] * (half_width[b1][jb] as i128)
                        - sector_out_slack[j];
                    let rhs = cone_d[j] * (half_width[b1][j] as i128);
                    assert!(lhs <= rhs, "sector_out_slack failed at b1={b1}, j={j}");
                }
            }
        }

        // Chunked angular bins for O(N_CHUNKS) sound lower bound on s_all[j] (8 bins/chunk for K=128 & K=256).
        let n_chunks = if k >= 256 && k % 32 == 0 {
            32
        } else if k >= 16 && k % 16 == 0 {
            16
        } else if k >= 8 && k % 8 == 0 {
            8
        } else if k >= 4 && k % 4 == 0 {
            4
        } else {
            1
        };
        assert!(n_chunks <= MAX_CHUNKS);
        let chunk_sz = k / n_chunks;
        let mut chunk_masks = vec![AngleMask::EMPTY; n_chunks];
        let mut chunk_min_w_quad = vec![vec![i64::MAX; k]; n_chunks];
        for c in 0..n_chunks {
            let mut cm = AngleMask::EMPTY;
            for b in (c * chunk_sz)..((c + 1) * chunk_sz) {
                cm.set(b);
                let quad = &half_width_quad_flat[b * k..(b + 1) * k];
                for j in 0..k {
                    let w = quad[j];
                    if w < chunk_min_w_quad[c][j] {
                        chunk_min_w_quad[c][j] = w;
                    }
                }
            }
            chunk_masks[c] = cm;
        }

        // Coarse all-sector positive-cone tables (32 anchors -> 11.25 deg spacing for K=128 and K=256).
        let coarse_stride = if k >= 256 && k % 32 == 0 {
            32
        } else if k >= 64 && k % 16 == 0 {
            16
        } else {
            anchor_stride
        };
        let n_coarse = n_rays / coarse_stride;
        let coarse_per_quad = k / coarse_stride;
        assert!(n_coarse <= MAX_COARSE);
        let mut coarse_rx = Vec::with_capacity(n_coarse);
        let mut coarse_ry = Vec::with_capacity(n_coarse);
        let mut coarse_rl = Vec::with_capacity(n_coarse);
        for m in 0..n_coarse {
            let jr = m * coarse_stride;
            coarse_rx.push(ray_x[jr]);
            coarse_ry.push(ray_y[jr]);
            coarse_rl.push(ray_l[jr]);
        }
        let mut c_cone_a = vec![0i128; n_rays];
        let mut c_cone_b = vec![0i128; n_rays];
        let mut c_cone_d = vec![1i128; n_rays];
        let mut c_cone_den = vec![1i128; n_rays];
        let mut c_cone_num_a = vec![0i128; n_rays];
        let mut c_cone_den_a = vec![1i128; n_rays];
        let mut c_cone_num_b = vec![0i128; n_rays];
        let mut c_cone_den_b = vec![1i128; n_rays];
        let mut w_coarse = vec![vec![0i64; n_coarse]; k];
        for b in 0..k {
            for m in 0..n_coarse {
                w_coarse[b][m] = half_width[b][m * coarse_stride];
            }
        }
        if coarse_stride > 1 {
            for m in 0..n_coarse {
                let m_next = (m + 1) % n_coarse;
                let ja = m * coarse_stride;
                let jb = m_next * coarse_stride;
                let rxa = ray_x[ja] as i128;
                let rya = ray_y[ja] as i128;
                let rla = ray_l[ja] as i128;
                let rxb = ray_x[jb] as i128;
                let ryb = ray_y[jb] as i128;
                let rlb = ray_l[jb] as i128;
                let det = rxa * ryb - rya * rxb;
                assert!(det > 0, "coarse sector {m} det <= 0");
                for off in 1..coarse_stride {
                    let j = ja + off;
                    let rxj = ray_x[j] as i128;
                    let ryj = ray_y[j] as i128;
                    let a_raw = rxj * ryb - ryj * rxb;
                    let b_raw = rxa * ryj - rya * rxj;
                    assert!(a_raw > 0 && b_raw > 0);
                    let g = gcd_i128(det, gcd_i128(a_raw, b_raw));
                    let a_coef = a_raw / g;
                    let b_coef = b_raw / g;
                    let d_coef = det / g;
                    let den = a_coef * rla + b_coef * rlb;
                    c_cone_a[j] = a_coef;
                    c_cone_b[j] = b_coef;
                    c_cone_d[j] = d_coef;
                    c_cone_den[j] = den;
                    let na_raw = d_coef * rla;
                    let ga = gcd_i128(na_raw, den);
                    c_cone_num_a[j] = na_raw / ga;
                    c_cone_den_a[j] = den / ga;
                    let nb_raw = d_coef * rlb;
                    let gb = gcd_i128(nb_raw, den);
                    c_cone_num_b[j] = nb_raw / gb;
                    c_cone_den_b[j] = den / gb;
                }
                for b in 0..k {
                    let wa0 = half_width[b][ja] as i128;
                    let wb0 = half_width[b][jb] as i128;
                    let mut max_du = 0i128;
                    for off in 1..coarse_stride {
                        let j = ja + off;
                        let exc = c_cone_a[j] * wa0 + c_cone_b[j] * wb0
                            - c_cone_d[j] * (half_width[b][j] as i128);
                        if exc > 0 {
                            let du = (exc + c_cone_den[j] - 1) / c_cone_den[j];
                            if du > max_du {
                                max_du = du;
                            }
                        }
                    }
                    let wa = (wa0 - max_du * rla) as i64;
                    let wb = (wb0 - max_du * rlb) as i64;
                    if wa < w_coarse[b][m] {
                        w_coarse[b][m] = wa;
                    }
                    if wb < w_coarse[b][m_next] {
                        w_coarse[b][m_next] = wb;
                    }
                }
            }
            // Soundness self-check across ALL sectors and ALL bins!
            for b in 0..k {
                for m in 0..n_coarse {
                    let m_next = (m + 1) % n_coarse;
                    let ja = m * coarse_stride;
                    for off in 1..coarse_stride {
                        let j = ja + off;
                        let lhs = c_cone_a[j] * (w_coarse[b][m] as i128)
                            + c_cone_b[j] * (w_coarse[b][m_next] as i128);
                        let rhs = c_cone_d[j] * (half_width[b][j] as i128);
                        assert!(lhs <= rhs, "w_coarse soundness failed at b={b}, j={j}");
                    }
                }
            }
        }
        let mut min_w_coarse = vec![i64::MAX; n_coarse];
        let mut max_w_coarse = vec![i64::MIN; n_coarse];
        let mut w_coarse_quad_flat = Vec::with_capacity(k * coarse_per_quad);
        for b in 0..k {
            for m in 0..n_coarse {
                assert_eq!(
                    w_coarse[b][m],
                    w_coarse[b][m % coarse_per_quad],
                    "w_coarse 90-deg periodicity failed at b={b}, m={m}"
                );
                let w = w_coarse[b][m];
                if w < min_w_coarse[m] {
                    min_w_coarse[m] = w;
                }
                if w > max_w_coarse[m] {
                    max_w_coarse[m] = w;
                }
            }
            w_coarse_quad_flat.extend_from_slice(&w_coarse[b][..coarse_per_quad]);
        }

        Ok(Self {
            k,
            n_words,
            q,
            unit,
            half_board,
            own_radius,
            end_c,
            end_s,
            end_l,
            ray_x,
            ray_y,
            ray_l,
            tolk_ticks,
            half_width,
            half_width_quad_flat,
            min_half_width_quad,
            max_half_width_quad,
            wall_off,
            own_reach,
            chord_plateau,
            end_plateau,
            end_xout,
            end_chord_a,
            end_chord_b,
            contains_pi4,
            u_sqrt2_floor,
            anchor_stride,
            n_anchors,
            anchors_per_quad,
            anchor_ray,
            anchor_rx,
            anchor_ry,
            anchor_rl,
            w_sec_a,
            w_sec_b,
            min_w_sec_a,
            min_w_sec_b,
            w_env,
            w_env_quad_flat,
            min_w_env,
            max_w_env,
            sector_bin_mask,
            sector_out_slack,
            cone_a,
            cone_b,
            cone_d,
            cone_den,
            cone_num_a,
            cone_den_a,
            cone_num_b,
            cone_den_b,
            n_chunks,
            chunk_masks,
            chunk_min_w_quad,
            coarse_stride,
            n_coarse,
            coarse_per_quad,
            coarse_rx,
            coarse_ry,
            coarse_rl,
            c_cone_a,
            c_cone_b,
            c_cone_d,
            c_cone_den,
            c_cone_num_a,
            c_cone_den_a,
            c_cone_num_b,
            c_cone_den_b,
            w_coarse_quad_flat,
            min_w_coarse,
            max_w_coarse,
        })
    }

    #[inline]
    fn chord_at_endpoint(&self, ep: usize, delta: i64) -> i64 {
        if delta >= self.end_xout[ep] {
            return 0;
        }
        let b_coef = self.end_chord_b[ep];
        if b_coef == 0 {
            return if 2 * delta < self.unit {
                self.unit
            } else {
                0
            };
        }
        let diff = self.end_chord_a[ep] - b_coef * delta;
        if diff <= 0 {
            return 0;
        }
        (diff >> 24).min(self.end_plateau[ep])
    }

    /// Exact integer lower bound on the open chord length of a unit square in bin `b`
    /// whose center is at distance `<= delta` from an axis-aligned line.
    #[inline]
    pub fn chord_lb(&self, b: usize, delta: i64) -> i64 {
        let d = delta.max(0);
        let mut lb = self.chord_at_endpoint(b, d).min(self.chord_at_endpoint(b + 1, d));
        if self.contains_pi4[b] {
            let at_pi4 = (self.u_sqrt2_floor - 2 * d).max(0);
            lb = lb.min(at_pi4);
        }
        lb
    }

    #[inline]
    fn forbid_at_endpoint(&self, ep: usize, slack: i64) -> Option<i64> {
        let b_coef = self.end_chord_b[ep];
        if b_coef == 0 {
            if self.unit <= slack {
                return None;
            }
            return Some((self.unit - 1) / 2);
        }
        if self.end_plateau[ep] <= slack {
            return None;
        }
        let target = (slack + 1) << 24;
        let num = self.end_chord_a[ep] - target;
        if num < 0 {
            return None;
        }
        Some(num / b_coef)
    }

    /// Largest distance `delta_forbid >= 0` such that `chord_lb(b, delta_forbid) > slack`.
    /// Returns `None` if no distance guarantees chord > slack.
    #[inline]
    pub fn forbidden_slab_radius(&self, b: usize, slack: i64) -> Option<i64> {
        if slack < 0 {
            return Some(self.wall_off[b].saturating_sub(1));
        }
        let d0 = self.forbid_at_endpoint(b, slack)?;
        let d1 = self.forbid_at_endpoint(b + 1, slack)?;
        let mut d = d0.min(d1);
        if self.contains_pi4[b] {
            if self.u_sqrt2_floor <= slack {
                return None;
            }
            let dpi4 = (self.u_sqrt2_floor - (slack + 1)) / 2;
            d = d.min(dpi4);
        }
        if d >= 0 {
            Some(d)
        } else {
            None
        }
    }

    /// For bin `b`, returns the 8 incident ray indices:
    /// `(b + q*K) % (4K)` and `(b + 1 + q*K) % (4K)` for q in 0..4.
    #[inline]
    pub fn incident_rays(&self, b: usize) -> [usize; 8] {
        let k = self.k;
        let n_rays = 4 * k;
        [
            b,
            (b + 1) % n_rays,
            b + k,
            (b + 1 + k) % n_rays,
            b + 2 * k,
            (b + 1 + 2 * k) % n_rays,
            b + 3 * k,
            (b + 1 + 3 * k) % n_rays,
        ]
    }
}
