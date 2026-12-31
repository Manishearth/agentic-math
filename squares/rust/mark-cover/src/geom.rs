use num_bigint::BigInt;
use num_traits::ToPrimitive;

use crate::cert::AngleBinSpec;

/// Standard K = 128 angle bins on Q = 2000.
pub const DEFAULT_K: usize = 128;
pub const DEFAULT_Q: i64 = 2000;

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

/// Build the default K = 128 rational Weierstrass grid t_k = grid[k] / Q on [0, 1],
/// spaced nearly uniformly in angle theta = 2 * atan(t) in [0, pi/2].
pub fn default_angle_bins(k: usize, q: i64) -> AngleBinSpec {
    assert!(k >= 4 && k <= 128 && q >= k as i64 * 4);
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
    /// Exact integer half-width lower bound W[bin][ray] (size K x 4K), plus flat layout.
    pub half_width: Vec<Vec<i64>>,
    pub half_width_flat: Vec<i64>,
    /// Exact min and max of half_width[b][j] over all b in 0..K (size 4K).
    pub min_half_width: Vec<i64>,
    pub max_half_width: Vec<i64>,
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
    pub anchor_ray: Vec<usize>,
    pub anchor_rx: Vec<i64>,
    pub anchor_ry: Vec<i64>,
    pub anchor_rl: Vec<i64>,
    /// Per-sector interior-ray lower bounds W_sec_a[b][m], W_sec_b[b][m] (size K x M).
    /// Satisfy A_j * W_sec_a[b][m] + B_j * W_sec_b[b][m] <= D_j * W[b][j] for all j in m*S+1..m*S+S.
    pub w_sec_a: Vec<Vec<i64>>,
    pub w_sec_b: Vec<Vec<i64>>,
    pub min_w_sec_a: Vec<i64>,
    pub min_w_sec_b: Vec<i64>,
    /// Unified zero-slope-loss per-anchor half-width table W_env[b][a] (size K x M), plus flat layout.
    pub w_env: Vec<Vec<i64>>,
    pub w_env_flat: Vec<i64>,
    pub min_w_env: Vec<i64>,
    pub max_w_env: Vec<i64>,
    /// For each sector m, bitmask of the `anchor_stride` bins b1 whose incident rays fall strictly inside sector m.
    pub sector_bin_mask: Vec<u128>,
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

    /// Chunked angular bins for chunk-pruned exact s_all[j].
    pub n_chunks: usize,
    pub chunk_masks: Vec<u128>,
    pub chunk_min_w: Vec<Vec<i64>>, // [chunk][ray]

    /// Coarse all-sector positive-cone tables (stride 16 -> 32 anchors for K=128)
    /// for ultra-fast sound Phase A convergence before exact Phase B polish.
    pub coarse_stride: usize,
    pub n_coarse: usize,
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
    pub w_coarse_flat: Vec<i64>, // [b * n_coarse + m]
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
        let k = spec.k;
        let q = spec.q;
        if k < 4 || k > 128 {
            return Err(format!("angle bin count K={k} must be in 4..=128"));
        }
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

        // Exact half-width table W[b][j].
        let mut half_width = vec![vec![0i64; n_rays]; k];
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
            for j in 0..n_rays {
                let j_mod = j % k;
                if j_mod == b || j_mod == b_next_mod {
                    // Incident ray: exact floor(0.5 * U * l_j * cos(dtheta_b / 2))
                    // = isqrt(floor((U * l_j * d_b)^2 / (4 * (a_b^2 + d_b^2))))
                    let num_base = &big_u * BigInt::from(ray_l[j]) * &d_b;
                    let radicand = (&num_base * &num_base) / &denom;
                    let w = radicand.sqrt().to_i64().expect("half_width overflow");
                    half_width[b][j] = w;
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
                    half_width[b][j] = best as i64;
                }
            }
        }

        let mut min_half_width = vec![i64::MAX; n_rays];
        let mut max_half_width = vec![0i64; n_rays];
        for b in 0..k {
            for j in 0..n_rays {
                let w = half_width[b][j];
                if w < min_half_width[j] {
                    min_half_width[j] = w;
                }
                if w > max_half_width[j] {
                    max_half_width[j] = w;
                }
            }
        }

        // Exact wall_off, own_reach, chord_plateau, cs_num/cs_den per bin.
        let mut wall_off = vec![0i64; k];
        let mut own_reach = vec![0i64; k];
        let mut chord_plateau = vec![0i64; k];
        let mut end_plateau = vec![0i64; k + 1];
        let mut end_xout = vec![0i64; k + 1];
        let mut end_chord_a = vec![0i64; k + 1];
        let mut end_chord_b = vec![0i64; k + 1];
        let mut contains_pi4 = vec![false; k];

        let two_q2 = 2 * (q as i128) * (q as i128);
        // Exact ceil(own_radius * sqrt(2)) = isqrt(2*R^2 - 1) + 1
        let r_sqrt2_ceil = {
            let two_r2 = BigInt::from(2) * BigInt::from(own_radius) * BigInt::from(own_radius);
            let s = (&two_r2 - BigInt::from(1)).sqrt() + BigInt::from(1);
            s.to_i64().unwrap()
        };
        // Exact floor(U * sqrt(2)) = isqrt(2 * U^2)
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

        // Keep anchor spacing at ~2.81 deg (128 anchors, 0.03% = 0.00015 U cone loss):
        // K=128 -> stride 4, K=64 -> stride 2, K<=32 -> stride 1 (exact raw rays!).
        let anchor_stride = if k >= 128 && k % 4 == 0 {
            4
        } else if k >= 64 && k % 2 == 0 {
            2
        } else {
            1
        };
        let n_anchors = n_rays / anchor_stride;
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

            // Zero-slope-loss per-sector W bounds: start at exact endpoints (W[b][ja], W[b][jb])
            // and subtract ONLY the exact minimal positive deficit over off in 1..anchor_stride!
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

        // Soundness self-check: verify A_j * w_sec_a[b][m] + B_j * w_sec_b[b][m] <= D_j * W[b][j]
        // for every bin b and every interior ray j in sector m.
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
        // The 4 incident sectors of bin b (m = b/S + q*(K/S)) are checked with exact raw rays.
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
        let mut sector_bin_mask = vec![0u128; n_anchors];
        let mut sector_out_slack = vec![0i128; n_rays];
        for m in 0..n_anchors {
            let m_next = (m + 1) % n_anchors;
            let ja = anchor_ray[m];
            let jb = anchor_ray[m_next];
            let a0 = ja % k;
            let mut smask = 0u128;
            for off in 0..anchor_stride {
                smask |= 1u128 << ((a0 + off) % k);
            }
            sector_bin_mask[m] = smask;

            for off in 1..anchor_stride {
                let j = ja + off;
                let mut max_exc = 0i128;
                for b1 in 0..k {
                    if (smask & (1u128 << b1)) != 0 {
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
                // Soundness self-check: for every b1 outside sector_bin_mask[m],
                // A_j * W[b1][ja] + B_j * W[b1][jb] - sector_out_slack[j] <= D_j * W[b1][j].
                for b1 in 0..k {
                    if (smask & (1u128 << b1)) != 0 {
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

        // Chunked angular bins for O(N_CHUNKS) sound lower bound on s_all[j].
        let n_chunks = if k >= 16 && k % 16 == 0 {
            16
        } else if k >= 8 && k % 8 == 0 {
            8
        } else if k >= 4 && k % 4 == 0 {
            4
        } else {
            1
        };
        let chunk_sz = k / n_chunks;
        let mut chunk_masks = vec![0u128; n_chunks];
        let mut chunk_min_w = vec![vec![i64::MAX; n_rays]; n_chunks];
        for c in 0..n_chunks {
            let mut cm = 0u128;
            for b in (c * chunk_sz)..((c + 1) * chunk_sz) {
                cm |= 1u128 << b;
                for j in 0..n_rays {
                    let w = half_width[b][j];
                    if w < chunk_min_w[c][j] {
                        chunk_min_w[c][j] = w;
                    }
                }
            }
            chunk_masks[c] = cm;
        }

        let mut half_width_flat = Vec::with_capacity(k * n_rays);
        for b in 0..k {
            half_width_flat.extend_from_slice(&half_width[b]);
        }
        let mut w_env_flat = Vec::with_capacity(k * n_anchors);
        for b in 0..k {
            w_env_flat.extend_from_slice(&w_env[b]);
        }

        // Build coarse all-sector positive-cone tables (stride = 16 for K=128 -> 32 anchors!).
        let coarse_stride = if k >= 64 && k % 16 == 0 {
            16
        } else {
            anchor_stride
        };
        let n_coarse = n_rays / coarse_stride;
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
        let mut w_coarse_flat = Vec::with_capacity(k * n_coarse);
        for b in 0..k {
            for m in 0..n_coarse {
                let w = w_coarse[b][m];
                w_coarse_flat.push(w);
                if w < min_w_coarse[m] {
                    min_w_coarse[m] = w;
                }
                if w > max_w_coarse[m] {
                    max_w_coarse[m] = w;
                }
            }
        }

        Ok(Self {
            k,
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
            half_width,
            half_width_flat,
            min_half_width,
            max_half_width,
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
            anchor_ray,
            anchor_rx,
            anchor_ry,
            anchor_rl,
            w_sec_a,
            w_sec_b,
            min_w_sec_a,
            min_w_sec_b,
            w_env,
            w_env_flat,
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
            chunk_min_w,
            coarse_stride,
            n_coarse,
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
            w_coarse_flat,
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
            // Axis-aligned endpoint (c == 0 or s == 0)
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
    /// Exact by quasiconcavity of `(U*u - 2*delta) / (u^2 - 1)` in `u = cos + sin`.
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
