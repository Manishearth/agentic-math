//! Completely independent exact-arithmetic verifier for mark-cover certificates.
//!
//! Uses ZERO floating-point decisions and ZERO shortcut envelopes:
//! - Part 1: exact BigRational strip-sweep verification over [0, 1]
//! - Part 2: exhaustive verification over ALL C(M, M-n) subsets and D4 bijections
//! - Part 3: independent exact-integer replay of every core's proof tree using raw antipodal rays

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive};
use rayon::prelude::*;
use std::collections::HashSet;
use std::time::Instant;

use crate::cert::{AngleBinSpec, Certificate, CoreCert, LeafReason, ProofNode};
use crate::poly::{is_strictly_tighter, Poly};

#[derive(Debug, Clone)]
pub struct VerifyReport {
    pub part1_intervals: usize,
    pub part1_slices: usize,
    pub part1_secs: f64,
    pub part2_subsets: usize,
    pub part2_orbits: usize,
    pub part2_secs: f64,
    pub part3_cores: usize,
    pub part3_leaves: usize,
    pub part3_max_depth: usize,
    pub part3_secs: f64,
    pub total_secs: f64,
}

// ============================================================================
// Independent exact arithmetic helpers
// ============================================================================

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn rat_i(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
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

fn apply_d4_independent(d4_id: u8, [x, y]: [i64; 2]) -> Result<[i64; 2], String> {
    match d4_id {
        0 => Ok([x, y]),
        1 => Ok([-y, x]),
        2 => Ok([-x, -y]),
        3 => Ok([y, -x]),
        4 => Ok([-x, y]),
        5 => Ok([x, -y]),
        6 => Ok([y, x]),
        7 => Ok([-y, -x]),
        _ => Err(format!("invalid D4 element id {d4_id}")),
    }
}

// ============================================================================
// Part 1: Independent Exact BigRational Strip-Cover Verifier
// ============================================================================

fn verify_part1_independent(cert: &Certificate) -> Result<(usize, usize), String> {
    if cert.unit <= 0 || cert.half_board <= 0 {
        return Err("unit and half_board must be strictly positive".to_string());
    }
    if cert.own_radius <= 0 || 2 * cert.own_radius >= cert.unit {
        return Err(format!(
            "own_radius={} violates 0 < 2*R < unit={}",
            cert.own_radius, cert.unit
        ));
    }
    if cert.marks.len() <= cert.n || cert.marks.len() > 64 {
        return Err(format!(
            "invalid mark count {} for n={}",
            cert.marks.len(),
            cert.n
        ));
    }
    let mut seen_marks = HashSet::new();
    for (i, &[x, y]) in cert.marks.iter().enumerate() {
        if x.abs() > cert.half_board || y.abs() > cert.half_board {
            return Err(format!(
                "mark {i} ({x}, {y}) lies outside [-H, H]^2 (H={})",
                cert.half_board
            ));
        }
        if !seen_marks.insert([x, y]) {
            return Err(format!("duplicate mark at ({x}, {y})"));
        }
    }

    let p1 = &cert.part1;
    if p1.qt <= 0 || p1.intervals.is_empty() {
        return Err("Part 1 must have qt > 0 and non-empty intervals".to_string());
    }

    let one = rat_i(1);
    let two = rat_i(2);
    let half_u = rat(cert.unit, 2);
    let h_rat = rat_i(cert.half_board);
    let r_rat = rat_i(cert.own_radius);
    let tau_limit = rat(2, 5);

    let h_fn = |t: &BigRational| -> BigRational {
        let t2 = t * t;
        (&half_u * (&one + &two * t - &t2)) / (&one + &t2)
    };

    let mut cur_t = 0i64;
    let mut total_slices = 0usize;

    for (iv_i, iv) in p1.intervals.iter().enumerate() {
        if iv.t0_num != cur_t {
            return Err(format!(
                "Part 1 interval {iv_i} starts at {}, expected {cur_t}",
                iv.t0_num
            ));
        }
        if iv.t1_num <= iv.t0_num || iv.t1_num > p1.qt {
            return Err(format!(
                "Part 1 interval {iv_i} invalid range [{}, {}]",
                iv.t0_num, iv.t1_num
            ));
        }
        cur_t = iv.t1_num;

        let t0 = rat(iv.t0_num, p1.qt);
        let t1 = rat(iv.t1_num, p1.qt);
        let tm = (&t0 + &t1) / &two;
        let tau_max = ((&t1 - &t0) / &two) / (&one + &t0 * &tm);
        if tau_max > tau_limit {
            return Err(format!(
                "Part 1 interval {iv_i} has tau_max = {tau_max} > 2/5"
            ));
        }

        let tm2 = &tm * &tm;
        let den_m = &one + &tm2;
        let cm = (&one - &tm2) / &den_m;
        let sm = (&two * &tm) / &den_m;
        if !cm.is_positive() || !sm.is_positive() {
            return Err(format!("Part 1 interval {iv_i} non-positive cm/sm"));
        }

        let h0 = h_fn(&t0);
        let h1 = h_fn(&t1);
        let b_bound = &h_rat - if h0 <= h1 { h0 } else { h1 };
        if !b_bound.is_positive() {
            return Err(format!("Part 1 interval {iv_i} non-positive center bound"));
        }

        let tau2 = &tau_max * &tau_max;
        let s_tau = (&one + &two * &tau_max - &tau2) / (&one + &tau2);
        let r_eff = &r_rat / &s_tau;
        let two_r = &r_eff + &r_eff;
        let u_max = &b_bound * (&cm + &sm);

        let rot_marks: Vec<(BigRational, BigRational)> = cert
            .marks
            .iter()
            .map(|&[mx, my]| {
                let x = rat_i(mx);
                let y = rat_i(my);
                (&cm * &x + &sm * &y, -&sm * &x + &cm * &y)
            })
            .collect();

        if iv.slices.is_empty() {
            return Err(format!("Part 1 interval {iv_i} has no slices"));
        }
        if rat_i(iv.slices[0].u_lo) > -&u_max {
            return Err(format!(
                "Part 1 interval {iv_i} left slice {} > -u_max",
                iv.slices[0].u_lo
            ));
        }

        let mut prev_u = iv.slices[0].u_lo;
        for (si, sl) in iv.slices.iter().enumerate() {
            if sl.u_lo != prev_u || sl.u_lo >= sl.u_hi {
                return Err(format!(
                    "Part 1 interval {iv_i} slice {si} bad u-span [{}, {}] (expected start {prev_u})",
                    sl.u_lo, sl.u_hi
                ));
            }
            if sl.marks.is_empty() {
                return Err(format!("Part 1 interval {iv_i} slice {si} empty marks"));
            }
            prev_u = sl.u_hi;
            let ul = rat_i(sl.u_lo);
            let uh = rat_i(sl.u_hi);

            let v_lo_1 = (&cm * &ul - &b_bound) / &sm;
            let v_lo_2 = (-&b_bound - &sm * &uh) / &cm;
            let v_lo = if v_lo_1 >= v_lo_2 { v_lo_1 } else { v_lo_2 };

            let v_hi_1 = (&cm * &uh + &b_bound) / &sm;
            let v_hi_2 = (&b_bound - &sm * &ul) / &cm;
            let v_hi = if v_hi_1 <= v_hi_2 { v_hi_1 } else { v_hi_2 };

            for &mi in &sl.marks {
                if mi >= rot_marks.len() {
                    return Err(format!(
                        "Part 1 interval {iv_i} slice {si} invalid mark {mi}"
                    ));
                }
                let u = &rot_marks[mi].0;
                if u - &r_eff > ul || u + &r_eff < uh {
                    return Err(format!(
                        "Part 1 interval {iv_i} slice {si} mark {mi} misses horizontal span"
                    ));
                }
            }

            let first_v = &rot_marks[sl.marks[0]].1;
            if first_v - &r_eff > v_lo {
                return Err(format!(
                    "Part 1 interval {iv_i} slice {si} misses bottom boundary"
                ));
            }
            for w in sl.marks.windows(2) {
                let va = &rot_marks[w[0]].1;
                let vb = &rot_marks[w[1]].1;
                if vb - va > two_r {
                    return Err(format!(
                        "Part 1 interval {iv_i} slice {si} vertical gap between {} and {}",
                        w[0], w[1]
                    ));
                }
            }
            let last_v = &rot_marks[*sl.marks.last().unwrap()].1;
            if last_v + &r_eff < v_hi {
                return Err(format!(
                    "Part 1 interval {iv_i} slice {si} misses top boundary"
                ));
            }
            total_slices += 1;
        }

        if rat_i(prev_u) < u_max {
            return Err(format!(
                "Part 1 interval {iv_i} right slice {prev_u} < +u_max"
            ));
        }
    }

    if cur_t != p1.qt {
        return Err(format!(
            "Part 1 intervals end at {cur_t}, expected {}",
            p1.qt
        ));
    }
    Ok((p1.intervals.len(), total_slices))
}

// ============================================================================
// Part 2: Independent Exhaustive Verification over ALL C(M, M-n) Subsets
// ============================================================================

fn verify_part2_independent(cert: &Certificate) -> Result<(usize, usize), String> {
    let m = cert.marks.len();
    let k_holes = m - cert.n;

    if cert.part2.symmetries.is_empty() {
        return Err("Part 2 symmetries list is empty".to_string());
    }

    // Verify every symmetry is a true D4 bijection of cert.marks.
    let mut sym_perms: Vec<Vec<usize>> = Vec::with_capacity(cert.part2.symmetries.len());
    for (si, sym) in cert.part2.symmetries.iter().enumerate() {
        if sym.perm.len() != m {
            return Err(format!(
                "Part 2 symmetry {si} perm len {} != {m}",
                sym.perm.len()
            ));
        }
        let mut seen = vec![false; m];
        for (i, &j) in sym.perm.iter().enumerate() {
            if j >= m || seen[j] {
                return Err(format!("Part 2 symmetry {si} is not a bijection"));
            }
            seen[j] = true;
            let expected = apply_d4_independent(sym.d4_id, cert.marks[i])?;
            if cert.marks[j] != expected {
                return Err(format!(
                    "Part 2 symmetry {si} ({}) maps mark {i} {:?} -> {:?}, expected {:?}",
                    sym.name, cert.marks[i], cert.marks[j], expected
                ));
            }
        }
        sym_perms.push(sym.perm.clone());
    }

    // Build all symmetry images of all Part 3 cores.
    let mut core_images: Vec<u64> = Vec::new();
    for core in &cert.part3.cores {
        let mut cmask = 0u64;
        for &mi in &core.marks {
            if mi >= m {
                return Err(format!("Core {} has invalid mark {mi}", core.id));
            }
            cmask |= 1u64 << mi;
        }
        for perm in &sym_perms {
            let mut img = 0u64;
            let mut tmp = cmask;
            while tmp != 0 {
                let i = tmp.trailing_zeros() as usize;
                tmp &= tmp - 1;
                img |= 1u64 << perm[i];
            }
            core_images.push(img);
        }
    }
    core_images.sort_unstable();
    core_images.dedup();

    // Exhaustively enumerate ALL C(m, k_holes) subsets and verify EVERY single one is refuted!
    let mut total_subsets = 0usize;
    let mut canon_orbits = HashSet::new();
    let mut cur = Vec::with_capacity(k_holes);

    fn dfs_subsets(
        start: usize,
        m: usize,
        rem: usize,
        cur: &mut Vec<usize>,
        sym_perms: &[Vec<usize>],
        core_images: &[u64],
        total_subsets: &mut usize,
        canon_orbits: &mut HashSet<u64>,
    ) -> Result<(), String> {
        if rem == 0 {
            let mut u_mask = 0u64;
            for &i in cur.iter() {
                u_mask |= 1u64 << i;
            }
            *total_subsets += 1;

            // Compute canonical orbit representative.
            let mut best = u_mask;
            for perm in sym_perms {
                let mut img = 0u64;
                let mut tmp = u_mask;
                while tmp != 0 {
                    let i = tmp.trailing_zeros() as usize;
                    tmp &= tmp - 1;
                    img |= 1u64 << perm[i];
                }
                if img < best {
                    best = img;
                }
            }
            canon_orbits.insert(best);

            // Check that at least one core image is completely disjoint from u_mask
            // (i.e., fully contained in occupied marks M \ U).
            let refuted = core_images.iter().any(|&cm| (cm & u_mask) == 0);
            if !refuted {
                return Err(format!(
                    "Uncovered hole subset {:?} is NOT refuted by any symmetry image of any Part 3 core!",
                    cur
                ));
            }
            return Ok(());
        }
        if start + rem > m {
            return Ok(());
        }
        for i in start..=(m - rem) {
            cur.push(i);
            dfs_subsets(
                i + 1,
                m,
                rem - 1,
                cur,
                sym_perms,
                core_images,
                total_subsets,
                canon_orbits,
            )?;
            cur.pop();
        }
        Ok(())
    }

    dfs_subsets(
        0,
        m,
        k_holes,
        &mut cur,
        &sym_perms,
        &core_images,
        &mut total_subsets,
        &mut canon_orbits,
    )?;

    if total_subsets != cert.part2.num_subsets {
        return Err(format!(
            "Part 2 num_subsets mismatch: cert={}, verified={}",
            cert.part2.num_subsets, total_subsets
        ));
    }
    if canon_orbits.len() != cert.part2.num_orbits {
        return Err(format!(
            "Part 2 num_orbits mismatch: cert={}, verified={}",
            cert.part2.num_orbits,
            canon_orbits.len()
        ));
    }

    Ok((total_subsets, canon_orbits.len()))
}

// ============================================================================
// Part 3: Independent Exact-Integer Raw-Ray Proof Tree Verifier
// ============================================================================

struct VerifierGeom {
    k: usize,
    unit: i64,
    half_board: i64,
    own_radius: i64,
    end_c: Vec<i64>,
    end_s: Vec<i64>,
    end_l: Vec<i64>,
    ray_x: Vec<i64>,
    ray_y: Vec<i64>,
    ray_l: Vec<i64>,
    half_width: Vec<Vec<i64>>,
    min_half_width: Vec<i64>,
    max_half_width: Vec<i64>,
    n_chunks: usize,
    chunk_masks: Vec<u128>,
    chunk_min_w: Vec<Vec<i64>>,
    wall_off: Vec<i64>,
    own_reach: Vec<i64>,
    end_plateau: Vec<i64>,
    contains_pi4: Vec<bool>,
    u_sqrt2_floor: i64,
}

impl VerifierGeom {
    fn build(
        spec: &AngleBinSpec,
        unit: i64,
        half_board: i64,
        own_radius: i64,
    ) -> Result<Self, String> {
        let k = spec.k;
        let q = spec.q;
        if k < 4 || k > 128 || spec.grid.len() != k + 1 || q <= 0 {
            return Err("invalid angle_bins specification".to_string());
        }
        if spec.grid[0] != 0 || spec.grid[k] != q {
            return Err("angle_bins grid endpoints must be 0 and Q".to_string());
        }
        for i in 0..k {
            if spec.grid[i] >= spec.grid[i + 1] {
                return Err(format!("angle_bins not strictly increasing at {i}"));
            }
        }

        let mut end_c = Vec::with_capacity(k + 1);
        let mut end_s = Vec::with_capacity(k + 1);
        let mut end_l = Vec::with_capacity(k + 1);
        for &g in &spec.grid {
            let cr = q * q - g * g;
            let sr = 2 * q * g;
            let lr = q * q + g * g;
            let d = gcd_i64(cr, gcd_i64(sr, lr));
            let c = cr / d;
            let s = sr / d;
            let l = lr / d;
            if (c as i128).pow(2) + (s as i128).pow(2) != (l as i128).pow(2) {
                return Err("Pythagorean identity failed".to_string());
            }
            end_c.push(c);
            end_s.push(s);
            end_l.push(l);
        }

        let n_rays = 4 * k;
        let mut ray_x = vec![0i64; n_rays];
        let mut ray_y = vec![0i64; n_rays];
        let mut ray_l = vec![0i64; n_rays];
        for i in 0..k {
            ray_x[i] = end_c[i];
            ray_y[i] = end_s[i];
            ray_l[i] = end_l[i];

            ray_x[i + k] = -end_s[i];
            ray_y[i + k] = end_c[i];
            ray_l[i + k] = end_l[i];

            ray_x[i + 2 * k] = -end_c[i];
            ray_y[i + 2 * k] = -end_s[i];
            ray_l[i + 2 * k] = end_l[i];

            ray_x[i + 3 * k] = end_s[i];
            ray_y[i + 3 * k] = -end_c[i];
            ray_l[i + 3 * k] = end_l[i];
        }

        let big_u = BigInt::from(unit);
        let big_q = BigInt::from(q);
        let mut half_width = vec![vec![0i64; n_rays]; k];
        for b in 0..k {
            let g0 = BigInt::from(spec.grid[b]);
            let g1 = BigInt::from(spec.grid[b + 1]);
            let a_b = &big_q * (&g1 - &g0);
            let d_b = &big_q * &big_q + &g0 * &g1;
            let denom = BigInt::from(4) * (&a_b * &a_b + &d_b * &d_b);
            let b_next = (b + 1) % k;
            for j in 0..n_rays {
                let jm = j % k;
                if jm == b || jm == b_next {
                    let base = &big_u * BigInt::from(ray_l[j]) * &d_b;
                    let rad = (&base * &base) / &denom;
                    half_width[b][j] = rad.sqrt().to_i64().unwrap();
                } else {
                    let rx = ray_x[j] as i128;
                    let ry = ray_y[j] as i128;
                    let mut best = i128::MAX;
                    for ep in [b, b + 1] {
                        let cx = end_c[ep] as i128;
                        let sy = end_s[ep] as i128;
                        let lp = end_l[ep] as i128;
                        let v = ((unit as i128)
                            * ((rx * cx + ry * sy).abs() + (-rx * sy + ry * cx).abs()))
                            / (2 * lp);
                        if v < best {
                            best = v;
                        }
                    }
                    half_width[b][j] = best as i64;
                }
            }
        }

        let two_q2 = 2 * (q as i128).pow(2);
        let r_sqrt2_ceil = {
            let two_r2 = BigInt::from(2) * BigInt::from(own_radius) * BigInt::from(own_radius);
            ((&two_r2 - BigInt::from(1)).sqrt() + BigInt::from(1))
                .to_i64()
                .unwrap()
        };
        let u_sqrt2_floor = {
            let two_u2 = BigInt::from(2) * BigInt::from(unit) * BigInt::from(unit);
            two_u2.sqrt().to_i64().unwrap()
        };

        let mut wall_off = vec![0i64; k];
        let mut own_reach = vec![0i64; k];
        let mut end_plateau = vec![0i64; k + 1];
        let mut contains_pi4 = vec![false; k];

        for ep in 0..=k {
            let c = end_c[ep] as i128;
            let s = end_s[ep] as i128;
            let l = end_l[ep] as i128;
            end_plateau[ep] = (((unit as i128) * l) / c.max(s)) as i64;
        }

        for b in 0..k {
            let mut w_min = i64::MAX;
            let mut r_max = 0i64;
            for ep in [b, b + 1] {
                let c = end_c[ep] as i128;
                let s = end_s[ep] as i128;
                let l = end_l[ep] as i128;
                w_min = w_min.min((((unit as i128) * (c + s)) / (2 * l)) as i64);
                r_max = r_max.max((((own_radius as i128) * (c + s) + l - 1) / l) as i64);
            }
            wall_off[b] = w_min;

            let lhs = ((spec.grid[b] + q) as i128).pow(2);
            let rhs = ((spec.grid[b + 1] + q) as i128).pow(2);
            if lhs <= two_q2 && two_q2 <= rhs {
                own_reach[b] = r_sqrt2_ceil;
                contains_pi4[b] = true;
            } else {
                own_reach[b] = r_max;
            }
        }

        let mut min_half_width = vec![i64::MAX; n_rays];
        let mut max_half_width = vec![0i64; n_rays];
        for b in 0..k {
            for j in 0..n_rays {
                let w = half_width[b][j];
                if w < min_half_width[j] { min_half_width[j] = w; }
                if w > max_half_width[j] { max_half_width[j] = w; }
            }
        }
        let n_chunks = if k >= 8 && k % 8 == 0 { 8 } else if k >= 4 && k % 4 == 0 { 4 } else { 1 };
        let chunk_sz = k / n_chunks;
        let mut chunk_masks = vec![0u128; n_chunks];
        let mut chunk_min_w = vec![vec![i64::MAX; n_rays]; n_chunks];
        for c in 0..n_chunks {
            let mut cm = 0u128;
            for b in (c * chunk_sz)..((c + 1) * chunk_sz) {
                cm |= 1u128 << b;
                for j in 0..n_rays {
                    if half_width[b][j] < chunk_min_w[c][j] {
                        chunk_min_w[c][j] = half_width[b][j];
                    }
                }
            }
            chunk_masks[c] = cm;
        }

        Ok(Self {
            k,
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
            min_half_width,
            max_half_width,
            n_chunks,
            chunk_masks,
            chunk_min_w,
            wall_off,
            own_reach,
            end_plateau,
            contains_pi4,
            u_sqrt2_floor,
        })
    }

    #[inline]
    fn chord_at_ep(&self, ep: usize, delta: i64) -> i64 {
        let c = self.end_c[ep] as i128;
        let s = self.end_s[ep] as i128;
        let l = self.end_l[ep] as i128;
        if c == 0 || s == 0 {
            return if 2 * (delta as i128) < (self.unit as i128) {
                self.unit
            } else {
                0
            };
        }
        let rem = (self.unit as i128) * (c + s) - 2 * (delta as i128) * l;
        if rem <= 0 {
            return 0;
        }
        ((rem * l) / (2 * c * s)).min(self.end_plateau[ep] as i128) as i64
    }

    #[inline]
    fn chord_lb(&self, b: usize, delta: i64) -> i64 {
        let d = delta.max(0);
        let mut lb = self.chord_at_ep(b, d).min(self.chord_at_ep(b + 1, d));
        if self.contains_pi4[b] {
            lb = lb.min((self.u_sqrt2_floor - 2 * d).max(0));
        }
        lb
    }

    #[inline]
    fn forbid_at_ep(&self, ep: usize, slack: i64) -> Option<i64> {
        let c = self.end_c[ep] as i128;
        let s = self.end_s[ep] as i128;
        let l = self.end_l[ep] as i128;
        if c == 0 || s == 0 {
            return if self.unit <= slack {
                None
            } else {
                Some((self.unit - 1) / 2)
            };
        }
        if self.end_plateau[ep] <= slack {
            return None;
        }
        let num = (self.unit as i128) * (c + s) * l - 2 * ((slack + 1) as i128) * c * s;
        if num < 0 {
            return None;
        }
        Some((num / (2 * l * l)) as i64)
    }

    #[inline]
    fn forbidden_slab_radius(&self, b: usize, slack: i64) -> Option<i64> {
        if slack < 0 {
            return Some(self.wall_off[b].saturating_sub(1));
        }
        let mut d = self
            .forbid_at_ep(b, slack)?
            .min(self.forbid_at_ep(b + 1, slack)?);
        if self.contains_pi4[b] {
            if self.u_sqrt2_floor <= slack {
                return None;
            }
            d = d.min((self.u_sqrt2_floor - (slack + 1)) / 2);
        }
        if d >= 0 {
            Some(d)
        } else {
            None
        }
    }

    #[inline]
    fn incident_rays(&self, b: usize) -> [usize; 8] {
        let k = self.k;
        let nr = 4 * k;
        [
            b,
            (b + 1) % nr,
            b + k,
            (b + 1 + k) % nr,
            b + 2 * k,
            (b + 1 + 2 * k) % nr,
            b + 3 * k,
            (b + 1 + 3 * k) % nr,
        ]
    }
}

#[derive(Clone)]
struct VerifierState {
    live: Vec<u128>,
    polys: Vec<Vec<Poly>>,
}

fn init_mark_c1_c2_c4_raw(
    mi: usize,
    all_marks: &[[i64; 2]],
    g: &VerifierGeom,
) -> (u128, Vec<Poly>) {
    let k = g.k;
    let nr = 4 * k;
    let [mx, my] = all_marks[mi];
    let r = g.own_radius as i128;
    let close_dist = 2 * g.unit;

    let mut live = 0u128;
    let mut polys = vec![Poly::EMPTY; k];

    for b in 0..k {
        let lim = g.half_board - g.wall_off[b];
        let reach = g.own_reach[b];
        let x0 = (-lim - mx).max(-reach);
        let x1 = (lim - mx).min(reach);
        let y0 = (-lim - my).max(-reach);
        let y1 = (lim - my).min(reach);
        if x0 > x1 || y0 > y1 {
            continue;
        }
        let mut p = Poly::from_box(x0 as i32, x1 as i32, y0 as i32, y1 as i32);
        if p.is_empty() {
            continue;
        }

        // C2: own mark d_inf^theta <= R
        for q in 0..4 {
            let j0 = b + q * k;
            let j1 = (b + 1 + q * k) % nr;
            p = p.clip_union(&[
                (-g.ray_x[j0], -g.ray_y[j0], -r * (g.ray_l[j0] as i128)),
                (-g.ray_x[j1], -g.ray_y[j1], -r * (g.ray_l[j1] as i128)),
            ]);
            if p.is_empty() {
                break;
            }
        }
        if p.is_empty() {
            continue;
        }

        // C4: global Voronoi minimality against all other marks (within close_dist).
        for (j, &[jx, jy]) in all_marks.iter().enumerate() {
            if j == mi || (mx - jx).abs() > close_dist || (my - jy).abs() > close_dist {
                continue;
            }
            let dx = (mx - jx) as i128;
            let dy = (my - jy) as i128;
            let mut quad_polys = Vec::with_capacity(4);
            for q in 0..4 {
                let j0 = b + q * k;
                let j1 = (b + 1 + q * k) % nr;
                let d_r0 = dx * (g.ray_x[j0] as i128) + dy * (g.ray_y[j0] as i128);
                let d_r1 = dx * (g.ray_x[j1] as i128) + dy * (g.ray_y[j1] as i128);
                if d_r0 < 0 && d_r1 < 0 {
                    continue;
                }
                let j0p = (j0 + k) % nr;
                let j1p = (j1 + k) % nr;
                let mut pq = p;
                pq = pq.clip_union(&[
                    (2 * g.ray_x[j0], 2 * g.ray_y[j0], -d_r0),
                    (2 * g.ray_x[j1], 2 * g.ray_y[j1], -d_r1),
                ]);
                if pq.is_empty() {
                    continue;
                }
                pq = pq.clip_union(&[
                    (g.ray_x[j0] - g.ray_x[j0p], g.ray_y[j0] - g.ray_y[j0p], -d_r0),
                    (g.ray_x[j1] - g.ray_x[j1p], g.ray_y[j1] - g.ray_y[j1p], -d_r1),
                ]);
                if pq.is_empty() {
                    continue;
                }
                pq = pq.clip_union(&[
                    (g.ray_x[j0] + g.ray_x[j0p], g.ray_y[j0] + g.ray_y[j0p], -d_r0),
                    (g.ray_x[j1] + g.ray_x[j1p], g.ray_y[j1] + g.ray_y[j1p], -d_r1),
                ]);
                if !pq.is_empty() {
                    quad_polys.push(pq);
                }
            }
            if quad_polys.is_empty() {
                p = Poly::EMPTY;
                break;
            }
            let cand = Poly::convex_union(&quad_polys);
            if cand.is_empty() {
                p = Poly::EMPTY;
                break;
            }
            if is_strictly_tighter(&cand, &p) {
                p = cand;
            }
        }

        if !p.is_empty() {
            live |= 1u128 << b;
            polys[b] = p;
        }
    }

    (live, polys)
}

fn canonical_lines_independent(coords: &[[i64; 2]], unit: i64, half_board: i64) -> (Vec<i64>, Vec<i64>) {
    let build = |is_x: bool| {
        let mut vals: Vec<i64> = coords
            .iter()
            .map(|p| if is_x { p[0] } else { p[1] })
            .collect();
        vals.sort_unstable();
        vals.dedup();
        let mut out = vals.clone();
        for w in vals.windows(2) {
            out.push(w[0] + (w[1] - w[0]) / 2);
        }
        let step = unit / 4;
        if step > 0 {
            let mk = (half_board - 1) / step;
            for k in -mk..=mk {
                out.push(k * step);
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    };
    (build(false), build(true))
}

fn chord_sum_on_line(
    state: &VerifierState,
    coords: &[[i64; 2]],
    g: &VerifierGeom,
    is_vertical: bool,
    c: i64,
) -> (i64, Vec<i64>) {
    let nc = coords.len();
    let mut contribs = vec![0i64; nc];
    let mut total = 0i64;
    for s in 0..nc {
        let m_coord = if is_vertical { coords[s][0] } else { coords[s][1] };
        let mut m = state.live[s];
        if m == 0 {
            return (i64::MAX / 2, contribs);
        }
        let mut min_lb = i64::MAX;
        while m != 0 {
            let b = m.trailing_zeros() as usize;
            m &= m - 1;
            let (x0, x1, y0, y1) = state.polys[s][b].bbox();
            let (lo, hi) = if is_vertical {
                (m_coord + x0 as i64, m_coord + x1 as i64)
            } else {
                (m_coord + y0 as i64, m_coord + y1 as i64)
            };
            let delta = (lo - c).abs().max((hi - c).abs());
            let lb = g.chord_lb(b, delta);
            if lb < min_lb {
                min_lb = lb;
                if min_lb == 0 {
                    break;
                }
            }
        }
        contribs[s] = min_lb;
        total += min_lb;
    }
    (total, contribs)
}

/// Strict raw-ray exact propagation (ZERO shortcut envelopes, checks ALL raw antipodal rays).
fn propagate_strict_raw(
    state: &mut VerifierState,
    coords: &[[i64; 2]],
    neighbors: &[Vec<usize>],
    h_lines: &[i64],
    v_lines: &[i64],
    g: &VerifierGeom,
    dirty_sq: Option<usize>,
    min_drop: i64,
    max_rounds: usize,
) {
    let nc = coords.len();
    let k = g.k;
    let nr = 4 * k;
    let board_len = 2 * g.half_board;

    let mut dirty = match dirty_sq {
        Some(sq) => {
            let mut d = vec![false; nc];
            d[sq] = true;
            d
        }
        None => vec![true; nc],
    };
    let mut s_inc = vec![i64::MAX; nr];
    let mut s_all = vec![i64::MAX; nr];
    let mut active_raw: Vec<(usize, i64, i64, i64)> = Vec::with_capacity(nr);
    let mut chunk_bbox = [[0i32; 4]; 8];
    let mut chunk_active = [false; 8];
    let n_chunks = g.n_chunks;

    let compute_sq_bbox = |st: &VerifierState, s: usize| -> Option<(i32, i32, i32, i32)> {
        let mut m = st.live[s];
        if m == 0 {
            return None;
        }
        let b0 = m.trailing_zeros() as usize;
        m &= m - 1;
        let (mut x0, mut x1, mut y0, mut y1) = st.polys[s][b0].bbox();
        while m != 0 {
            let b = m.trailing_zeros() as usize;
            m &= m - 1;
            let (bx0, bx1, by0, by1) = st.polys[s][b].bbox();
            if bx0 < x0 { x0 = bx0; }
            if bx1 > x1 { x1 = bx1; }
            if by0 < y0 { y0 = by0; }
            if by1 > y1 { y1 = by1; }
        }
        Some((x0, x1, y0, y1))
    };

    for round in 0..max_rounds {
        let mut any_changed = false;
        let mut next_dirty = vec![false; nc];

        // 1. Strict raw-ray pairwise SAT separation (ALL 0..4K raw rays, ZERO envelope shortcuts).
        for step in 0..nc {
            let s1 = if round % 2 == 0 { step } else { nc - 1 - step };
            if !dirty[s1] || state.live[s1] == 0 {
                continue;
            }
            let l1 = state.live[s1];
            let [mx1, my1] = coords[s1];
            let Some((s1_x0, s1_x1, s1_y0, s1_y1)) = compute_sq_bbox(state, s1) else {
                continue;
            };

            for j in 0..nr {
                let b_a = j % k;
                let b_b = (b_a + k - 1) % k;
                let mut best = i64::MAX;
                if (l1 & (1u128 << b_a)) != 0 {
                    let v = state.polys[s1][b_a].min_proj_i64(g.ray_x[j], g.ray_y[j])
                        + g.half_width[b_a][j];
                    if v < best {
                        best = v;
                    }
                }
                if (l1 & (1u128 << b_b)) != 0 {
                    let v = state.polys[s1][b_b].min_proj_i64(g.ray_x[j], g.ray_y[j])
                        + g.half_width[b_b][j];
                    if v < best {
                        best = v;
                    }
                }
                s_inc[j] = best;
                s_all[j] = i64::MAX;
            }

            // Exact per-chunk bboxes for exact chunk-pruned s_all[j] (zero approximation!).
            for c in 0..n_chunks {
                let mut cm = l1 & g.chunk_masks[c];
                if cm == 0 {
                    chunk_active[c] = false;
                    continue;
                }
                chunk_active[c] = true;
                let b0 = cm.trailing_zeros() as usize;
                cm &= cm - 1;
                let (mut x0, mut x1, mut y0, mut y1) = state.polys[s1][b0].bbox();
                while cm != 0 {
                    let b = cm.trailing_zeros() as usize;
                    cm &= cm - 1;
                    let (bx0, bx1, by0, by1) = state.polys[s1][b].bbox();
                    if bx0 < x0 { x0 = bx0; }
                    if bx1 > x1 { x1 = bx1; }
                    if by0 < y0 { y0 = by0; }
                    if by1 > y1 { y1 = by1; }
                }
                chunk_bbox[c] = [x0, x1, y0, y1];
            }

            for &s2 in &neighbors[s1] {
                let l2 = state.live[s2];
                if l2 == 0 {
                    continue;
                }
                let [mx2, my2] = coords[s2];
                let dmx = mx2 - mx1;
                let dmy = my2 - my1;
                let Some((s2_x0, s2_x1, s2_y0, s2_y1)) = compute_sq_bbox(state, s2) else {
                    continue;
                };

                // Exact raw-ray pre-filter over ALL 0..4K raw rays (zero shortcuts: only skips a ray
                // when proven mathematically unable to cover any point of s2's bbox, or skips the pair
                // when a single raw ray covers all of s2's bbox!).
                active_raw.clear();
                let mut pair_sep = false;
                for j in 0..nr {
                    let si = s_inc[j];
                    if si == i64::MAX {
                        continue;
                    }
                    let rx = g.ray_x[j];
                    let ry = g.ray_y[j];
                    let base = si - (dmx * rx + dmy * ry);
                    let min_p2 = (if rx >= 0 { s2_x0 } else { s2_x1 } as i64) * rx
                        + (if ry >= 0 { s2_y0 } else { s2_y1 } as i64) * ry;
                    if min_p2 >= g.max_half_width[j] + base {
                        pair_sep = true;
                        break;
                    }
                    let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
                        + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                    if max_p2 >= g.min_half_width[j] + base {
                        active_raw.push((j, rx, ry, base));
                    }
                }
                if pair_sep {
                    continue;
                }

                let mut m2 = l2;
                while m2 != 0 {
                    let b2 = m2.trailing_zeros() as usize;
                    m2 &= m2 - 1;
                    let poly2 = state.polys[s2][b2];
                    let nv = poly2.len as usize;
                    let all_mask: u8 = ((1u16 << nv) - 1) as u8;
                    let hw_b2 = &g.half_width[b2];

                    let mut vx = [0i64; 8];
                    let mut vy = [0i64; 8];
                    for i in 0..nv {
                        vx[i] = poly2.verts[i][0] as i64;
                        vy[i] = poly2.verts[i][1] as i64;
                    }

                    // Stage 1A: check ALL active raw rays via s_inc[j] (ZERO shortcuts!).
                    let mut ray_cov = [0u8; 512];
                    let mut cov_all = 0u8;
                    for (ri, &(j, rx, ry, base)) in active_raw.iter().enumerate() {
                        let thresh = hw_b2[j] + base;
                        let mut cm = 0u8;
                        for vi in 0..nv {
                            if vx[vi] * rx + vy[vi] * ry >= thresh {
                                cm |= 1u8 << vi;
                            }
                        }
                        ray_cov[ri] = cm;
                        cov_all |= cm;
                        if cov_all == all_mask {
                            break;
                        }
                    }
                    if cov_all == all_mask {
                        continue;
                    }
                    let mut uncovered: u8 = all_mask & !cov_all;

                    // Stage 1B: check the 8 raw rays incident to b2 via exact chunk-pruned s_all[j].
                    let inc2 = g.incident_rays(b2);
                    let mut inc2_thresh = [i64::MAX; 8];
                    for (idx, &j) in inc2.iter().enumerate() {
                        let rx = g.ray_x[j];
                        let ry = g.ray_y[j];
                        let dm_dot = dmx * rx + dmy * ry;
                        let w2 = hw_b2[j];
                        let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
                            + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                        let min_p1 = (if rx >= 0 { s1_x0 } else { s1_x1 } as i64) * rx
                            + (if ry >= 0 { s1_y0 } else { s1_y1 } as i64) * ry;
                        if dm_dot + max_p2 - min_p1 < w2 + g.min_half_width[j] {
                            continue;
                        }
                        let mut sa = s_all[j];
                        if sa == i64::MAX {
                            let mut best = s_inc[j];
                            for c in 0..n_chunks {
                                if !chunk_active[c] {
                                    continue;
                                }
                                let [cx0, cx1, cy0, cy1] = chunk_bbox[c];
                                let mp = (if rx >= 0 { cx0 } else { cx1 } as i64) * rx
                                    + (if ry >= 0 { cy0 } else { cy1 } as i64) * ry;
                                if mp + g.chunk_min_w[c][j] >= best {
                                    continue;
                                }
                                let mut cm = l1 & g.chunk_masks[c];
                                while cm != 0 {
                                    let b1 = cm.trailing_zeros() as usize;
                                    cm &= cm - 1;
                                    let v = state.polys[s1][b1].min_proj_i64(rx, ry)
                                        + g.half_width[b1][j];
                                    if v < best {
                                        best = v;
                                    }
                                }
                            }
                            sa = best;
                            s_all[j] = sa;
                        }
                        if sa >= s_inc[j] {
                            continue;
                        }
                        let thresh = w2 + sa - dm_dot;
                        inc2_thresh[idx] = thresh;
                        let mut u = uncovered;
                        while u != 0 {
                            let vi = u.trailing_zeros() as usize;
                            u &= u - 1;
                            if vx[vi] * rx + vy[vi] * ry >= thresh {
                                uncovered &= !(1u8 << vi);
                            }
                        }
                        if uncovered == 0 {
                            break;
                        }
                    }
                    if uncovered == 0 {
                        continue;
                    }

                    let covered_mask = all_mask & !uncovered;
                    if covered_mask == 0 {
                        state.live[s2] &= !(1u128 << b2);
                        state.polys[s2][b2] = Poly::EMPTY;
                        any_changed = true;
                        next_dirty[s2] = true;
                        if state.live[s2] == 0 {
                            return;
                        }
                        continue;
                    }

                    // Stage 2: exact maximum crossing fraction on transition edges over ALL raw rays.
                    let mut trans_edges = [(0usize, 0usize); 8];
                    let mut n_trans = 0usize;
                    let mut trans_in_mask = 0u8;
                    if nv >= 2 {
                        for i in 0..nv {
                            let j_v = (i + 1) % nv;
                            let ci = (covered_mask & (1u8 << i)) != 0;
                            let cj = (covered_mask & (1u8 << j_v)) != 0;
                            if ci && !cj {
                                trans_edges[n_trans] = (i, j_v);
                                trans_in_mask |= 1u8 << i;
                                n_trans += 1;
                            } else if cj && !ci {
                                trans_edges[n_trans] = (j_v, i);
                                trans_in_mask |= 1u8 << j_v;
                                n_trans += 1;
                            }
                        }
                    }
                    let mut best_num = [0i64; 8];
                    let mut best_den = [0i64; 8];
                    if n_trans > 0 {
                        for (ri, &(j, rx, ry, base)) in active_raw.iter().enumerate() {
                            let cm = ray_cov[ri];
                            if (cm & trans_in_mask) == 0 {
                                continue;
                            }
                            let thresh = hw_b2[j] + base;
                            for ti in 0..n_trans {
                                let (vi, vj) = trans_edges[ti];
                                if (cm & (1u8 << vi)) == 0 {
                                    continue;
                                }
                                let v_in = vx[vi] * rx + vy[vi] * ry - thresh;
                                if v_in > 0 {
                                    let v_out = vx[vj] * rx + vy[vj] * ry - thresh;
                                    let den = v_in - v_out;
                                    if best_den[ti] == 0
                                        || (v_in as i128) * (best_den[ti] as i128)
                                            > (best_num[ti] as i128) * (den as i128)
                                    {
                                        best_num[ti] = v_in;
                                        best_den[ti] = den;
                                    }
                                }
                            }
                        }
                        for (idx, &j) in inc2.iter().enumerate() {
                            let thresh = inc2_thresh[idx];
                            if thresh == i64::MAX {
                                continue;
                            }
                            let rx = g.ray_x[j];
                            let ry = g.ray_y[j];
                            for ti in 0..n_trans {
                                let (vi, vj) = trans_edges[ti];
                                let v_in = vx[vi] * rx + vy[vi] * ry - thresh;
                                if v_in > 0 {
                                    let v_out = vx[vj] * rx + vy[vj] * ry - thresh;
                                    let den = v_in - v_out;
                                    if best_den[ti] == 0
                                        || (v_in as i128) * (best_den[ti] as i128)
                                            > (best_num[ti] as i128) * (den as i128)
                                    {
                                        best_num[ti] = v_in;
                                        best_den[ti] = den;
                                    }
                                }
                            }
                        }
                    }

                    let next = poly2.finish_from_transitions(
                        covered_mask,
                        &trans_edges[..n_trans],
                        &best_num[..n_trans],
                        &best_den[..n_trans],
                    );
                    if next.is_empty() {
                        state.live[s2] &= !(1u128 << b2);
                        state.polys[s2][b2] = Poly::EMPTY;
                        any_changed = true;
                        next_dirty[s2] = true;
                        if state.live[s2] == 0 {
                            return;
                        }
                    } else if next != poly2 {
                        let old_p = poly2.bbox_perim();
                        let new_p = next.bbox_perim();
                        state.polys[s2][b2] = next;
                        if old_p - new_p >= min_drop {
                            any_changed = true;
                            next_dirty[s2] = true;
                        }
                    }
                }
            }
        }

        // 2. Canonical H & V forbidden-slab clipping.
        for &(is_vertical, lines) in &[(false, h_lines), (true, v_lines)] {
            for &c in lines {
                let (total, contribs) = chord_sum_on_line(state, coords, g, is_vertical, c);
                if total > board_len {
                    return;
                }
                if total + 2 * g.unit > board_len {
                    for s in 0..nc {
                        let m_coord = if is_vertical { coords[s][0] } else { coords[s][1] };
                        let slack = board_len - (total - contribs[s]);
                        let mut m = state.live[s];
                        while m != 0 {
                            let b = m.trailing_zeros() as usize;
                            m &= m - 1;
                            let Some(df) = g.forbidden_slab_radius(b, slack) else {
                                continue;
                            };
                            let poly = state.polys[s][b];
                            let (x0, x1, y0, y1) = poly.bbox();
                            let (lo, hi) = if is_vertical {
                                (m_coord + x0 as i64, m_coord + x1 as i64)
                            } else {
                                (m_coord + y0 as i64, m_coord + y1 as i64)
                            };
                            let left_dead = lo >= c - df;
                            let right_dead = hi <= c + df;
                            if left_dead && right_dead {
                                state.live[s] &= !(1u128 << b);
                                state.polys[s][b] = Poly::EMPTY;
                                any_changed = true;
                                next_dirty[s] = true;
                                if state.live[s] == 0 {
                                    return;
                                }
                            } else if left_dead {
                                let thr = (c + df - m_coord) as i128;
                                let next = if is_vertical {
                                    poly.clip_halfplane(1, 0, thr, false)
                                } else {
                                    poly.clip_halfplane(0, 1, thr, false)
                                };
                                if next != poly {
                                    if next.is_empty() {
                                        state.live[s] &= !(1u128 << b);
                                        state.polys[s][b] = Poly::EMPTY;
                                        if state.live[s] == 0 {
                                            return;
                                        }
                                    } else {
                                        state.polys[s][b] = next;
                                    }
                                    any_changed = true;
                                    next_dirty[s] = true;
                                }
                            } else if right_dead {
                                let thr = -((c - df - m_coord) as i128);
                                let next = if is_vertical {
                                    poly.clip_halfplane(-1, 0, thr, false)
                                } else {
                                    poly.clip_halfplane(0, -1, thr, false)
                                };
                                if next != poly {
                                    if next.is_empty() {
                                        state.live[s] &= !(1u128 << b);
                                        state.polys[s][b] = Poly::EMPTY;
                                        if state.live[s] == 0 {
                                            return;
                                        }
                                    } else {
                                        state.polys[s][b] = next;
                                    }
                                    any_changed = true;
                                    next_dirty[s] = true;
                                }
                            }
                        }
                    }
                }
            }
        }

        if !any_changed {
            break;
        }
        dirty = next_dirty;
    }
}

fn apply_branch_independent(
    state: &mut VerifierState,
    sq: usize,
    kind: u8,
    thresh: i64,
    is_left: bool,
) -> Result<(), String> {
    if sq >= state.live.len() {
        return Err(format!("branch sq={sq} out of range"));
    }
    if kind == 0 {
        let t = thresh.clamp(0, 128) as u32;
        let mask = if t == 0 {
            0u128
        } else if t >= 128 {
            u128::MAX
        } else {
            (1u128 << t) - 1
        };
        let keep = if is_left { mask } else { !mask };
        let dead = state.live[sq] & !keep;
        state.live[sq] &= keep;
        let mut dm = dead;
        while dm != 0 {
            let b = dm.trailing_zeros() as usize;
            dm &= dm - 1;
            state.polys[sq][b] = Poly::EMPTY;
        }
        return Ok(());
    }
    let (a, b_coef) = match kind {
        1 => (1i64, 0i64),
        2 => (0i64, 1i64),
        3 => (1i64, 1i64),
        4 => (1i64, -1i64),
        _ => return Err(format!("invalid branch kind {kind}")),
    };
    let (ha, hb, hc) = if is_left {
        (-a, -b_coef, -(thresh as i128))
    } else {
        (a, b_coef, thresh as i128)
    };
    let mut m = state.live[sq];
    while m != 0 {
        let b = m.trailing_zeros() as usize;
        m &= m - 1;
        let next = state.polys[sq][b].clip_halfplane(ha, hb, hc, true);
        if next.is_empty() {
            state.live[sq] &= !(1u128 << b);
            state.polys[sq][b] = Poly::EMPTY;
        } else {
            state.polys[sq][b] = next;
        }
    }
    Ok(())
}

fn verify_core_independent(
    core: &CoreCert,
    all_marks: &[[i64; 2]],
    base_domains: &[(u128, Vec<Poly>)],
    g: &VerifierGeom,
) -> Result<(usize, usize), String> {
    let m = all_marks.len();
    let nc = core.marks.len();
    if nc == 0 {
        return Err(format!("core {} has empty mark list", core.id));
    }
    let mut seen = HashSet::new();
    for &mi in &core.marks {
        if mi >= m || !seen.insert(mi) {
            return Err(format!("core {} has invalid/duplicate mark {mi}", core.id));
        }
    }

    let coords: Vec<[i64; 2]> = core.marks.iter().map(|&mi| all_marks[mi]).collect();
    let pair_dist = 3 * g.unit;
    let c3_dist = 2 * g.unit;
    let mut neighbors = vec![Vec::new(); nc];
    for i in 0..nc {
        for j in 0..nc {
            if i != j
                && (coords[j][0] - coords[i][0]).abs() <= pair_dist
                && (coords[j][1] - coords[i][1]).abs() <= pair_dist
            {
                neighbors[i].push(j);
            }
        }
    }
    let (h_lines, v_lines) = canonical_lines_independent(&coords, g.unit, g.half_board);

    let mut state = VerifierState {
        live: core.marks.iter().map(|&mi| base_domains[mi].0).collect(),
        polys: core
            .marks
            .iter()
            .map(|&mi| base_domains[mi].1.clone())
            .collect(),
    };

    // Apply C3 (occupied mark exclusion for all other marks in this core).
    for s in 0..nc {
        let [mx, my] = coords[s];
        let mut live = state.live[s];
        while live != 0 {
            let b = live.trailing_zeros() as usize;
            live &= live - 1;
            let rays = g.incident_rays(b);
            let mut p = state.polys[s][b];
            for &t in &neighbors[s] {
                let dx = mx - coords[t][0];
                let dy = my - coords[t][1];
                if dx.abs() > c3_dist || dy.abs() > c3_dist {
                    continue;
                }
                let mut hps = [(0i64, 0i64, 0i128); 8];
                for (idx, &j) in rays.iter().enumerate() {
                    let d_dot =
                        (dx as i128) * (g.ray_x[j] as i128) + (dy as i128) * (g.ray_y[j] as i128);
                    hps[idx] = (
                        g.ray_x[j],
                        g.ray_y[j],
                        (g.half_width[b][j] as i128) - d_dot,
                    );
                }
                p = p.clip_union(&hps);
                if p.is_empty() {
                    break;
                }
            }
            if p.is_empty() {
                state.live[s] &= !(1u128 << b);
                state.polys[s][b] = Poly::EMPTY;
            } else {
                state.polys[s][b] = p;
            }
        }
    }

    fn replay(
        node: &ProofNode,
        state: &mut VerifierState,
        coords: &[[i64; 2]],
        neighbors: &[Vec<usize>],
        h_lines: &[i64],
        v_lines: &[i64],
        g: &VerifierGeom,
        core_id: usize,
        depth: usize,
        dirty_sq: Option<usize>,
    ) -> Result<(usize, usize), String> {
        propagate_strict_raw(state, coords, neighbors, h_lines, v_lines, g, dirty_sq, 1000, 48);
        match node {
            ProofNode::Leaf { reason } => match *reason {
                LeafReason::EmptyDomain { sq } => {
                    if sq >= state.live.len() {
                        return Err(format!("core {core_id}: EmptyDomain sq={sq} out of range"));
                    }
                    // If the fast 48-round / 1000-tick pass stopped just short of fixpoint, run
                    // full 1-tick raw-ray fixpoint polish (still 100% raw 512-ray exact!) before failing.
                    if state.live[sq] != 0 && !state.live.iter().any(|&m| m == 0) {
                        propagate_strict_raw(state, coords, neighbors, h_lines, v_lines, g, None, 1, 128);
                    }
                    // Note: propagate_strict_raw halts early as soon as ANY square becomes empty.
                    // Accept if either the hinted `sq` or any other square in the core has 0 live bins.
                    if state.live[sq] != 0 && !state.live.iter().any(|&m| m == 0) {
                        return Err(format!(
                            "core {core_id} depth {depth}: EmptyDomain({sq}) FAILED ({} live bins remain!)",
                            state.live[sq].count_ones()
                        ));
                    }
                    Ok((1, depth))
                }
                LeafReason::LineCutH { c } => {
                    let (mut total, _) = chord_sum_on_line(state, coords, g, false, c);
                    if total <= 2 * g.half_board {
                        propagate_strict_raw(state, coords, neighbors, h_lines, v_lines, g, None, 1, 128);
                        total = chord_sum_on_line(state, coords, g, false, c).0;
                    }
                    if total <= 2 * g.half_board {
                        return Err(format!(
                            "core {core_id} depth {depth}: LineCutH({c}) FAILED (chord sum {total} <= {})",
                            2 * g.half_board
                        ));
                    }
                    Ok((1, depth))
                }
                LeafReason::LineCutV { c } => {
                    let (mut total, _) = chord_sum_on_line(state, coords, g, true, c);
                    if total <= 2 * g.half_board {
                        propagate_strict_raw(state, coords, neighbors, h_lines, v_lines, g, None, 1, 128);
                        total = chord_sum_on_line(state, coords, g, true, c).0;
                    }
                    if total <= 2 * g.half_board {
                        return Err(format!(
                            "core {core_id} depth {depth}: LineCutV({c}) FAILED (chord sum {total} <= {})",
                            2 * g.half_board
                        ));
                    }
                    Ok((1, depth))
                }
            },
            ProofNode::Branch {
                sq,
                kind,
                thresh,
                left,
                right,
            } => {
                let mut left_st = state.clone();
                apply_branch_independent(&mut left_st, *sq, *kind, *thresh, true)?;
                let (l_leaves, l_depth) = replay(
                    left,
                    &mut left_st,
                    coords,
                    neighbors,
                    h_lines,
                    v_lines,
                    g,
                    core_id,
                    depth + 1,
                    Some(*sq),
                )?;

                let mut right_st = state.clone();
                apply_branch_independent(&mut right_st, *sq, *kind, *thresh, false)?;
                let (r_leaves, r_depth) = replay(
                    right,
                    &mut right_st,
                    coords,
                    neighbors,
                    h_lines,
                    v_lines,
                    g,
                    core_id,
                    depth + 1,
                    Some(*sq),
                )?;

                Ok((l_leaves + r_leaves, l_depth.max(r_depth)))
            }
        }
    }

    replay(
        &core.tree,
        &mut state,
        &coords,
        &neighbors,
        &h_lines,
        &v_lines,
        g,
        core.id,
        0,
        None,
    )
}

/// Independently verify a single Part 3 core proof tree against the full mark set.
pub fn verify_single_core(
    core: &CoreCert,
    all_marks: &[[i64; 2]],
    angle_bins: &AngleBinSpec,
    unit: i64,
    half_board: i64,
    own_radius: i64,
) -> Result<(usize, usize), String> {
    let vgeom = VerifierGeom::build(angle_bins, unit, half_board, own_radius)?;
    let base_domains: Vec<(u128, Vec<Poly>)> = (0..all_marks.len())
        .into_par_iter()
        .map(|mi| init_mark_c1_c2_c4_raw(mi, all_marks, &vgeom))
        .collect();
    verify_core_independent(core, all_marks, &base_domains, &vgeom)
}

/// Run complete independent exact verification of Parts 1, 2, and 3.
pub fn verify_certificate(cert: &Certificate) -> Result<VerifyReport, String> {
    let t_all = Instant::now();

    // Part 1
    let t1 = Instant::now();
    let (part1_intervals, part1_slices) = verify_part1_independent(cert)?;
    let part1_secs = t1.elapsed().as_secs_f64();

    // Part 2
    let t2 = Instant::now();
    let (part2_subsets, part2_orbits) = verify_part2_independent(cert)?;
    let part2_secs = t2.elapsed().as_secs_f64();

    // Part 3
    let t3 = Instant::now();
    let vgeom = VerifierGeom::build(
        &cert.angle_bins,
        cert.unit,
        cert.half_board,
        cert.own_radius,
    )?;
    let base_domains: Vec<(u128, Vec<Poly>)> = (0..cert.marks.len())
        .into_par_iter()
        .map(|mi| init_mark_c1_c2_c4_raw(mi, &cert.marks, &vgeom))
        .collect();

    let core_results: Vec<Result<(usize, usize), String>> = cert
        .part3
        .cores
        .par_iter()
        .map(|core| verify_core_independent(core, &cert.marks, &base_domains, &vgeom))
        .collect();

    let mut part3_leaves = 0usize;
    let mut part3_max_depth = 0usize;
    for res in core_results {
        let (leaves, depth) = res?;
        part3_leaves += leaves;
        part3_max_depth = part3_max_depth.max(depth);
    }
    let part3_secs = t3.elapsed().as_secs_f64();

    Ok(VerifyReport {
        part1_intervals,
        part1_slices,
        part1_secs,
        part2_subsets,
        part2_orbits,
        part2_secs,
        part3_cores: cert.part3.cores.len(),
        part3_leaves,
        part3_max_depth,
        part3_secs,
        total_secs: t_all.elapsed().as_secs_f64(),
    })
}
