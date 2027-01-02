//! Completely independent exact-arithmetic verifier for mark-cover certificates.
//!
//! Uses ZERO floating-point decisions and ZERO shortcut envelopes:
//! - Part 1: exact BigRational strip-sweep verification over [0, 1]
//! - Part 2: exhaustive verification over ALL C(M, M-n) subsets and D4 bijections
//! - Part 3: independent exact-integer replay of every core's proof tree using raw antipodal rays
//!
//! Supports arbitrary `4 <= K <= 256` (both `K = 128` / 512 rays and `K = 256` / 1024 rays)
//! in a single binary with zero-allocation per-core scratch buffers and LPT parallel scheduling.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive};
use rayon::prelude::*;
use std::collections::HashSet;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

fn prof_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("MARK_COVER_PROFILE").is_ok())
}

static VP_CALLS: AtomicU64 = AtomicU64::new(0);
static VP_POLISH: AtomicU64 = AtomicU64::new(0);
static VP_ROUNDS: AtomicU64 = AtomicU64::new(0);
static VP_SINC_NS: AtomicU64 = AtomicU64::new(0);
static VP_FILTER_NS: AtomicU64 = AtomicU64::new(0);
static VP_1A_NS: AtomicU64 = AtomicU64::new(0);
static VP_1B_NS: AtomicU64 = AtomicU64::new(0);
static VP_2_NS: AtomicU64 = AtomicU64::new(0);
static VP_LINES_NS: AtomicU64 = AtomicU64::new(0);
static VP_BINS: AtomicU64 = AtomicU64::new(0);
static VP_1A_OK: AtomicU64 = AtomicU64::new(0);
static VP_1B_OK: AtomicU64 = AtomicU64::new(0);
static VP_STAGE2: AtomicU64 = AtomicU64::new(0);
static VP_S2_REEMIT: AtomicU64 = AtomicU64::new(0);
static VP_S2_SAME: AtomicU64 = AtomicU64::new(0);
static VP_S2_CHANGED: AtomicU64 = AtomicU64::new(0);
static VP_S2_DEAD: AtomicU64 = AtomicU64::new(0);
static VP_1A_RAYS: AtomicU64 = AtomicU64::new(0);
static VP_ACT_RAW_SUM: AtomicU64 = AtomicU64::new(0);
static VP_PAIRS: AtomicU64 = AtomicU64::new(0);
static VP_PAIRS_SEP: AtomicU64 = AtomicU64::new(0);

fn dump_verify_prof(tag: &str) {
    if !prof_enabled() {
        return;
    }
    let ms = |a: &AtomicU64| a.load(Ordering::Relaxed) as f64 / 1e6;
    let calls = VP_CALLS.load(Ordering::Relaxed);
    let polish = VP_POLISH.load(Ordering::Relaxed);
    let rounds = VP_ROUNDS.load(Ordering::Relaxed);
    let bins = VP_BINS.load(Ordering::Relaxed).max(1);
    let pairs = VP_PAIRS.load(Ordering::Relaxed).max(1);
    let non_sep = pairs.saturating_sub(VP_PAIRS_SEP.load(Ordering::Relaxed)).max(1);
    eprintln!(
        "[vprof {tag}] calls={calls} (polish={polish}) rounds={rounds} | sinc={:.1}ms filt={:.1}ms 1a={:.1}ms 1b={:.1}ms s2={:.1}ms lines={:.1}ms",
        ms(&VP_SINC_NS),
        ms(&VP_FILTER_NS),
        ms(&VP_1A_NS),
        ms(&VP_1B_NS),
        ms(&VP_2_NS),
        ms(&VP_LINES_NS),
    );
    eprintln!(
        "[vprof {tag}] pairs={pairs} (sep={} {:.1}%) avg_act_raw={:.1} | bins={bins} (1a_ok={:.1}% 1b_ok={:.1}% s2={:.1}%) avg_1a_rays={:.1} | s2: reemit={} same={} chg={} dead={}",
        VP_PAIRS_SEP.load(Ordering::Relaxed),
        100.0 * VP_PAIRS_SEP.load(Ordering::Relaxed) as f64 / pairs as f64,
        VP_ACT_RAW_SUM.load(Ordering::Relaxed) as f64 / non_sep as f64,
        100.0 * VP_1A_OK.load(Ordering::Relaxed) as f64 / bins as f64,
        100.0 * VP_1B_OK.load(Ordering::Relaxed) as f64 / bins as f64,
        100.0 * VP_STAGE2.load(Ordering::Relaxed) as f64 / bins as f64,
        VP_1A_RAYS.load(Ordering::Relaxed) as f64 / bins as f64,
        VP_S2_REEMIT.load(Ordering::Relaxed),
        VP_S2_SAME.load(Ordering::Relaxed),
        VP_S2_CHANGED.load(Ordering::Relaxed),
        VP_S2_DEAD.load(Ordering::Relaxed),
    );
}

use crate::cert::{AngleBinSpec, Certificate, CoreCert, LeafReason, ProofNode};
use crate::geom::{AngleMask, MAX_CHUNKS, MAX_K, MAX_RAYS};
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

    // Sequential contiguity check on t-endpoints first.
    let mut cur_t = 0i64;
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
    }
    if cur_t != p1.qt {
        return Err(format!(
            "Part 1 intervals end at {cur_t}, expected {}",
            p1.qt
        ));
    }

    // Parallel exact BigRational strip-sweep verification across all intervals.
    let slice_counts: Result<Vec<usize>, String> = p1
        .intervals
        .par_iter()
        .enumerate()
        .map(|(iv_i, iv)| {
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
            }

            if rat_i(prev_u) < u_max {
                return Err(format!(
                    "Part 1 interval {iv_i} right slice {prev_u} < +u_max"
                ));
            }
            Ok(iv.slices.len())
        })
        .collect();

    let total_slices: usize = slice_counts?.into_iter().sum();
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

    // Fast O(1) lookup set for exact-size cores (complement = u_mask) + fallback list for smaller cores.
    let full_mask: u64 = if m == 64 { u64::MAX } else { (1u64 << m) - 1 };
    let mut exact_hole_set: HashSet<u64> = HashSet::with_capacity(core_images.len());
    let mut small_core_images: Vec<u64> = Vec::new();
    for &cm in &core_images {
        let comp = full_mask & !cm;
        if comp.count_ones() as usize == k_holes {
            exact_hole_set.insert(comp);
        } else if (comp.count_ones() as usize) > k_holes {
            small_core_images.push(cm);
        }
    }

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
        exact_hole_set: &HashSet<u64>,
        small_core_images: &[u64],
        total_subsets: &mut usize,
        canon_orbits: &mut HashSet<u64>,
    ) -> Result<(), String> {
        if rem == 0 {
            let mut u_mask = 0u64;
            for &i in cur.iter() {
                u_mask |= 1u64 << i;
            }
            *total_subsets += 1;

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

            let refuted = exact_hole_set.contains(&u_mask)
                || small_core_images.iter().any(|&cm| (cm & u_mask) == 0);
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
                exact_hole_set,
                small_core_images,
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
        &exact_hole_set,
        &small_core_images,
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
    n_words: usize,
    unit: i64,
    half_board: i64,
    own_radius: i64,
    end_c: Vec<i64>,
    end_s: Vec<i64>,
    end_l: Vec<i64>,
    ray_x: Vec<i64>,
    ray_y: Vec<i64>,
    ray_l: Vec<i64>,
    /// 90-degree periodic flat table: hw_quad_flat[b * k + (j % k)].
    hw_quad_flat: Vec<i64>,
    min_hw_quad: Vec<i64>,
    max_hw_quad: Vec<i64>,
    n_chunks: usize,
    chunk_masks: Vec<AngleMask>,
    chunk_min_w_quad: Vec<Vec<i64>>,
    wall_off: Vec<i64>,
    own_reach: Vec<i64>,
    end_plateau: Vec<i64>,
    contains_pi4: Vec<bool>,
    u_sqrt2_floor: i64,
    max_xout: i64,
    max_reach_plus_u: i64,
    /// Complete permutation of `0..4K` in dyadic angular order around offset 0 (zero shortcuts!).
    dyadic_offsets: Vec<usize>,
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
        if k < 4 || k > MAX_K || spec.grid.len() != k + 1 || q <= 0 || q > 10_000 {
            return Err(format!("invalid angle_bins specification (k={k}, q={q})"));
        }
        if unit <= 0 || unit > 100_000_000 {
            return Err(format!("unit ({unit}) out of safe range (1..=100_000_000)"));
        }
        if half_board <= 0 || half_board > 1_000_000_000 {
            return Err(format!(
                "half_board ({half_board}) out of safe range (1..=1_000_000_000)"
            ));
        }
        if own_radius <= 0 || own_radius > unit {
            return Err(format!(
                "own_radius ({own_radius}) out of safe range (1..={unit})"
            ));
        }
        let n_words = (k + 63) >> 6;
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
            if l <= 0 || l > 100_000_000 {
                return Err(format!("ray length ({l}) out of safe range (1..=100_000_000)"));
            }
            if (c as i128).pow(2) + (s as i128).pow(2) != (l as i128).pow(2) {
                return Err("Pythagorean identity failed".to_string());
            }
            end_c.push(c);
            end_s.push(s);
            end_l.push(l);
        }

        let max_ray_l = end_l.iter().copied().max().unwrap_or(0);
        if (unit as i128) * (max_ray_l as i128) > 1_000_000_000_000_000_000i128 {
            return Err(format!(
                "unit * max_ray_l ({} * {}) exceeds safe i64/i128 product cap 1e18",
                unit, max_ray_l
            ));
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

        // Exact half-width table W[b][j % k] (exact 90-degree symmetry of unit square).
        let big_u = BigInt::from(unit);
        let big_q = BigInt::from(q);
        let mut hw_quad_flat = vec![0i64; k * k];
        for b in 0..k {
            let g0 = BigInt::from(spec.grid[b]);
            let g1 = BigInt::from(spec.grid[b + 1]);
            let a_b = &big_q * (&g1 - &g0);
            let d_b = &big_q * &big_q + &g0 * &g1;
            let denom = BigInt::from(4) * (&a_b * &a_b + &d_b * &d_b);
            let b_next = (b + 1) % k;
            let row_off = b * k;
            for j in 0..k {
                if j == b || j == b_next {
                    let base = &big_u * BigInt::from(ray_l[j]) * &d_b;
                    let rad = (&base * &base) / &denom;
                    hw_quad_flat[row_off + j] = rad
                        .sqrt()
                        .to_i64()
                        .ok_or_else(|| format!("incident hw_quad overflow at b={b}, j={j}"))?;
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
                    hw_quad_flat[row_off + j] = i64::try_from(best)
                        .map_err(|_| format!("non-incident hw_quad overflow at b={b}, j={j}"))?;
                }
            }
        }

        let two_q2 = 2 * (q as i128).pow(2);
        let r_sqrt2_ceil = {
            let two_r2 = BigInt::from(2) * BigInt::from(own_radius) * BigInt::from(own_radius);
            ((&two_r2 - BigInt::from(1)).sqrt() + BigInt::from(1))
                .to_i64()
                .ok_or_else(|| "r_sqrt2_ceil overflows i64".to_string())?
        };
        let u_sqrt2_floor = {
            let two_u2 = BigInt::from(2) * BigInt::from(unit) * BigInt::from(unit);
            two_u2
                .sqrt()
                .to_i64()
                .ok_or_else(|| "u_sqrt2_floor overflows i64".to_string())?
        };
        // Exact ceil(U * sqrt(2) / 2) = isqrt(ceil(U^2 / 2) - 1) + 1: strict upper bound on half-extent.
        let max_xout = {
            let u2 = BigInt::from(unit) * BigInt::from(unit);
            let ceil_half_u2 = (&u2 + BigInt::from(1)) / BigInt::from(2);
            ((&ceil_half_u2 - BigInt::from(1)).sqrt() + BigInt::from(1))
                .to_i64()
                .ok_or_else(|| "max_xout overflows i64".to_string())?
        };

        let mut wall_off = vec![0i64; k];
        let mut own_reach = vec![0i64; k];
        let mut end_plateau = vec![0i64; k + 1];
        let mut contains_pi4 = vec![false; k];

        for ep in 0..=k {
            let c = end_c[ep] as i128;
            let s = end_s[ep] as i128;
            let l = end_l[ep] as i128;
            end_plateau[ep] = i64::try_from(((unit as i128) * l) / c.max(s))
                .map_err(|_| format!("end_plateau overflow at ep={ep}"))?;
        }

        for b in 0..k {
            let mut w_min = i64::MAX;
            let mut r_max = 0i64;
            for ep in [b, b + 1] {
                let c = end_c[ep] as i128;
                let s = end_s[ep] as i128;
                let l = end_l[ep] as i128;
                let w_ep = i64::try_from(((unit as i128) * (c + s)) / (2 * l))
                    .map_err(|_| format!("wall_off overflow at b={b}, ep={ep}"))?;
                let r_ep = i64::try_from(((own_radius as i128) * (c + s) + l - 1) / l)
                    .map_err(|_| format!("own_reach overflow at b={b}, ep={ep}"))?;
                w_min = w_min.min(w_ep);
                r_max = r_max.max(r_ep);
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
            if own_reach[b] > 100_000_000 {
                return Err(format!(
                    "own_reach[{b}] ({}) exceeds safe cap 100_000_000",
                    own_reach[b]
                ));
            }
        }
        let max_reach_plus_u = unit + own_reach.iter().copied().max().unwrap_or(unit);

        let mut min_hw_quad = vec![i64::MAX; k];
        let mut max_hw_quad = vec![0i64; k];
        for b in 0..k {
            let row = &hw_quad_flat[b * k..(b + 1) * k];
            for j in 0..k {
                let w = row[j];
                if w < min_hw_quad[j] {
                    min_hw_quad[j] = w;
                }
                if w > max_hw_quad[j] {
                    max_hw_quad[j] = w;
                }
            }
        }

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
                let row = &hw_quad_flat[b * k..(b + 1) * k];
                for j in 0..k {
                    if row[j] < chunk_min_w_quad[c][j] {
                        chunk_min_w_quad[c][j] = row[j];
                    }
                }
            }
            chunk_masks[c] = cm;
        }

        // Build complete dyadic permutation of `0..4K` starting at offset 0 (every raw ray included once).
        let mut dyadic_offsets = Vec::with_capacity(n_rays);
        let mut seen_off = vec![false; n_rays];
        dyadic_offsets.push(0);
        seen_off[0] = true;
        let half_semi = k; // 90 deg = K rays
        let mut step = (half_semi / 2).max(1);
        while step >= 1 {
            let mut off = step;
            while off <= half_semi {
                for cand in [off, n_rays - off] {
                    if !seen_off[cand] {
                        seen_off[cand] = true;
                        dyadic_offsets.push(cand);
                    }
                }
                off += step;
            }
            if step == 1 {
                break;
            }
            step /= 2;
        }
        for off in (half_semi + 1)..=(n_rays / 2) {
            for cand in [off, n_rays - off] {
                if !seen_off[cand] {
                    seen_off[cand] = true;
                    dyadic_offsets.push(cand);
                }
            }
        }
        debug_assert_eq!(dyadic_offsets.len(), n_rays);

        Ok(Self {
            k,
            n_words,
            unit,
            half_board,
            own_radius,
            end_c,
            end_s,
            end_l,
            ray_x,
            ray_y,
            ray_l,
            hw_quad_flat,
            min_hw_quad,
            max_hw_quad,
            n_chunks,
            chunk_masks,
            chunk_min_w_quad,
            wall_off,
            own_reach,
            end_plateau,
            contains_pi4,
            u_sqrt2_floor,
            max_xout,
            max_reach_plus_u,
            dyadic_offsets,
        })
    }

    #[inline(always)]
    fn hw(&self, b: usize, j_mod: usize) -> i64 {
        self.hw_quad_flat[b * self.k + j_mod]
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
        i64::try_from(((rem * l) / (2 * c * s)).min(self.end_plateau[ep] as i128))
            .expect("chord_at_ep i64 overflow")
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
        Some(i64::try_from(num / (2 * l * l)).expect("forbid_at_ep i64 overflow"))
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

/// Precomputed raw-ray C1+C2+C4 domains and full-set C3 domains per mark for fast core init.
struct BaseMarkDomains {
    live: Vec<AngleMask>,
    polys: Vec<Vec<Poly>>,
    c3_nbr_mask: Vec<u64>,
    c3_all_live: Vec<AngleMask>,
    c3_all_polys: Vec<Vec<Poly>>,
}

impl BaseMarkDomains {
    fn build(all_marks: &[[i64; 2]], g: &VerifierGeom) -> Result<Self, String> {
        let m = all_marks.len();
        let c3_dist = 2 * g.unit;
        let mut c3_nbr_mask = vec![0u64; m];
        for i in 0..m {
            for j in 0..m {
                if i != j
                    && (all_marks[i][0] - all_marks[j][0]).abs() <= c3_dist
                    && (all_marks[i][1] - all_marks[j][1]).abs() <= c3_dist
                {
                    c3_nbr_mask[i] |= 1u64 << j;
                }
            }
        }
        let rows: Result<Vec<(AngleMask, Vec<Poly>, AngleMask, Vec<Poly>)>, String> = (0..m)
            .into_par_iter()
            .map(|mi| {
                let (l, p) = init_mark_c1_c2_c4_raw(mi, all_marks, g)?;
                let mut lc = l;
                let mut pc = p.clone();
                apply_c3_raw(mi, all_marks, c3_nbr_mask[mi], g, &mut lc, &mut pc);
                Ok((l, p, lc, pc))
            })
            .collect();
        let rows = rows?;
        let mut live = Vec::with_capacity(m);
        let mut polys = Vec::with_capacity(m);
        let mut c3_all_live = Vec::with_capacity(m);
        let mut c3_all_polys = Vec::with_capacity(m);
        for (l, p, lc, pc) in rows {
            live.push(l);
            polys.push(p);
            c3_all_live.push(lc);
            c3_all_polys.push(pc);
        }
        Ok(Self {
            live,
            polys,
            c3_nbr_mask,
            c3_all_live,
            c3_all_polys,
        })
    }
}

fn apply_c3_raw(
    mi: usize,
    all_marks: &[[i64; 2]],
    nbr_mask: u64,
    g: &VerifierGeom,
    live: &mut AngleMask,
    polys: &mut [Poly],
) {
    if nbr_mask == 0 || live.is_empty() {
        return;
    }
    let [mx, my] = all_marks[mi];
    let k = g.k;
    let ws = live.words64();
    for wi in 0..g.n_words {
        let mut bits = ws[wi];
        let base_b = wi << 6;
        while bits != 0 {
            let b = base_b + bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let rays = g.incident_rays(b);
            let mut p = polys[b];
            let mut nm = nbr_mask;
            while nm != 0 {
                let t = nm.trailing_zeros() as usize;
                nm &= nm - 1;
                let dx = mx - all_marks[t][0];
                let dy = my - all_marks[t][1];
                let mut hps = [(0i64, 0i64, 0i128); 8];
                for (idx, &j) in rays.iter().enumerate() {
                    let d_dot =
                        (dx as i128) * (g.ray_x[j] as i128) + (dy as i128) * (g.ray_y[j] as i128);
                    hps[idx] = (
                        g.ray_x[j],
                        g.ray_y[j],
                        (g.hw(b, j % k) as i128) - d_dot,
                    );
                }
                p = p.clip_union(&hps);
                if p.is_empty() {
                    break;
                }
            }
            if p.is_empty() {
                live.clear(b);
                polys[b] = Poly::EMPTY;
            } else {
                polys[b] = p;
            }
        }
    }
}

#[derive(Clone)]
struct VerifierState {
    k: usize,
    n_words: usize,
    live: Vec<AngleMask>,
    /// Flat `[sq * k + bin]` layout: single allocation per state instead of `nc` Vecs!
    polys: Vec<Poly>,
    bboxes: Vec<[i32; 4]>,
    bbox_dirty: u64,
    news: [i64; 64],
    lines_dirty: u64,
}

impl VerifierState {
    #[inline]
    fn copy_from(&mut self, src: &Self) {
        self.k = src.k;
        self.n_words = src.n_words;
        self.live.copy_from_slice(&src.live);
        self.polys.copy_from_slice(&src.polys);
        self.bboxes.copy_from_slice(&src.bboxes);
        self.bbox_dirty = src.bbox_dirty;
        self.news = src.news;
        self.lines_dirty = src.lines_dirty;
    }

    #[inline]
    fn refresh_bbox(&mut self, s: usize) {
        let m = self.live[s];
        if m.is_empty() {
            self.bboxes[s] = [0, -1, 0, -1];
            self.bbox_dirty &= !(1u64 << s);
            return;
        }
        let base = s * self.k;
        let b0 = m.first_bit().unwrap();
        let (mut x0, mut x1, mut y0, mut y1) = self.polys[base + b0].bbox();
        let ws = m.words64();
        for wi in 0..self.n_words {
            let mut bits = ws[wi];
            let base_b = wi << 6;
            while bits != 0 {
                let b = base_b + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let (bx0, bx1, by0, by1) = self.polys[base + b].bbox();
                if bx0 < x0 { x0 = bx0; }
                if bx1 > x1 { x1 = bx1; }
                if by0 < y0 { y0 = by0; }
                if by1 > y1 { y1 = by1; }
            }
        }
        self.bboxes[s] = [x0, x1, y0, y1];
        self.bbox_dirty &= !(1u64 << s);
    }

    #[inline]
    fn get_bbox(&mut self, s: usize) -> Option<(i32, i32, i32, i32)> {
        if self.live[s].is_empty() {
            return None;
        }
        if (self.bbox_dirty & (1u64 << s)) != 0 {
            self.refresh_bbox(s);
        }
        let [x0, x1, y0, y1] = self.bboxes[s];
        Some((x0, x1, y0, y1))
    }
}

#[derive(Clone, Copy)]
struct ActRaw {
    j_mod: u32,
    tol: u32,
    rx: i64,
    ry: i64,
    base_tol: i64,
}

/// Pre-allocated per-core scratch buffers for zero-allocation exact raw-ray replay.
struct VerifyScratch {
    s_inc: Vec<i64>,
    s_all: Vec<i64>,
    active_raw: Vec<ActRaw>,
    pair_gen: u32,
    pair_all_gen: Vec<u32>,
    pair_all_base: Vec<i64>,
    chunk_bbox: [[i32; 4]; MAX_CHUNKS],
    chunk_active: [bool; MAX_CHUNKS],
    contribs: [i64; 64],
}

impl VerifyScratch {
    fn new(nr: usize) -> Self {
        Self {
            s_inc: vec![i64::MAX; nr],
            s_all: vec![i64::MAX; nr],
            active_raw: Vec::with_capacity(nr),
            pair_gen: 0,
            pair_all_gen: vec![0u32; nr],
            pair_all_base: vec![i64::MAX; nr],
            chunk_bbox: [[0i32; 4]; MAX_CHUNKS],
            chunk_active: [false; MAX_CHUNKS],
            contribs: [0i64; 64],
        }
    }
}

fn init_mark_c1_c2_c4_raw(
    mi: usize,
    all_marks: &[[i64; 2]],
    g: &VerifierGeom,
) -> Result<(AngleMask, Vec<Poly>), String> {
    let k = g.k;
    let nr = 4 * k;
    let [mx, my] = all_marks[mi];
    let r = g.own_radius as i128;
    let close_dist = 2 * g.unit;

    let mut live = AngleMask::EMPTY;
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
        let ix0 = i32::try_from(x0)
            .map_err(|_| format!("mark {mi} bin {b} x0 ({x0}) overflows i32"))?;
        let ix1 = i32::try_from(x1)
            .map_err(|_| format!("mark {mi} bin {b} x1 ({x1}) overflows i32"))?;
        let iy0 = i32::try_from(y0)
            .map_err(|_| format!("mark {mi} bin {b} y0 ({y0}) overflows i32"))?;
        let iy1 = i32::try_from(y1)
            .map_err(|_| format!("mark {mi} bin {b} y1 ({y1}) overflows i32"))?;
        let mut p = Poly::from_box(ix0, ix1, iy0, iy1);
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
            live.set(b);
            polys[b] = p;
        }
    }

    Ok((live, polys))
}

fn canonical_lines_independent(
    coords: &[[i64; 2]],
    unit: i64,
    half_board: i64,
) -> (Vec<i64>, Vec<i64>) {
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

#[inline]
fn square_chord_lb_exact(
    state: &VerifierState,
    coords: &[[i64; 2]],
    g: &VerifierGeom,
    s: usize,
    is_vertical: bool,
    c: i64,
) -> i64 {
    let m = state.live[s];
    if m.is_empty() {
        return i64::MAX / 64;
    }
    let m_coord = if is_vertical {
        coords[s][0]
    } else {
        coords[s][1]
    };
    if (m_coord - c).abs() > g.max_reach_plus_u {
        return 0;
    }
    if (state.bbox_dirty & (1u64 << s)) == 0 {
        let [bx0, bx1, by0, by1] = state.bboxes[s];
        let (lo, hi) = if is_vertical {
            (m_coord + bx0 as i64, m_coord + bx1 as i64)
        } else {
            (m_coord + by0 as i64, m_coord + by1 as i64)
        };
        if lo >= c + g.max_xout || hi <= c - g.max_xout {
            return 0;
        }
    }
    let base = s * state.k;
    let mut min_lb = i64::MAX;
    let ws = m.words64();
    for wi in 0..state.n_words {
        let mut bits = ws[wi];
        let base_b = wi << 6;
        while bits != 0 {
            let b = base_b + bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let (x0, x1, y0, y1) = state.polys[base + b].bbox();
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
                    return 0;
                }
            }
        }
    }
    min_lb
}

fn chord_sum_on_line_mask(
    state: &VerifierState,
    coords: &[[i64; 2]],
    g: &VerifierGeom,
    is_vertical: bool,
    c: i64,
    near_mask: u64,
    contribs: &mut [i64; 64],
) -> i64 {
    let mut total = 0i64;
    let mut sm = near_mask;
    while sm != 0 {
        let s = sm.trailing_zeros() as usize;
        sm &= sm - 1;
        if state.live[s].is_empty() {
            return i64::MAX / 2;
        }
        let lb = square_chord_lb_exact(state, coords, g, s, is_vertical, c);
        contribs[s] = lb;
        total += lb;
    }
    total
}

fn chord_sum_on_line_full(
    state: &VerifierState,
    coords: &[[i64; 2]],
    g: &VerifierGeom,
    is_vertical: bool,
    c: i64,
) -> i64 {
    let mut total = 0i64;
    for s in 0..coords.len() {
        if state.live[s].is_empty() {
            return i64::MAX / 2;
        }
        total += square_chord_lb_exact(state, coords, g, s, is_vertical, c);
    }
    total
}

/// Build exact `s_inc` (antipodal 0..2K) and exact chunk bboxes for sender `s1` into `sc`.
#[inline]
fn build_sender_raw(
    state: &VerifierState,
    s1: usize,
    g: &VerifierGeom,
    sc: &mut VerifyScratch,
    prof: bool,
) {
    let k = g.k;
    let half_nr = 2 * k;
    let n_words = g.n_words;
    let n_chunks = g.n_chunks;
    let l1 = state.live[s1];
    let base1 = s1 * k;

    let t_sinc = if prof { Some(Instant::now()) } else { None };
    for j in 0..half_nr {
        let j_mod = j % k;
        let j_opp = j + half_nr;
        let b_a = j_mod;
        let b_b = if b_a == 0 { k - 1 } else { b_a - 1 };
        let rx = g.ray_x[j];
        let ry = g.ray_y[j];
        let mut best1 = i64::MAX;
        let mut best2 = i64::MAX;
        if l1.contains(b_a) {
            let (mn, mx) = state.polys[base1 + b_a].min_max_proj_i64(rx, ry);
            let w = g.hw_quad_flat[b_a * k + j_mod];
            let v1 = mn + w;
            let v2 = -mx + w;
            if v1 < best1 {
                best1 = v1;
            }
            if v2 < best2 {
                best2 = v2;
            }
        }
        if l1.contains(b_b) {
            let (mn, mx) = state.polys[base1 + b_b].min_max_proj_i64(rx, ry);
            let w = g.hw_quad_flat[b_b * k + j_mod];
            let v1 = mn + w;
            let v2 = -mx + w;
            if v1 < best1 {
                best1 = v1;
            }
            if v2 < best2 {
                best2 = v2;
            }
        }
        sc.s_inc[j] = best1;
        sc.s_inc[j_opp] = best2;
        sc.s_all[j] = i64::MAX;
        sc.s_all[j_opp] = i64::MAX;
    }
    if let Some(t0) = t_sinc {
        VP_SINC_NS.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
    }

    for c in 0..n_chunks {
        let cm = l1 & g.chunk_masks[c];
        if cm.is_empty() {
            sc.chunk_active[c] = false;
            continue;
        }
        sc.chunk_active[c] = true;
        let b0 = cm.first_bit().unwrap();
        let (mut x0, mut x1, mut y0, mut y1) = state.polys[base1 + b0].bbox();
        let ws = cm.words64();
        for wi in 0..n_words {
            let mut bits = ws[wi];
            let base_b = wi << 6;
            while bits != 0 {
                let b = base_b + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let (bx0, bx1, by0, by1) = state.polys[base1 + b].bbox();
                if bx0 < x0 { x0 = bx0; }
                if bx1 > x1 { x1 = bx1; }
                if by0 < y0 { y0 = by0; }
                if by1 > y1 { y1 = by1; }
            }
        }
        sc.chunk_bbox[c] = [x0, x1, y0, y1];
    }
}

/// Exact raw-ray SAT clipping of receiver `s2` against already-built sender `s1` in `sc`.
/// Returns `true` if `s2` became empty (contradiction!).
#[allow(clippy::too_many_arguments)]
fn receive_pair_raw(
    state: &mut VerifierState,
    coords: &[[i64; 2]],
    g: &VerifierGeom,
    sc: &mut VerifyScratch,
    s1: usize,
    s1_box: (i32, i32, i32, i32),
    s2: usize,
    best_j: usize,
    use_tol: bool,
    prof: bool,
) -> bool {
    let l2 = state.live[s2];
    if l2.is_empty() {
        return true;
    }
    let k = g.k;
    let nr = 4 * k;
    let n_words = g.n_words;
    let n_chunks = g.n_chunks;
    let l1 = state.live[s1];
    let base1 = s1 * k;
    let base2 = s2 * k;
    let [mx1, my1] = coords[s1];
    let [mx2, my2] = coords[s2];
    let (s1_x0, s1_x1, s1_y0, s1_y1) = s1_box;
    let Some((s2_x0, s2_x1, s2_y0, s2_y1)) = state.get_bbox(s2) else {
        return true;
    };

    let touch_dist = 2 * g.max_xout;
    // Explicit runtime overflow proof for Stage 1A/2 i64 dot products:
    // |coord| <= 1e8 and |rx|, |ry| <= 1e8 => |vx*rx + vy*ry| <= 2e16 << i64::MAX (9.22e18).
    const DOT_BOUND: i64 = 100_000_000;
    let s2_max_abs = (s2_x0 as i64)
        .abs()
        .max((s2_x1 as i64).abs())
        .max((s2_y0 as i64).abs())
        .max((s2_y1 as i64).abs());
    let mut ray_max_abs = 0i64;
    if (mx1 + s1_x0 as i64) - (mx2 + s2_x1 as i64) >= touch_dist
        || (mx2 + s2_x0 as i64) - (mx1 + s1_x1 as i64) >= touch_dist
        || (my1 + s1_y0 as i64) - (my2 + s2_y1 as i64) >= touch_dist
        || (my2 + s2_y0 as i64) - (my1 + s1_y1 as i64) >= touch_dist
    {
        if prof {
            VP_PAIRS.fetch_add(1, Ordering::Relaxed);
            VP_PAIRS_SEP.fetch_add(1, Ordering::Relaxed);
        }
        return false;
    }
    let dmx = mx2 - mx1;
    let dmy = my2 - my1;

    let t_filt = if prof { Some(Instant::now()) } else { None };
    sc.active_raw.clear();
    let mut pair_sep = false;
    for &off in &g.dyadic_offsets {
        let mut j = best_j + off;
        if j >= nr {
            j -= nr;
        }
        let si = sc.s_inc[j];
        if si == i64::MAX {
            continue;
        }
        let j_mod = j % k;
        let rx = g.ray_x[j];
        let ry = g.ray_y[j];
        let base = si - (dmx * rx + dmy * ry);
        let tol = if use_tol { (rx.abs() + ry.abs()) << 1 } else { 0 };
        let base_tol = base - tol;
        let min_p2 = (if rx >= 0 { s2_x0 } else { s2_x1 } as i64) * rx
            + (if ry >= 0 { s2_y0 } else { s2_y1 } as i64) * ry;
        if min_p2 >= g.max_hw_quad[j_mod] + base_tol {
            pair_sep = true;
            break;
        }
        let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
            + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
        if max_p2 >= g.min_hw_quad[j_mod] + base_tol {
            ray_max_abs = ray_max_abs.max(rx.abs()).max(ry.abs());
            sc.active_raw.push(ActRaw {
                j_mod: u32::try_from(j_mod).expect("j_mod exceeds u32"),
                tol: u32::try_from(tol).expect("tol exceeds u32"),
                rx,
                ry,
                base_tol,
            });
        }
    }
    assert!(
        s2_max_abs <= DOT_BOUND && ray_max_abs <= DOT_BOUND,
        "coordinate/ray magnitude exceeds safe i64 dot-product bound"
    );
    if let Some(t0) = t_filt {
        VP_FILTER_NS.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
        VP_PAIRS.fetch_add(1, Ordering::Relaxed);
        if pair_sep {
            VP_PAIRS_SEP.fetch_add(1, Ordering::Relaxed);
        } else {
            VP_ACT_RAW_SUM.fetch_add(sc.active_raw.len() as u64, Ordering::Relaxed);
        }
    }
    if pair_sep {
        return false;
    }

    sc.pair_gen = sc.pair_gen.wrapping_add(1);
    if sc.pair_gen == 0 {
        sc.pair_all_gen.fill(0);
        sc.pair_gen = 1;
    }

    let mut last_sep_ri: usize = usize::MAX;
    let ws2 = l2.words64();
    for wi2 in 0..n_words {
        let mut bits2 = ws2[wi2];
        let base_b2 = wi2 << 6;
        while bits2 != 0 {
            let b2 = base_b2 + bits2.trailing_zeros() as usize;
            bits2 &= bits2 - 1;
            let poly2 = state.polys[base2 + b2];
            let nv = poly2.len as usize;
            let all_mask: u8 = ((1u16 << nv) - 1) as u8;
            let hw_b2 = &g.hw_quad_flat[b2 * k..(b2 + 1) * k];

            let mut vx = [poly2.verts[0][0] as i64; 8];
            let mut vy = [poly2.verts[0][1] as i64; 8];
            for i in 1..nv {
                vx[i] = poly2.verts[i][0] as i64;
                vy[i] = poly2.verts[i][1] as i64;
            }

            let t_1a = if prof { Some(Instant::now()) } else { None };
            let mut rays_1a = 0u64;
            if last_sep_ri < sc.active_raw.len() {
                rays_1a = 1;
                let ar = sc.active_raw[last_sep_ri];
                let thresh_tol = hw_b2[ar.j_mod as usize] + ar.base_tol;
                let mut all_ok = true;
                for vi in 0..nv {
                    if vx[vi] * ar.rx + vy[vi] * ar.ry < thresh_tol {
                        all_ok = false;
                        break;
                    }
                }
                if all_ok {
                    if let Some(t0) = t_1a {
                        VP_1A_NS.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
                        VP_BINS.fetch_add(1, Ordering::Relaxed);
                        VP_1A_RAYS.fetch_add(1, Ordering::Relaxed);
                        VP_1A_OK.fetch_add(1, Ordering::Relaxed);
                    }
                    continue;
                }
            }

            let mut cov_all = 0u8;
            let mut hit_ri = [0u16; MAX_RAYS];
            let mut hit_cm = [0u8; MAX_RAYS];
            let mut n_hit = 0usize;
            if nv <= 4 {
                let (vx0, vx1, vx2, vx3) = (vx[0], vx[1], vx[2], vx[3]);
                let (vy0, vy1, vy2, vy3) = (vy[0], vy[1], vy[2], vy[3]);
                for (ri, ar) in sc.active_raw.iter().enumerate() {
                    rays_1a += 1;
                    let thresh_tol = hw_b2[ar.j_mod as usize].wrapping_add(ar.base_tol);
                    let (rx, ry) = (ar.rx, ar.ry);
                    let cm = (((vx0.wrapping_mul(rx).wrapping_add(vy0.wrapping_mul(ry)) >= thresh_tol) as u8)
                        | (((vx1.wrapping_mul(rx).wrapping_add(vy1.wrapping_mul(ry)) >= thresh_tol) as u8) << 1)
                        | (((vx2.wrapping_mul(rx).wrapping_add(vy2.wrapping_mul(ry)) >= thresh_tol) as u8) << 2)
                        | (((vx3.wrapping_mul(rx).wrapping_add(vy3.wrapping_mul(ry)) >= thresh_tol) as u8) << 3))
                        & all_mask;
                    if cm != 0 {
                        hit_ri[n_hit] = ri as u16;
                        hit_cm[n_hit] = cm;
                        n_hit += 1;
                        cov_all |= cm;
                        if cov_all == all_mask {
                            if cm == all_mask {
                                last_sep_ri = ri;
                            }
                            break;
                        }
                    }
                }
            } else {
                let (bx0, bx1, by0, by1) = poly2.bbox();
                let (bx0, bx1, by0, by1) = (bx0 as i64, bx1 as i64, by0 as i64, by1 as i64);
                let (vx0, vx1, vx2, vx3) = (vx[0], vx[1], vx[2], vx[3]);
                let (vx4, vx5, vx6, vx7) = (vx[4], vx[5], vx[6], vx[7]);
                let (vy0, vy1, vy2, vy3) = (vy[0], vy[1], vy[2], vy[3]);
                let (vy4, vy5, vy6, vy7) = (vy[4], vy[5], vy[6], vy[7]);
                for (ri, ar) in sc.active_raw.iter().enumerate() {
                    rays_1a += 1;
                    let thresh_tol = hw_b2[ar.j_mod as usize].wrapping_add(ar.base_tol);
                    let (rx, ry) = (ar.rx, ar.ry);
                    let x0 = rx.wrapping_mul(bx0);
                    let x1 = rx.wrapping_mul(bx1);
                    let y0 = ry.wrapping_mul(by0);
                    let y1 = ry.wrapping_mul(by1);
                    if x0.max(x1).wrapping_add(y0.max(y1)) < thresh_tol {
                        continue;
                    }
                    if x0.min(x1).wrapping_add(y0.min(y1)) >= thresh_tol {
                        last_sep_ri = ri;
                        cov_all = all_mask;
                        break;
                    }
                    let cm = (((vx0.wrapping_mul(rx).wrapping_add(vy0.wrapping_mul(ry)) >= thresh_tol) as u8)
                        | (((vx1.wrapping_mul(rx).wrapping_add(vy1.wrapping_mul(ry)) >= thresh_tol) as u8) << 1)
                        | (((vx2.wrapping_mul(rx).wrapping_add(vy2.wrapping_mul(ry)) >= thresh_tol) as u8) << 2)
                        | (((vx3.wrapping_mul(rx).wrapping_add(vy3.wrapping_mul(ry)) >= thresh_tol) as u8) << 3)
                        | (((vx4.wrapping_mul(rx).wrapping_add(vy4.wrapping_mul(ry)) >= thresh_tol) as u8) << 4)
                        | (((vx5.wrapping_mul(rx).wrapping_add(vy5.wrapping_mul(ry)) >= thresh_tol) as u8) << 5)
                        | (((vx6.wrapping_mul(rx).wrapping_add(vy6.wrapping_mul(ry)) >= thresh_tol) as u8) << 6)
                        | (((vx7.wrapping_mul(rx).wrapping_add(vy7.wrapping_mul(ry)) >= thresh_tol) as u8) << 7))
                        & all_mask;
                    if cm != 0 {
                        hit_ri[n_hit] = ri as u16;
                        hit_cm[n_hit] = cm;
                        n_hit += 1;
                        cov_all |= cm;
                        if cov_all == all_mask {
                            if cm == all_mask {
                                last_sep_ri = ri;
                            }
                            break;
                        }
                    }
                }
            }
            if let Some(t0) = t_1a {
                VP_1A_NS.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
                VP_BINS.fetch_add(1, Ordering::Relaxed);
                VP_1A_RAYS.fetch_add(rays_1a, Ordering::Relaxed);
                if cov_all == all_mask {
                    VP_1A_OK.fetch_add(1, Ordering::Relaxed);
                }
            }
            if cov_all == all_mask {
                continue;
            }
            let mut uncovered: u8 = all_mask & !cov_all;

            let t_1b = if prof { Some(Instant::now()) } else { None };
            let inc2 = g.incident_rays(b2);
            let mut inc2_thresh = [i64::MAX; 8];
            for (idx, &j) in inc2.iter().enumerate() {
                let j_mod = j % k;
                let base = if sc.pair_all_gen[j] == sc.pair_gen {
                    sc.pair_all_base[j]
                } else {
                    sc.pair_all_gen[j] = sc.pair_gen;
                    let rx = g.ray_x[j];
                    let ry = g.ray_y[j];
                    let dm_dot = dmx * rx + dmy * ry;
                    let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
                        + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                    let min_p1 = (if rx >= 0 { s1_x0 } else { s1_x1 } as i64) * rx
                        + (if ry >= 0 { s1_y0 } else { s1_y1 } as i64) * ry;
                    let bval = if dm_dot + max_p2 - min_p1 < 2 * g.min_hw_quad[j_mod] {
                        i64::MAX
                    } else {
                        let mut sa = sc.s_all[j];
                        if sa == i64::MAX {
                            let mut best = sc.s_inc[j];
                            for c in 0..n_chunks {
                                if !sc.chunk_active[c] {
                                    continue;
                                }
                                let [cx0, cx1, cy0, cy1] = sc.chunk_bbox[c];
                                let mp = (if rx >= 0 { cx0 } else { cx1 } as i64) * rx
                                    + (if ry >= 0 { cy0 } else { cy1 } as i64) * ry;
                                if mp + g.chunk_min_w_quad[c][j_mod] >= best {
                                    continue;
                                }
                                let cm = l1 & g.chunk_masks[c];
                                let cws = cm.words64();
                                for wi in 0..n_words {
                                    let mut cbits = cws[wi];
                                    let cb = wi << 6;
                                    while cbits != 0 {
                                        let b1 = cb + cbits.trailing_zeros() as usize;
                                        cbits &= cbits - 1;
                                        let v = state.polys[base1 + b1].min_proj_i64(rx, ry)
                                            + g.hw_quad_flat[b1 * k + j_mod];
                                        if v < best {
                                            best = v;
                                        }
                                    }
                                }
                            }
                            sa = best;
                            sc.s_all[j] = sa;
                        }
                        if sa >= sc.s_inc[j] {
                            i64::MAX
                        } else {
                            let b = sa - dm_dot;
                            if max_p2 >= g.min_hw_quad[j_mod] + b {
                                b
                            } else {
                                i64::MAX
                            }
                        }
                    };
                    sc.pair_all_base[j] = bval;
                    bval
                };
                if base == i64::MAX {
                    continue;
                }
                let rx = g.ray_x[j];
                let ry = g.ray_y[j];
                let thresh = hw_b2[j_mod] + base;
                let tol = if use_tol { (rx.abs() + ry.abs()) << 1 } else { 0 };
                let thresh_tol = thresh - tol;
                inc2_thresh[idx] = thresh;
                let mut u = uncovered;
                while u != 0 {
                    let vi = u.trailing_zeros() as usize;
                    u &= u - 1;
                    if vx[vi] * rx + vy[vi] * ry >= thresh_tol {
                        uncovered &= !(1u8 << vi);
                    }
                }
                if uncovered == 0 {
                    break;
                }
            }
            if let Some(t0) = t_1b {
                VP_1B_NS.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
                if uncovered == 0 {
                    VP_1B_OK.fetch_add(1, Ordering::Relaxed);
                }
            }
            if uncovered == 0 {
                continue;
            }
            let t_s2 = if prof { Some(Instant::now()) } else { None };
            if prof {
                VP_STAGE2.fetch_add(1, Ordering::Relaxed);
            }

            let covered_mask = all_mask & !uncovered;
            if covered_mask == 0 {
                if prof {
                    VP_S2_DEAD.fetch_add(1, Ordering::Relaxed);
                }
                state.live[s2].clear(b2);
                state.polys[base2 + b2] = Poly::EMPTY;
                state.bbox_dirty |= 1u64 << s2;
                state.news[s2] = state.news[s2].saturating_add(g.unit);
                state.lines_dirty |= 1u64 << s2;
                if state.live[s2].is_empty() {
                    return true;
                }
                continue;
            }

            let mut trans_edges = [(0usize, 0usize); 8];
            let mut edx = [0i64; 8];
            let mut edy = [0i64; 8];
            let mut n_trans = 0usize;
            let mut trans_in_mask = 0u8;
            if nv >= 2 {
                for i in 0..nv {
                    let j_v = (i + 1) % nv;
                    let ci = (covered_mask & (1u8 << i)) != 0;
                    let cj = (covered_mask & (1u8 << j_v)) != 0;
                    if ci && !cj {
                        trans_edges[n_trans] = (i, j_v);
                        edx[n_trans] = vx[i] - vx[j_v];
                        edy[n_trans] = vy[i] - vy[j_v];
                        trans_in_mask |= 1u8 << i;
                        n_trans += 1;
                    } else if cj && !ci {
                        trans_edges[n_trans] = (j_v, i);
                        edx[n_trans] = vx[j_v] - vx[i];
                        edy[n_trans] = vy[j_v] - vy[i];
                        trans_in_mask |= 1u8 << j_v;
                        n_trans += 1;
                    }
                }
            }
            let mut best_num = [0i64; 8];
            let mut best_den = [1i64; 8];
            if n_trans > 0 {
                for hi in 0..n_hit {
                    let cm = hit_cm[hi];
                    if (cm & trans_in_mask) == 0 {
                        continue;
                    }
                    let ar = sc.active_raw[hit_ri[hi] as usize];
                    let thresh = hw_b2[ar.j_mod as usize]
                        .wrapping_add(ar.base_tol)
                        .wrapping_add(ar.tol as i64);
                    let (rx, ry) = (ar.rx, ar.ry);
                    for ti in 0..n_trans {
                        let (vi, _vj) = trans_edges[ti];
                        if (cm & (1u8 << vi)) == 0 {
                            continue;
                        }
                        let v_in = vx[vi]
                            .wrapping_mul(rx)
                            .wrapping_add(vy[vi].wrapping_mul(ry))
                            .wrapping_sub(thresh);
                        if v_in > 0 {
                            let den = edx[ti]
                                .wrapping_mul(rx)
                                .wrapping_add(edy[ti].wrapping_mul(ry));
                            if (v_in as u128).wrapping_mul(best_den[ti] as u128)
                                > (best_num[ti] as u128).wrapping_mul(den as u128)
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
                        let (vi, _vj) = trans_edges[ti];
                        let v_in = vx[vi] * rx + vy[vi] * ry - thresh;
                        if v_in > 0 {
                            let den = edx[ti] * rx + edy[ti] * ry;
                            if (v_in as u128).wrapping_mul(best_den[ti] as u128)
                                > (best_num[ti] as u128).wrapping_mul(den as u128)
                            {
                                best_num[ti] = v_in;
                                best_den[ti] = den;
                            }
                        }
                    }
                }
                let mut reemitted = covered_mask;
                for ti in 0..n_trans {
                    if best_num[ti] > 0 {
                        let den = best_den[ti];
                        let rem = den - best_num[ti];
                        let (vi, vj) = trans_edges[ti];
                        let md = (vx[vj] - vx[vi]).abs().max((vy[vj] - vy[vi]).abs());
                        if (rem as u128).wrapping_mul(md as u128) < (den as u128) {
                            reemitted |= 1u8 << vj;
                        }
                    } else {
                        best_den[ti] = 0;
                    }
                }
                if reemitted == all_mask {
                    if prof {
                        VP_S2_REEMIT.fetch_add(1, Ordering::Relaxed);
                    }
                    continue;
                }
            }

            let next = poly2.finish_from_transitions(
                covered_mask,
                &trans_edges[..n_trans],
                &best_num[..n_trans],
                &best_den[..n_trans],
            );
            if let Some(t0) = t_s2 {
                VP_2_NS.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
            }
            if next.is_empty() {
                if prof {
                    VP_S2_DEAD.fetch_add(1, Ordering::Relaxed);
                }
                state.live[s2].clear(b2);
                state.polys[base2 + b2] = Poly::EMPTY;
                state.bbox_dirty |= 1u64 << s2;
                state.news[s2] = state.news[s2].saturating_add(g.unit);
                state.lines_dirty |= 1u64 << s2;
                if state.live[s2].is_empty() {
                    return true;
                }
            } else if next != poly2 {
                if prof {
                    VP_S2_CHANGED.fetch_add(1, Ordering::Relaxed);
                }
                let drop = poly2.bbox_perim() - next.bbox_perim();
                state.polys[base2 + b2] = next;
                state.bbox_dirty |= 1u64 << s2;
                if drop > 0 {
                    state.news[s2] = state.news[s2].saturating_add(drop);
                    state.lines_dirty |= 1u64 << s2;
                }
            } else if prof {
                VP_S2_SAME.fetch_add(1, Ordering::Relaxed);
            }
        }
    }
    false
}

/// Strict raw-ray exact propagation using exact-integer priority-queue scheduling
/// (ZERO floating-point decisions, ZERO shortcut envelopes: checks ALL `0..4K` raw antipodal rays).
#[allow(clippy::too_many_arguments)]
fn propagate_strict_raw(
    state: &mut VerifierState,
    coords: &[[i64; 2]],
    neighbors: &[Vec<(usize, usize)>], // (local_s2, best_ray_idx)
    h_lines: &[i64],
    h_near: &[u64],
    v_lines: &[i64],
    v_near: &[u64],
    g: &VerifierGeom,
    sc: &mut VerifyScratch,
    dirty_sq: Option<usize>,
    reset_all: bool,
    min_avg_drop: i64,
    max_steps: usize,
    use_tol: bool,
) {
    let nc = coords.len();
    let k = g.k;
    let nr = 4 * k;
    let n_words = g.n_words;
    let board_len = 2 * g.half_board;
    let all_sq_mask: u64 = if nc >= 64 { u64::MAX } else { (1u64 << nc) - 1 };
    let prof = prof_enabled();
    if prof {
        VP_CALLS.fetch_add(1, Ordering::Relaxed);
        if !use_tol {
            VP_POLISH.fetch_add(1, Ordering::Relaxed);
        }
    }

    for s in 0..nc {
        if state.live[s].is_empty() {
            return;
        }
    }
    let init_news = g.unit.saturating_mul(k as i64).max(1_000_000_000);
    if reset_all {
        for s in 0..nc {
            state.news[s] = init_news;
        }
        state.lines_dirty = all_sq_mask;
    } else if let Some(sq) = dirty_sq {
        // Pull non-apart neighbors into freshly-split `sq` first without wiping other squares' news!
        let touch_dist = 2 * g.max_xout;
        let [mx_sq, my_sq] = coords[sq];
        let Some((sq_x0, sq_x1, sq_y0, sq_y1)) = state.get_bbox(sq) else {
            return;
        };
        let abs_sq_x0 = mx_sq + sq_x0 as i64;
        let abs_sq_x1 = mx_sq + sq_x1 as i64;
        let abs_sq_y0 = my_sq + sq_y0 as i64;
        let abs_sq_y1 = my_sq + sq_y1 as i64;
        for &(nbr, rev_best_j) in &neighbors[sq] {
            let Some(nbr_box) = state.get_bbox(nbr) else {
                return;
            };
            let [mx_n, my_n] = coords[nbr];
            if (mx_n + nbr_box.0 as i64) - abs_sq_x1 >= touch_dist
                || abs_sq_x0 - (mx_n + nbr_box.1 as i64) >= touch_dist
                || (my_n + nbr_box.2 as i64) - abs_sq_y1 >= touch_dist
                || abs_sq_y0 - (my_n + nbr_box.3 as i64) >= touch_dist
            {
                continue;
            }
            build_sender_raw(state, nbr, g, sc, prof);
            let fwd_best_j = (rev_best_j + 2 * k) % nr;
            if receive_pair_raw(
                state,
                coords,
                g,
                sc,
                nbr,
                nbr_box,
                sq,
                fwd_best_j,
                use_tol,
                prof,
            ) {
                return;
            }
        }
        state.news[sq] = init_news;
        state.lines_dirty |= 1u64 << sq;
    }
    let mut steps = 0usize;
    let line_interval = nc.max(16);

    loop {
        // Pick square `s1` with highest exact integer priority `news[s] / (lc * (span + U/50))`
        // among squares with average drop `news[s] >= min_avg_drop * lc` (100% pure integer, zero floats!).
        let mut best_s1: Option<usize> = None;
        let mut best_num: i128 = 0;
        let mut best_den: i128 = 1;
        let span_pad = (g.unit / 50).max(1) as i128;
        for s in 0..nc {
            let nw = state.news[s];
            if nw <= 0 {
                continue;
            }
            let lc = state.live[s].count_ones() as i64;
            if lc == 0 {
                return;
            }
            if nw < min_avg_drop.saturating_mul(lc) {
                continue;
            }
            if (state.bbox_dirty & (1u64 << s)) != 0 {
                state.refresh_bbox(s);
            }
            let [bx0, bx1, by0, by1] = state.bboxes[s];
            let span = ((bx1 as i64 - bx0 as i64) + (by1 as i64 - by0 as i64)).max(0) as i128;
            let num = nw as i128;
            let den = (lc as i128) * (span + span_pad);
            if best_s1.is_none() || num * best_den > best_num * den {
                best_s1 = Some(s);
                best_num = num;
                best_den = den;
            }
        }

        let run_lines_now =
            best_s1.is_none() || steps >= max_steps || (steps > 0 && steps % line_interval == 0);
        if run_lines_now && state.lines_dirty != 0 {
            if state.bbox_dirty != 0 {
                let mut bm = state.bbox_dirty;
                while bm != 0 {
                    let s = bm.trailing_zeros() as usize;
                    bm &= bm - 1;
                    state.refresh_bbox(s);
                }
            }
            let t_lines = if prof { Some(Instant::now()) } else { None };
            let mut line_changed = false;
            let check_mask = state.lines_dirty;
            state.lines_dirty = 0;
            for &(is_vertical, lines, near_masks) in
                &[(false, h_lines, h_near), (true, v_lines, v_near)]
            {
                for (li, &c) in lines.iter().enumerate() {
                    let near = near_masks[li];
                    if (near & check_mask) == 0 {
                        continue;
                    }
                    let total = chord_sum_on_line_mask(
                        state,
                        coords,
                        g,
                        is_vertical,
                        c,
                        near,
                        &mut sc.contribs,
                    );
                    if total > board_len {
                        if let Some(t0) = t_lines {
                            VP_LINES_NS.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
                        }
                        return;
                    }
                    if total + 2 * g.unit > board_len {
                        let mut sm = near;
                        while sm != 0 {
                            let s = sm.trailing_zeros() as usize;
                            sm &= sm - 1;
                            let m_coord = if is_vertical {
                                coords[s][0]
                            } else {
                                coords[s][1]
                            };
                            let slack = board_len - (total - sc.contribs[s]);
                            let base_s = s * k;
                            let ws = state.live[s].words64();
                            for wi in 0..n_words {
                                let mut bits = ws[wi];
                                let base_b = wi << 6;
                                while bits != 0 {
                                    let b = base_b + bits.trailing_zeros() as usize;
                                    bits &= bits - 1;
                                    let Some(df) = g.forbidden_slab_radius(b, slack) else {
                                        continue;
                                    };
                                    let poly = state.polys[base_s + b];
                                    let (x0, x1, y0, y1) = poly.bbox();
                                    let (lo, hi) = if is_vertical {
                                        (m_coord + x0 as i64, m_coord + x1 as i64)
                                    } else {
                                        (m_coord + y0 as i64, m_coord + y1 as i64)
                                    };
                                    let left_dead = lo >= c - df;
                                    let right_dead = hi <= c + df;
                                    if left_dead && right_dead {
                                        state.live[s].clear(b);
                                        state.polys[base_s + b] = Poly::EMPTY;
                                        state.bbox_dirty |= 1u64 << s;
                                        state.news[s] = state.news[s].saturating_add(g.unit);
                                        state.lines_dirty |= 1u64 << s;
                                        line_changed = true;
                                        if state.live[s].is_empty() {
                                            if let Some(t0) = t_lines {
                                                VP_LINES_NS.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
                                            }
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
                                            let drop = poly.bbox_perim() - next.bbox_perim();
                                            if next.is_empty() {
                                                state.live[s].clear(b);
                                                state.polys[base_s + b] = Poly::EMPTY;
                                                state.news[s] = state.news[s].saturating_add(g.unit);
                                                if state.live[s].is_empty() {
                                                    if let Some(t0) = t_lines {
                                                        VP_LINES_NS.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
                                                    }
                                                    return;
                                                }
                                            } else {
                                                state.polys[base_s + b] = next;
                                                state.news[s] = state.news[s].saturating_add(drop.max(1));
                                            }
                                            state.bbox_dirty |= 1u64 << s;
                                            state.lines_dirty |= 1u64 << s;
                                            line_changed = true;
                                        }
                                    } else if right_dead {
                                        let thr = -((c - df - m_coord) as i128);
                                        let next = if is_vertical {
                                            poly.clip_halfplane(-1, 0, thr, false)
                                        } else {
                                            poly.clip_halfplane(0, -1, thr, false)
                                        };
                                        if next != poly {
                                            let drop = poly.bbox_perim() - next.bbox_perim();
                                            if next.is_empty() {
                                                state.live[s].clear(b);
                                                state.polys[base_s + b] = Poly::EMPTY;
                                                state.news[s] = state.news[s].saturating_add(g.unit);
                                                if state.live[s].is_empty() {
                                                    if let Some(t0) = t_lines {
                                                        VP_LINES_NS.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
                                                    }
                                                    return;
                                                }
                                            } else {
                                                state.polys[base_s + b] = next;
                                                state.news[s] = state.news[s].saturating_add(drop.max(1));
                                            }
                                            state.bbox_dirty |= 1u64 << s;
                                            state.lines_dirty |= 1u64 << s;
                                            line_changed = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if let Some(t0) = t_lines {
                VP_LINES_NS.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
            }
            if best_s1.is_none() && line_changed && steps < max_steps {
                continue;
            }
        }

        let Some(s1) = best_s1 else {
            break;
        };
        if steps >= max_steps {
            break;
        }
        steps += 1;
        if prof {
            VP_ROUNDS.fetch_add(1, Ordering::Relaxed);
        }
        state.news[s1] = 0;

        let Some(s1_box) = state.get_bbox(s1) else {
            return;
        };
        build_sender_raw(state, s1, g, sc, prof);

        for &(s2, best_j) in &neighbors[s1] {
            if receive_pair_raw(
                state,
                coords,
                g,
                sc,
                s1,
                s1_box,
                s2,
                best_j,
                use_tol,
                prof,
            ) {
                return;
            }
        }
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
    let k = state.k;
    let base = sq * k;
    state.bbox_dirty |= 1u64 << sq;
    if kind == 0 {
        let t = thresh.clamp(0, k as i64) as usize;
        let mask = AngleMask::mask_below(t);
        let keep = if is_left { mask } else { !mask };
        let dead = state.live[sq].and_not(keep);
        state.live[sq] &= keep;
        let ws = dead.words64();
        for wi in 0..state.n_words {
            let mut bits = ws[wi];
            let base_b = wi << 6;
            while bits != 0 {
                let b = base_b + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                state.polys[base + b] = Poly::EMPTY;
            }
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
    let ws = state.live[sq].words64();
    for wi in 0..state.n_words {
        let mut bits = ws[wi];
        let base_b = wi << 6;
        while bits != 0 {
            let b = base_b + bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let next = state.polys[base + b].clip_halfplane(ha, hb, hc, true);
            if next.is_empty() {
                state.live[sq].clear(b);
                state.polys[base + b] = Poly::EMPTY;
            } else {
                state.polys[base + b] = next;
            }
        }
    }
    Ok(())
}

fn verify_core_independent(
    core: &CoreCert,
    all_marks: &[[i64; 2]],
    base_domains: &BaseMarkDomains,
    g: &VerifierGeom,
) -> Result<(usize, usize), String> {
    let m = all_marks.len();
    let nc = core.marks.len();
    if nc == 0 {
        return Err(format!("core {} has empty mark list", core.id));
    }
    let mut seen = HashSet::new();
    let mut occ_mask = 0u64;
    for &mi in &core.marks {
        if mi >= m || !seen.insert(mi) {
            return Err(format!("core {} has invalid/duplicate mark {mi}", core.id));
        }
        occ_mask |= 1u64 << mi;
    }

    let coords: Vec<[i64; 2]> = core.marks.iter().map(|&mi| all_marks[mi]).collect();
    // Exact geometric non-overlap radius: two unit squares owning m_i and m_j can only intersect if
    // d_2(m_i, m_j) <= (2*R + U) * sqrt(2) <=> dx^2 + dy^2 <= 2 * (2*R + U)^2.
    let reach_sum = (2 * g.own_radius + g.unit) as i128;
    let pair_dist_sq = 2 * reach_sum * reach_sum;
    let nr = 4 * g.k;
    let mut neighbors: Vec<Vec<(usize, usize)>> = vec![Vec::new(); nc];
    for i in 0..nc {
        for j in 0..nc {
            if i != j {
                let dmx = (coords[j][0] - coords[i][0]) as i128;
                let dmy = (coords[j][1] - coords[i][1]) as i128;
                if dmx * dmx + dmy * dmy > pair_dist_sq {
                    continue;
                }
                let mut best_r = 0usize;
                let mut best_dot: i128 = -1;
                let mut best_len: i128 = 1;
                for r in 0..nr {
                    let dot = dmx * (g.ray_x[r] as i128) + dmy * (g.ray_y[r] as i128);
                    if dot > 0 {
                        let rl = g.ray_l[r] as i128;
                        if best_dot < 0 || dot * best_len > best_dot * rl {
                            best_dot = dot;
                            best_len = rl;
                            best_r = r;
                        }
                    }
                }
                neighbors[i].push((j, best_r));
            }
        }
    }
    let (h_lines, v_lines) = canonical_lines_independent(&coords, g.unit, g.half_board);
    let build_near = |lines: &[i64], is_x: bool| -> Vec<u64> {
        lines
            .iter()
            .map(|&c| {
                let mut mask = 0u64;
                for s in 0..nc {
                    let mc = if is_x { coords[s][0] } else { coords[s][1] };
                    if (mc - c).abs() <= g.max_reach_plus_u {
                        mask |= 1u64 << s;
                    }
                }
                mask
            })
            .collect()
    };
    let h_near = build_near(&h_lines, false);
    let v_near = build_near(&v_lines, true);

    let k = g.k;
    let mut live = Vec::with_capacity(nc);
    let mut polys = vec![Poly::EMPTY; nc * k];
    for (s, &mi) in core.marks.iter().enumerate() {
        let nbr_m = base_domains.c3_nbr_mask[mi];
        let dst = &mut polys[s * k..(s + 1) * k];
        if (nbr_m & !occ_mask) == 0 {
            live.push(base_domains.c3_all_live[mi]);
            dst.copy_from_slice(&base_domains.c3_all_polys[mi]);
        } else {
            let mut l = base_domains.live[mi];
            dst.copy_from_slice(&base_domains.polys[mi]);
            apply_c3_raw(mi, all_marks, nbr_m & occ_mask, g, &mut l, dst);
            live.push(l);
        }
    }

    let all_sq_mask = if nc >= 64 { u64::MAX } else { (1u64 << nc) - 1 };
    let init_news = g.unit.saturating_mul(k as i64).max(1_000_000_000);
    let mut state = VerifierState {
        k,
        n_words: g.n_words,
        live,
        polys,
        bboxes: vec![[0; 4]; nc],
        bbox_dirty: all_sq_mask,
        news: [init_news; 64],
        lines_dirty: all_sq_mask,
    };
    for s in 0..nc {
        state.refresh_bbox(s);
    }

    let mut scratch = VerifyScratch::new(4 * k);
    let mut state_pool: Vec<VerifierState> = Vec::new();

    #[allow(clippy::too_many_arguments)]
    fn replay(
        node: &ProofNode,
        state: &mut VerifierState,
        pool: &mut Vec<VerifierState>,
        coords: &[[i64; 2]],
        neighbors: &[Vec<(usize, usize)>],
        h_lines: &[i64],
        h_near: &[u64],
        v_lines: &[i64],
        v_near: &[u64],
        g: &VerifierGeom,
        sc: &mut VerifyScratch,
        core_id: usize,
        depth: usize,
        dirty_sq: Option<usize>,
    ) -> Result<(usize, usize), String> {
        let sub_leaves = node.count_leaves();
        let (init_steps, init_min_drop) = match node {
            ProofNode::Leaf { .. } => (coords.len() * 6, 8_000),
            ProofNode::Branch { .. } => {
                if depth == 0 {
                    (coords.len() * 2, 25_000)
                } else if sub_leaves <= 3 {
                    (16, 30_000)
                } else {
                    (32, 25_000)
                }
            }
        };
        propagate_strict_raw(
            state,
            coords,
            neighbors,
            h_lines,
            h_near,
            v_lines,
            v_near,
            g,
            sc,
            dirty_sq,
            false,
            init_min_drop,
            init_steps,
            true,
        );
        match node {
            ProofNode::Leaf { reason } => match *reason {
                LeafReason::EmptyDomain { sq } => {
                    if sq >= state.live.len() {
                        return Err(format!("core {core_id}: EmptyDomain sq={sq} out of range"));
                    }
                    if !state.live[sq].is_empty() && !state.live.iter().any(|m| m.is_empty()) {
                        propagate_strict_raw(
                            state,
                            coords,
                            neighbors,
                            h_lines,
                            h_near,
                            v_lines,
                            v_near,
                            g,
                            sc,
                            None,
                            true,
                            500,
                            coords.len() * 24,
                            true,
                        );
                    }
                    if !state.live[sq].is_empty() && !state.live.iter().any(|m| m.is_empty()) {
                        propagate_strict_raw(
                            state,
                            coords,
                            neighbors,
                            h_lines,
                            h_near,
                            v_lines,
                            v_near,
                            g,
                            sc,
                            None,
                            true,
                            1,
                            coords.len() * 96,
                            false,
                        );
                    }
                    if !state.live[sq].is_empty() && !state.live.iter().any(|m| m.is_empty()) {
                        return Err(format!(
                            "core {core_id} depth {depth}: EmptyDomain({sq}) FAILED ({} live bins remain!)",
                            state.live[sq].count_ones()
                        ));
                    }
                    Ok((1, depth))
                }
                LeafReason::LineCutH { c } => {
                    let mut total = chord_sum_on_line_full(state, coords, g, false, c);
                    if total <= 2 * g.half_board {
                        propagate_strict_raw(
                            state,
                            coords,
                            neighbors,
                            h_lines,
                            h_near,
                            v_lines,
                            v_near,
                            g,
                            sc,
                            None,
                            true,
                            500,
                            coords.len() * 24,
                            true,
                        );
                        total = chord_sum_on_line_full(state, coords, g, false, c);
                    }
                    if total <= 2 * g.half_board {
                        propagate_strict_raw(
                            state,
                            coords,
                            neighbors,
                            h_lines,
                            h_near,
                            v_lines,
                            v_near,
                            g,
                            sc,
                            None,
                            true,
                            1,
                            coords.len() * 96,
                            false,
                        );
                        total = chord_sum_on_line_full(state, coords, g, false, c);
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
                    let mut total = chord_sum_on_line_full(state, coords, g, true, c);
                    if total <= 2 * g.half_board {
                        propagate_strict_raw(
                            state,
                            coords,
                            neighbors,
                            h_lines,
                            h_near,
                            v_lines,
                            v_near,
                            g,
                            sc,
                            None,
                            true,
                            500,
                            coords.len() * 24,
                            true,
                        );
                        total = chord_sum_on_line_full(state, coords, g, true, c);
                    }
                    if total <= 2 * g.half_board {
                        propagate_strict_raw(
                            state,
                            coords,
                            neighbors,
                            h_lines,
                            h_near,
                            v_lines,
                            v_near,
                            g,
                            sc,
                            None,
                            true,
                            1,
                            coords.len() * 96,
                            false,
                        );
                        total = chord_sum_on_line_full(state, coords, g, true, c);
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
                // Save right-branch snapshot into reusable pool slot (zero malloc/mmap!),
                // recurse on left in-place in `state`, then restore for right!
                let mut saved = if let Some(mut buf) = pool.pop() {
                    buf.copy_from(state);
                    buf
                } else {
                    state.clone()
                };

                apply_branch_independent(state, *sq, *kind, *thresh, true)?;
                let (l_leaves, l_depth) = replay(
                    left,
                    state,
                    pool,
                    coords,
                    neighbors,
                    h_lines,
                    h_near,
                    v_lines,
                    v_near,
                    g,
                    sc,
                    core_id,
                    depth + 1,
                    Some(*sq),
                )?;

                // Swap saved pre-branch state back into `state` and recycle the old buffer!
                std::mem::swap(state, &mut saved);
                pool.push(saved);

                apply_branch_independent(state, *sq, *kind, *thresh, false)?;
                let (r_leaves, r_depth) = replay(
                    right,
                    state,
                    pool,
                    coords,
                    neighbors,
                    h_lines,
                    h_near,
                    v_lines,
                    v_near,
                    g,
                    sc,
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
        &mut state_pool,
        &coords,
        &neighbors,
        &h_lines,
        &h_near,
        &v_lines,
        &v_near,
        g,
        &mut scratch,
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
    let t_b = Instant::now();
    let vgeom = VerifierGeom::build(angle_bins, unit, half_board, own_radius)?;
    let base_domains = BaseMarkDomains::build(all_marks, &vgeom)?;
    if prof_enabled() {
        eprintln!("[vprof] geom+base_domains: {:.2}s", t_b.elapsed().as_secs_f64());
    }
    let res = verify_core_independent(core, all_marks, &base_domains, &vgeom);
    dump_verify_prof("single_core");
    res
}

/// Independently verify a batch of Part 3 cores (e.g. from a stratified probe) in parallel with LPT scheduling.
pub fn verify_cores_batch(
    cores: &[CoreCert],
    all_marks: &[[i64; 2]],
    angle_bins: &AngleBinSpec,
    unit: i64,
    half_board: i64,
    own_radius: i64,
) -> Result<(usize, usize, f64), String> {
    let t0 = Instant::now();
    let vgeom = VerifierGeom::build(angle_bins, unit, half_board, own_radius)?;
    let base_domains = BaseMarkDomains::build(all_marks, &vgeom)?;

    // LPT scheduling: verify largest proof trees first to eliminate tail thread stragglers.
    let mut order: Vec<(usize, usize)> = cores
        .iter()
        .enumerate()
        .map(|(i, c)| (c.tree.count_leaves(), i))
        .collect();
    order.sort_unstable_by(|a, b| b.0.cmp(&a.0));

    let core_results: Vec<Result<(usize, usize), String>> = order
        .into_par_iter()
        .map(|(_, idx)| verify_core_independent(&cores[idx], all_marks, &base_domains, &vgeom))
        .collect();

    let mut total_leaves = 0usize;
    let mut max_depth = 0usize;
    for res in core_results {
        let (leaves, depth) = res?;
        total_leaves += leaves;
        max_depth = max_depth.max(depth);
    }
    dump_verify_prof("batch");
    Ok((total_leaves, max_depth, t0.elapsed().as_secs_f64()))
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

    // Part 3 (LPT parallel raw-ray verification)
    let (part3_leaves, part3_max_depth, part3_secs) = verify_cores_batch(
        &cert.part3.cores,
        &cert.marks,
        &cert.angle_bins,
        cert.unit,
        cert.half_board,
        cert.own_radius,
    )?;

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
