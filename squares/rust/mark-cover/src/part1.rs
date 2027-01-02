use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive};
use rayon::prelude::*;

use crate::cert::{CoverInterval, CoverSlice, Part1Cert};

#[inline]
pub fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

#[inline]
pub fn rat_i(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

/// Exact half-extent h(t) = (U/2) * (1 + 2t - t^2) / (1 + t^2).
pub fn half_extent(unit: i64, t: &BigRational) -> BigRational {
    let one = rat_i(1);
    let two = rat_i(2);
    let t2 = t * t;
    let num = &one + &two * t - &t2;
    let den = &one + &t2;
    (rat(unit, 2) * num) / den
}

/// Exact rotation-error scaling factor s(tau) = (1 + 2*tau - tau^2) / (1 + tau^2).
pub fn rot_error_scale(tau: &BigRational) -> BigRational {
    let one = rat_i(1);
    let two = rat_i(2);
    let tau2 = tau * tau;
    (&one + &two * tau - &tau2) / (&one + &tau2)
}

/// Exact Pythagorean (cos, sin) at Weierstrass parameter t.
pub fn pythagorean_cs(t: &BigRational) -> (BigRational, BigRational) {
    let one = rat_i(1);
    let two = rat_i(2);
    let t2 = t * t;
    let den = &one + &t2;
    let c = (&one - &t2) / &den;
    let s = (&two * t) / &den;
    (c, s)
}

/// Exact precomputed geometry for one angle interval [t0_num / qt, t1_num / qt].
pub struct IntervalGeom {
    pub t0: BigRational,
    pub t1: BigRational,
    pub tm: BigRational,
    pub cm: BigRational,
    pub sm: BigRational,
    pub tau_max: BigRational,
    pub center_bound: BigRational,
    pub r_eff: BigRational,
    pub u_max: BigRational,
    pub rot_marks: Vec<(BigRational, BigRational)>,
}

impl IntervalGeom {
    pub fn build(
        marks: &[[i64; 2]],
        unit: i64,
        half_board: i64,
        own_radius: i64,
        qt: i64,
        t0_num: i64,
        t1_num: i64,
    ) -> Result<Self, String> {
        if !(0 <= t0_num && t0_num < t1_num && t1_num <= qt) {
            return Err(format!("invalid interval [{t0_num}/{qt}, {t1_num}/{qt}]"));
        }
        let t0 = rat(t0_num, qt);
        let t1 = rat(t1_num, qt);
        let tm = (&t0 + &t1) / rat_i(2);
        let half_dt = (&t1 - &t0) / rat_i(2);
        let tau_max = &half_dt / (rat_i(1) + &t0 * &tm);
        if tau_max > rat(2, 5) {
            return Err(format!("tau_max = {tau_max} > 2/5"));
        }

        let (cm, sm) = pythagorean_cs(&tm);
        assert!(cm.is_positive() && sm.is_positive());

        let h0 = half_extent(unit, &t0);
        let h1 = half_extent(unit, &t1);
        let h_min = if h0 <= h1 { h0 } else { h1 };
        let center_bound = rat_i(half_board) - h_min;
        if !center_bound.is_positive() {
            return Err("center_bound <= 0".to_string());
        }

        let scale = rot_error_scale(&tau_max);
        let r_eff = rat_i(own_radius) / scale;
        let u_max = &center_bound * (&cm + &sm);

        let rot_marks = marks
            .iter()
            .map(|&[mx, my]| {
                let x = rat_i(mx);
                let y = rat_i(my);
                let u = &cm * &x + &sm * &y;
                let v = -&sm * &x + &cm * &y;
                (u, v)
            })
            .collect();

        Ok(Self {
            t0,
            t1,
            tm,
            cm,
            sm,
            tau_max,
            center_bound,
            r_eff,
            u_max,
            rot_marks,
        })
    }

    /// Exact conservative vertical bounds [V_lo, V_hi] of rotated board Q on strip u in [u_lo, u_hi].
    pub fn strip_v_bounds(
        &self,
        u_lo: &BigRational,
        u_hi: &BigRational,
    ) -> (BigRational, BigRational) {
        let a1 = (&self.cm * u_lo - &self.center_bound) / &self.sm;
        let a2 = (-&self.center_bound - &self.sm * u_hi) / &self.cm;
        let v_lo = if a1 >= a2 { a1 } else { a2 };

        let b1 = (&self.cm * u_hi + &self.center_bound) / &self.sm;
        let b2 = (&self.center_bound - &self.sm * u_lo) / &self.cm;
        let v_hi = if b1 <= b2 { b1 } else { b2 };

        (v_lo, v_hi)
    }
}

fn rat_floor_i64(r: &BigRational) -> i64 {
    r.floor()
        .to_integer()
        .to_i64()
        .expect("rational floor out of i64 range")
}

fn rat_ceil_i64(r: &BigRational) -> i64 {
    r.ceil()
        .to_integer()
        .to_i64()
        .expect("rational ceil out of i64 range")
}

/// Find a minimal ordered mark chain covering strip [u_lo, u_hi] (integer ticks), or None if impossible.
fn cover_single_strip(
    geom: &IntervalGeom,
    mark_u_spans: &[(i64, i64)],
    u_lo: i64,
    u_hi: i64,
) -> Option<Vec<usize>> {
    let ul = rat_i(u_lo);
    let uh = rat_i(u_hi);
    let (v_lo, v_hi) = geom.strip_v_bounds(&ul, &uh);
    if v_lo > v_hi {
        return None;
    }

    let mut active: Vec<usize> = (0..geom.rot_marks.len())
        .filter(|&i| mark_u_spans[i].0 <= u_lo && u_hi <= mark_u_spans[i].1)
        .collect();
    if active.is_empty() {
        return None;
    }
    active.sort_by(|&a, &b| geom.rot_marks[a].1.cmp(&geom.rot_marks[b].1));

    let mut chain = Vec::new();
    let mut cur = v_lo;
    if cur == v_hi {
        for &idx in &active {
            let v = &geom.rot_marks[idx].1;
            if v - &geom.r_eff <= cur && v + &geom.r_eff >= v_hi {
                chain.push(idx);
                return Some(chain);
            }
        }
        return None;
    }

    while cur < v_hi {
        let mut best_idx: Option<usize> = None;
        let mut best_top: Option<BigRational> = None;
        for &idx in &active {
            let v = &geom.rot_marks[idx].1;
            let bot = v - &geom.r_eff;
            if bot <= cur {
                let top = v + &geom.r_eff;
                if best_top.as_ref().map_or(true, |bt| &top > bt) {
                    best_top = Some(top);
                    best_idx = Some(idx);
                }
            } else {
                break;
            }
        }
        let idx = best_idx?;
        let top = best_top?;
        if top <= cur {
            return None;
        }
        chain.push(idx);
        cur = top;
    }
    Some(chain)
}

/// Try to cover strip [u_lo, u_hi], subdividing u adaptively if needed to handle trapezoid slope.
fn cover_strip_recursive(
    geom: &IntervalGeom,
    mark_u_spans: &[(i64, i64)],
    u_lo: i64,
    u_hi: i64,
    depth: u32,
    out: &mut Vec<CoverSlice>,
) -> bool {
    if let Some(marks) = cover_single_strip(geom, mark_u_spans, u_lo, u_hi) {
        out.push(CoverSlice { u_lo, u_hi, marks });
        return true;
    }
    if depth >= 10 || u_hi - u_lo <= 1 {
        return false;
    }
    let u_mid = u_lo + (u_hi - u_lo) / 2;
    cover_strip_recursive(geom, mark_u_spans, u_lo, u_mid, depth + 1, out)
        && cover_strip_recursive(geom, mark_u_spans, u_mid, u_hi, depth + 1, out)
}

/// Check if an explicit mark chain covers strip [u_lo, u_hi] in exact BigRational arithmetic.
pub fn verify_slice_exact(geom: &IntervalGeom, slice: &CoverSlice) -> Result<(), String> {
    if slice.u_lo >= slice.u_hi {
        return Err(format!(
            "slice has u_lo ({}) >= u_hi ({})",
            slice.u_lo, slice.u_hi
        ));
    }
    if slice.marks.is_empty() {
        return Err(format!(
            "slice [{}, {}] has empty mark chain",
            slice.u_lo, slice.u_hi
        ));
    }
    let ul = rat_i(slice.u_lo);
    let uh = rat_i(slice.u_hi);
    let (v_lo, v_hi) = geom.strip_v_bounds(&ul, &uh);

    for &idx in &slice.marks {
        if idx >= geom.rot_marks.len() {
            return Err(format!("invalid mark index {idx}"));
        }
        let u = &geom.rot_marks[idx].0;
        if u - &geom.r_eff > ul || u + &geom.r_eff < uh {
            return Err(format!(
                "mark {idx} does not horizontally cover strip [{}, {}]",
                slice.u_lo, slice.u_hi
            ));
        }
    }

    let first_v = &geom.rot_marks[slice.marks[0]].1;
    if first_v - &geom.r_eff > v_lo {
        return Err(format!(
            "first mark {} fails bottom coverage on strip [{}, {}]",
            slice.marks[0], slice.u_lo, slice.u_hi
        ));
    }
    let two_r = &geom.r_eff + &geom.r_eff;
    for w in slice.marks.windows(2) {
        let v_prev = &geom.rot_marks[w[0]].1;
        let v_next = &geom.rot_marks[w[1]].1;
        if v_next - v_prev > two_r {
            return Err(format!(
                "gap between marks {} and {} on strip [{}, {}]",
                w[0], w[1], slice.u_lo, slice.u_hi
            ));
        }
    }
    let last_v = &geom.rot_marks[*slice.marks.last().unwrap()].1;
    if last_v + &geom.r_eff < v_hi {
        return Err(format!(
            "last mark {} fails top coverage on strip [{}, {}]",
            slice.marks.last().unwrap(),
            slice.u_lo,
            slice.u_hi
        ));
    }
    Ok(())
}

/// Fast untrusted f64 hint to check whether an interval `[t0, t1]` is likely coverable at `own_radius`.
/// NEVER trusted for soundness — only used to find a candidate `own_radius` before exact BigRational proof!
fn fast_f64_interval_hint(
    marks_f: &[(f64, f64)],
    unit_f: f64,
    half_f: f64,
    rad_f: f64,
    t0: f64,
    t1: f64,
) -> bool {
    let tm = 0.5 * (t0 + t1);
    let tau = 0.5 * (t1 - t0) / (1.0 + t0 * tm);
    if tau > 0.4 {
        return false;
    }
    let scale = (1.0 + 2.0 * tau - tau * tau) / (1.0 + tau * tau);
    let r_eff = rad_f / scale - 1e-11;
    if r_eff <= 0.0 {
        return false;
    }
    let h_fn = |t: f64| 0.5 * unit_f * (1.0 + 2.0 * t - t * t) / (1.0 + t * t);
    let cb = half_f - h_fn(t0).min(h_fn(t1));
    if cb <= 0.0 {
        return true;
    }
    let den = 1.0 + tm * tm;
    let cm = (1.0 - tm * tm) / den;
    let sm = (2.0 * tm) / den;
    let u_max = cb * (cm + sm);
    let mut rot = Vec::with_capacity(marks_f.len());
    let mut events = Vec::with_capacity(2 * marks_f.len() + 6);
    events.push(-u_max);
    events.push(u_max);
    let kink = cb * (cm - sm);
    if kink > -u_max && kink < u_max {
        events.push(kink);
    }
    if -kink > -u_max && -kink < u_max {
        events.push(-kink);
    }
    for &(mx, my) in marks_f {
        let u = cm * mx + sm * my;
        let v = -sm * mx + cm * my;
        rot.push((u, v));
        let lo = u - r_eff;
        let hi = u + r_eff;
        if lo > -u_max && lo < u_max {
            events.push(lo);
        }
        if hi > -u_max && hi < u_max {
            events.push(hi);
        }
    }
    events.sort_by(|a, b| a.total_cmp(b));
    let mut act_v = Vec::with_capacity(marks_f.len());
    for w in events.windows(2) {
        let u_lo = w[0];
        let u_hi = w[1];
        if u_hi - u_lo < 1e-12 {
            continue;
        }
        // Check 2-piece midpoint refinement to mirror exact recursive trapezoid cover.
        let check_strip = |a: f64, b: f64, buf: &mut Vec<f64>| -> bool {
            let v_lo = ((cm * a - cb) / sm).max((-cb - sm * b) / cm);
            let v_hi = ((cm * b + cb) / sm).min((cb - sm * a) / cm);
            if v_lo > v_hi {
                return true;
            }
            buf.clear();
            for &(u, v) in &rot {
                if u - r_eff <= a + 1e-13 && u + r_eff >= b - 1e-13 {
                    buf.push(v);
                }
            }
            if buf.is_empty() {
                return false;
            }
            buf.sort_by(|x, y| x.total_cmp(y));
            let mut cur = v_lo;
            for &v in buf.iter() {
                if v - r_eff <= cur + 1e-13 {
                    let top = v + r_eff;
                    if top > cur {
                        cur = top;
                    }
                } else {
                    break;
                }
            }
            cur >= v_hi - 1e-13
        };
        if !check_strip(u_lo, u_hi, &mut act_v) {
            // Try subdividing into 4 sub-strips for sloped boundaries
            let mut ok_sub = true;
            for s in 0..4 {
                let a = u_lo + (u_hi - u_lo) * (s as f64) / 4.0;
                let b = u_lo + (u_hi - u_lo) * ((s + 1) as f64) / 4.0;
                if !check_strip(a, b, &mut act_v) {
                    ok_sub = false;
                    break;
                }
            }
            if !ok_sub {
                return false;
            }
        }
    }
    true
}

/// Attempt to prove coverage on a single angle interval [t0_num / qt, t1_num / qt].
pub fn prove_interval(
    marks: &[[i64; 2]],
    unit: i64,
    half_board: i64,
    own_radius: i64,
    qt: i64,
    t0_num: i64,
    t1_num: i64,
) -> Option<CoverInterval> {
    let geom =
        IntervalGeom::build(marks, unit, half_board, own_radius, qt, t0_num, t1_num).ok()?;

    let u_bound = rat_ceil_i64(&geom.u_max);
    let u_start = -u_bound;
    let u_end = u_bound;

    let mark_u_spans: Vec<(i64, i64)> = geom
        .rot_marks
        .iter()
        .map(|(u, _)| {
            (
                rat_ceil_i64(&(u - &geom.r_eff)),
                rat_floor_i64(&(u + &geom.r_eff)),
            )
        })
        .collect();

    let mut events: Vec<i64> = Vec::with_capacity(2 * marks.len() + 10);
    events.push(u_start);
    events.push(u_end);

    let kink = &geom.center_bound * (&geom.cm - &geom.sm);
    for k in [kink.clone(), -kink] {
        for p in [rat_floor_i64(&k), rat_ceil_i64(&k)] {
            if p > u_start && p < u_end {
                events.push(p);
            }
        }
    }
    for &(lo, hi) in &mark_u_spans {
        if lo < hi {
            if lo > u_start && lo < u_end {
                events.push(lo);
            }
            if hi > u_start && hi < u_end {
                events.push(hi);
            }
        }
    }
    events.sort_unstable();
    events.dedup();

    let mut raw_slices = Vec::with_capacity(events.len());
    for w in events.windows(2) {
        if !cover_strip_recursive(&geom, &mark_u_spans, w[0], w[1], 0, &mut raw_slices) {
            return None;
        }
    }

    let mut merged: Vec<CoverSlice> = Vec::with_capacity(raw_slices.len());
    for s in raw_slices {
        if let Some(prev) = merged.last_mut() {
            if let Some(chain) = cover_single_strip(&geom, &mark_u_spans, prev.u_lo, s.u_hi) {
                prev.u_hi = s.u_hi;
                prev.marks = chain;
                continue;
            }
        }
        merged.push(s);
    }

    Some(CoverInterval {
        t0_num,
        t1_num,
        slices: merged,
    })
}

/// Prove Part 1 over the full interval t in [0, 1] by parallel adaptive dyadic subdivision on `qt`.
/// `qt` must be a power of 2 >= 4 (e.g. 8192, 16384, 32768).
pub fn prove_part1(
    marks: &[[i64; 2]],
    unit: i64,
    half_board: i64,
    own_radius: i64,
    qt: i64,
) -> Result<Part1Cert, String> {
    assert!(qt >= 4 && (qt & (qt - 1)) == 0, "qt must be a power of 2 >= 4");
    let n_chunks: i64 = if qt >= 16 { 16 } else { 4 };
    let step = qt / n_chunks;
    let chunk_ranges: Vec<(i64, i64)> = (0..n_chunks)
        .map(|k| (k * step, (k + 1) * step))
        .collect();

    let chunk_results: Result<Vec<Vec<CoverInterval>>, String> = chunk_ranges
        .into_par_iter()
        .map(|(c0, c1)| {
            let mut local = Vec::new();
            let mut stack = vec![(c0, c1)];
            while let Some((t0, t1)) = stack.pop() {
                if let Some(iv) = prove_interval(marks, unit, half_board, own_radius, qt, t0, t1) {
                    local.push(iv);
                } else {
                    if t1 - t0 <= 1 {
                        return Err(format!(
                            "Part 1 failed to cover atomic interval [{t0}/{qt}, {t1}/{qt}] with own_radius={own_radius}"
                        ));
                    }
                    let tm = t0 + (t1 - t0) / 2;
                    stack.push((tm, t1));
                    stack.push((t0, tm));
                }
            }
            Ok(local)
        })
        .collect();

    let mut intervals: Vec<CoverInterval> = chunk_results?.into_iter().flatten().collect();
    intervals.sort_by_key(|iv| iv.t0_num);
    Ok(Part1Cert { qt, intervals })
}

/// Automatically find the tightest (smallest) valid `own_radius < unit/2` via untrusted f64 hint
/// binary search, then prove and verify Part 1 in 100% exact `BigRational` arithmetic.
pub fn find_own_radius_and_prove_part1(
    marks: &[[i64; 2]],
    unit: i64,
    half_board: i64,
    base_qt: i64,
) -> Result<(i64, Part1Cert), String> {
    let max_r = (unit - 1) / 2;
    let marks_f: Vec<(f64, f64)> = marks
        .iter()
        .map(|&[x, y]| (x as f64, y as f64))
        .collect();
    let unit_f = unit as f64;
    let half_f = half_board as f64;

    let hint_ok = |r: i64| -> bool {
        let rf = r as f64;
        let mut stack = Vec::with_capacity(64);
        for i in (0..16u64).rev() {
            stack.push((i, 4u32));
        }
        while let Some((num, shift)) = stack.pop() {
            let den = (1u64 << shift) as f64;
            if fast_f64_interval_hint(&marks_f, unit_f, half_f, rf, num as f64 / den, (num + 1) as f64 / den) {
                continue;
            }
            if shift >= 15 {
                return false;
            }
            stack.push((2 * num + 1, shift + 1));
            stack.push((2 * num, shift + 1));
        }
        true
    };

    let mut lo = (unit * 40) / 100;
    let mut hi = max_r;
    if !hint_ok(hi) {
        return Err(format!(
            "mark set does not appear to cover board half_board={half_board} even at R={max_r}"
        ));
    }
    while hi - lo > 400 {
        let mid = lo + (hi - lo) / 2;
        if hint_ok(mid) {
            hi = mid;
        } else {
            lo = mid;
        }
    }

    // Add a small cushion (+400 ticks = 1e-4 U) so exact BigRational partition stays compact.
    let mut candidate_rs = vec![
        (hi + 400).min(max_r),
        (hi + 1200).min(max_r),
        (hi + 2500).min(max_r),
        max_r,
    ];
    candidate_rs.dedup();

    let qt_levels = [base_qt.max(8192), (base_qt * 2).max(16384), 32768, 65536];
    let mut last_err = String::new();
    for &r in &candidate_rs {
        for &qt in &qt_levels {
            if qt < base_qt {
                continue;
            }
            match prove_part1(marks, unit, half_board, r, qt) {
                Ok(p1) => {
                    verify_part1(marks, unit, half_board, r, &p1)?;
                    return Ok((r, p1));
                }
                Err(e) => last_err = e,
            }
        }
    }
    Err(format!(
        "exact Part 1 cover failed up to R={max_r}: {last_err}"
    ))
}

/// Check if a given `own_radius` succeeds in Part 1 and return the certificate if so.
pub fn check_part1_radius(
    marks: &[[i64; 2]],
    unit: i64,
    half_board: i64,
    own_radius: i64,
    qt: i64,
) -> Result<Part1Cert, String> {
    if 2 * own_radius >= unit || own_radius <= 0 {
        return Err(format!(
            "own_radius {own_radius} must satisfy 0 < 2*R < {unit}"
        ));
    }
    prove_part1(marks, unit, half_board, own_radius, qt)
}

/// Verify an entire Part 1 certificate in exact BigRational arithmetic.
pub fn verify_part1(
    marks: &[[i64; 2]],
    unit: i64,
    half_board: i64,
    own_radius: i64,
    cert: &Part1Cert,
) -> Result<usize, String> {
    if own_radius <= 0 || 2 * own_radius >= unit {
        return Err(format!(
            "invalid own_radius {}: must satisfy 0 < 2*R < {}",
            own_radius, unit
        ));
    }
    if cert.qt <= 0 {
        return Err("part1 qt must be > 0".to_string());
    }
    if cert.intervals.is_empty() {
        return Err("part1 has no intervals".to_string());
    }

    let mut expected_t = 0i64;
    let mut total_slices = 0usize;
    for (iv_idx, iv) in cert.intervals.iter().enumerate() {
        if iv.t0_num != expected_t {
            return Err(format!(
                "interval {iv_idx} starts at {}, expected {expected_t}",
                iv.t0_num
            ));
        }
        if iv.t1_num <= iv.t0_num || iv.t1_num > cert.qt {
            return Err(format!(
                "interval {iv_idx} has invalid endpoints [{}, {}] with qt={}",
                iv.t0_num, iv.t1_num, cert.qt
            ));
        }
        expected_t = iv.t1_num;

        let geom = IntervalGeom::build(
            marks,
            unit,
            half_board,
            own_radius,
            cert.qt,
            iv.t0_num,
            iv.t1_num,
        )
        .map_err(|e| format!("interval {iv_idx}: {e}"))?;

        if iv.slices.is_empty() {
            return Err(format!("interval {iv_idx} has no slices"));
        }

        let first_lo = rat_i(iv.slices[0].u_lo);
        if first_lo > -&geom.u_max {
            return Err(format!(
                "interval {iv_idx} first slice u_lo={} > -u_max",
                iv.slices[0].u_lo
            ));
        }
        let mut prev_hi = iv.slices[0].u_lo;
        for (s_idx, s) in iv.slices.iter().enumerate() {
            if s.u_lo != prev_hi {
                return Err(format!(
                    "interval {iv_idx} slice {s_idx} discontinuity: u_lo={} != prev u_hi={prev_hi}",
                    s.u_lo
                ));
            }
            verify_slice_exact(&geom, s)
                .map_err(|e| format!("interval {iv_idx} slice {s_idx}: {e}"))?;
            prev_hi = s.u_hi;
            total_slices += 1;
        }
        let last_hi = rat_i(prev_hi);
        if last_hi < geom.u_max {
            return Err(format!(
                "interval {iv_idx} last slice u_hi={prev_hi} < +u_max"
            ));
        }
    }

    if expected_t != cert.qt {
        return Err(format!(
            "part1 intervals end at {expected_t}, expected {}",
            cert.qt
        ));
    }
    Ok(total_slices)
}
