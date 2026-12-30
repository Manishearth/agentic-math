//! Exact `i128` fixed-point arithmetic (`SCALE = 2^40`) with sound floor/ceil rounding.
//!
//! Every function in this module uses purely integer arithmetic (zero floating-point operations)
//! and guarantees conservative rounding directions:
//! - `*_lo` values are always `<=` the exact real quantity (scaled by `SCALE`).
//! - `*_hi` values are always `>=` the exact real quantity (scaled by `SCALE`).

use num_bigint::BigInt;
use num_traits::ToPrimitive;

/// Fixed-point binary shift (`SCALE = 2^40`).
pub const SHIFT: u32 = 40;

/// Fixed-point denominator `2^40 = 1_099_511_627_776`.
pub const SCALE: i128 = 1i128 << SHIFT;

/// Unsigned fixed-point denominator `2^40`.
pub const SCALE_U128: u128 = 1u128 << SHIFT;

/// Exact mathematical floor division `floor(a / b)` for `b > 0`.
#[inline]
pub fn div_floor(a: i128, b: i128) -> i128 {
    debug_assert!(b > 0, "div_floor requires positive divisor");
    a.div_euclid(b)
}

/// Exact mathematical ceiling division `ceil(a / b)` for `b > 0`.
#[inline]
pub fn div_ceil(a: i128, b: i128) -> i128 {
    debug_assert!(b > 0, "div_ceil requires positive divisor");
    let q = a.div_euclid(b);
    let r = a.rem_euclid(b);
    if r == 0 {
        q
    } else {
        q + 1
    }
}

/// Exact integer floor square root `floor(sqrt(n))` using pure integer Newton iteration.
#[inline]
pub fn isqrt_floor(n: u128) -> u128 {
    if n <= 1 {
        return n;
    }
    let bits = 128 - n.leading_zeros();
    let mut x = 1u128 << bits.div_ceil(2);
    loop {
        let next = (x + n / x) >> 1;
        if next >= x {
            break;
        }
        x = next;
    }
    while x.checked_mul(x).map_or(true, |sq| sq > n) {
        x -= 1;
    }
    while (x + 1).checked_mul(x + 1).map_or(false, |sq| sq <= n) {
        x += 1;
    }
    x
}

/// Exact integer ceiling square root `ceil(sqrt(n))`.
#[inline]
pub fn isqrt_ceil(n: u128) -> u128 {
    let r = isqrt_floor(n);
    if r * r == n {
        r
    } else {
        r + 1
    }
}

/// Exact `(floor, ceil)` fixed-point bounds for a rational `num / den` (`den > 0`),
/// returning `(lo, hi)` such that `lo / SCALE <= num / den <= hi / SCALE`.
pub fn rational_to_fixed_bounds(num: i128, den: i128) -> (i128, i128) {
    assert!(den > 0, "denominator must be positive");
    if let Some(prod) = num.checked_mul(SCALE) {
        (div_floor(prod, den), div_ceil(prod, den))
    } else {
        let big_num = BigInt::from(num) * BigInt::from(SCALE);
        let big_den = BigInt::from(den);
        let q = &big_num / &big_den;
        let r = &big_num % &big_den;
        let (lo_big, hi_big) = if r == BigInt::from(0) {
            (q.clone(), q)
        } else if big_num < BigInt::from(0) {
            (q.clone() - 1, q)
        } else {
            (q.clone(), q + 1)
        };
        (
            lo_big.to_i128().expect("fixed-point value overflows i128"),
            hi_big.to_i128().expect("fixed-point value overflows i128"),
        )
    }
}

/// Exact `(r_lo, r_hi)` bounds for `r(t) = sqrt(1 + t^2)` at `t = t_s / SCALE` (`0 <= t_s <= SCALE`).
#[inline]
pub fn sqrt_one_plus_t2(t_s: i128) -> (i128, i128) {
    debug_assert!(t_s >= 0 && t_s <= SCALE);
    let t_u = t_s as u128;
    let rad = SCALE_U128 * SCALE_U128 + t_u * t_u;
    (isqrt_floor(rad) as i128, isqrt_ceil(rad) as i128)
}

/// Exact `(R_lo, R_hi)` bounds for `R(t) = (1 + t) / (2 * sqrt(1 + t^2))` at `t = t_s / SCALE`.
#[inline]
pub fn circumradius_bounds(t_s: i128) -> (i128, i128) {
    let (r_lo, r_hi) = sqrt_one_plus_t2(t_s);
    let num = (SCALE + t_s) * SCALE;
    let cap_lo = div_floor(num, 2 * r_hi);
    let cap_hi = div_ceil(num, 2 * r_lo);
    (cap_lo, cap_hi)
}

/// Exact lower bounds `(H0_lo, H1_lo)` for ray `(a, b)` half-widths at `t = t_s / SCALE`:
/// - `H0(t) = (a + b*t + |b - a*t|) / (2 * a * r(t))`
/// - `H1(t) = (b + a*t + |a - b*t|) / (2 * a * r(t))`
#[inline]
pub fn ray_half_width_lo(a: i128, b: i128, t_s: i128, r_hi: i128) -> (i128, i128) {
    debug_assert!(a > 0 && b > 0 && r_hi > 0);
    let num0 = (a * SCALE + b * t_s + (b * SCALE - a * t_s).abs()) * SCALE;
    let num1 = (b * SCALE + a * t_s + (a * SCALE - b * t_s).abs()) * SCALE;
    let den = 2 * a * r_hi;
    (div_floor(num0, den), div_floor(num1, den))
}

/// Compute a sound lower-bounding affine chord `(a_r, b_r)` for the concave function `R(t)`
/// on `[t0_s, t1_s]` (`0 <= t0_s < t1_s <= SCALE`):
/// for every `t in [t0, t1]`, `(a_r + b_r * t) / SCALE <= R(t)`.
pub fn circumradius_lower_chord(t0_s: i128, t1_s: i128) -> (i128, i128) {
    assert!(0 <= t0_s && t0_s < t1_s && t1_s <= SCALE);
    let (r0_lo, _) = circumradius_bounds(t0_s);
    let (r1_lo, _) = circumradius_bounds(t1_s);
    let dt = t1_s - t0_s;
    let b_r = div_floor((r1_lo - r0_lo) * SCALE, dt);
    // Guarantee `a_r + b_r * t0 <= r0_lo` and `a_r + b_r * t1 <= r1_lo`.
    let a_r_0 = r0_lo - div_ceil(b_r * t0_s, SCALE);
    let a_r_1 = r1_lo - div_ceil(b_r * t1_s, SCALE);
    (a_r_0.min(a_r_1), b_r)
}

/// Exact fixed-point multiplication `floor((a * b) / SCALE)`.
#[inline]
pub fn mul_floor(a_s: i128, b_s: i128) -> i128 {
    div_floor(a_s * b_s, SCALE)
}

/// Exact fixed-point multiplication `ceil((a * b) / SCALE)`.
#[inline]
pub fn mul_ceil(a_s: i128, b_s: i128) -> i128 {
    div_ceil(a_s * b_s, SCALE)
}

/// Sound upper bound on `(n_s * dt_s^2) / (4 * t0_s^3)` in units of `SCALE`,
/// where `n_s >= 0`, `dt_s >= 0`, `t0_s > 0` are all scaled by `SCALE`.
/// Uses chained ceiling divisions to avoid `i128` overflow.
pub fn steep_penalty_ceil(n_s: i128, dt_s: i128, t0_s: i128) -> i128 {
    if n_s <= 0 || dt_s == 0 {
        return 0;
    }
    debug_assert!(t0_s > 0 && dt_s > 0);
    // q1 >= (dt / t0) * SCALE
    let q1 = div_ceil(dt_s * SCALE, t0_s);
    // q2 >= (dt / t0)^2 * SCALE
    let q2 = if let Some(p) = q1.checked_mul(dt_s) {
        div_ceil(p, t0_s)
    } else {
        let big = (BigInt::from(q1) * BigInt::from(dt_s) + BigInt::from(t0_s - 1)) / BigInt::from(t0_s);
        big.to_i128().expect("steep penalty q2 overflow")
    };
    // pen >= (n * (dt/t0)^2) / (4 * t0) * SCALE
    if let Some(p) = n_s.checked_mul(q2) {
        div_ceil(p, 4 * t0_s)
    } else {
        let den = BigInt::from(4) * BigInt::from(t0_s);
        let big: BigInt = (BigInt::from(n_s) * BigInt::from(q2) + &den - 1u32) / &den;
        big.to_i128().expect("steep penalty overflow")
    }
}
