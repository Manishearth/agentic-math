use std::collections::HashMap;
use std::fs;
use std::path::Path;

use crate::cert::SymmetryElem;

/// Standard tick scale for n = 42, L = 69/10 = 6.90.
pub const N42_UNIT: i64 = 4_000_000;
pub const N42_HALF_BOARD: i64 = 13_800_000; // 2 * 13_800_000 / 4_000_000 = 69 / 10 = 6.90

/// Parse an exact rational (`"139/20"`) or exact decimal (`"6.955"`) side length `L`
/// into exact integer `half_board` ticks (`2 * half_board / unit == L`).
/// Zero floating-point rounding is used.
pub fn parse_side_to_half_ticks(s: &str, unit: i64) -> Result<i64, String> {
    let s = s.trim();
    if unit <= 0 {
        return Err(format!("unit must be > 0, got {unit}"));
    }
    let (num, den): (i128, i128) = if let Some((num_s, den_s)) = s.split_once('/') {
        let num: i128 = num_s
            .trim()
            .parse()
            .map_err(|_| format!("invalid numerator in side '{s}'"))?;
        let den: i128 = den_s
            .trim()
            .parse()
            .map_err(|_| format!("invalid denominator in side '{s}'"))?;
        (num, den)
    } else if let Some((int_s, frac_s)) = s.split_once('.') {
        if frac_s.is_empty() || !frac_s.chars().all(|c| c.is_ascii_digit()) {
            return Err(format!("invalid decimal side '{s}'"));
        }
        let ip: i128 = if int_s.is_empty() {
            0
        } else {
            int_s
                .parse()
                .map_err(|_| format!("invalid integer part in side '{s}'"))?
        };
        let fp: i128 = frac_s
            .parse()
            .map_err(|_| format!("invalid fractional part in side '{s}'"))?;
        let den = 10i128
            .checked_pow(frac_s.len() as u32)
            .ok_or_else(|| format!("too many decimal digits in side '{s}'"))?;
        (ip * den + fp, den)
    } else {
        let ip: i128 = s
            .parse()
            .map_err(|_| format!("invalid integer side '{s}'"))?;
        (ip, 1)
    };
    if num <= 0 || den <= 0 {
        return Err(format!("side '{s}' must be strictly positive"));
    }
    let exact_num = num * (unit as i128);
    let exact_den = 2 * den;
    if exact_num % exact_den != 0 {
        return Err(format!(
            "side '{s}' is not an exact multiple of 2/unit (unit={unit}); choose a larger --unit"
        ));
    }
    let half = exact_num / exact_den;
    i64::try_from(half).map_err(|_| format!("half_board overflow for side '{s}'"))
}

/// Build the 45-mark V4-symmetric 7-row (6-7-6-7-6-7-6) hexagonal grid for n = 42, L = 6.90.
///
/// Row counts from bottom to top: 6, 7, 6, 7, 6, 7, 6 (total = 45).
/// Exact V4 symmetry: preserved by id, fx: (x,y)->(-x,y), fy: (x,y)->(x,-y), r180: (x,y)->(-x,-y).
pub fn build_n42_marks(dx: i64, dy_rows: [i64; 3]) -> Vec<[i64; 2]> {
    assert!(dx > 0 && dx % 2 == 0, "dx must be a positive even integer");
    let half_dx = dx / 2;
    let ys = [
        -dy_rows[2],
        -dy_rows[1],
        -dy_rows[0],
        0,
        dy_rows[0],
        dy_rows[1],
        dy_rows[2],
    ];
    let mut marks = Vec::with_capacity(45);
    for (row_idx, &y) in ys.iter().enumerate() {
        if row_idx % 2 == 0 {
            // 6 marks: {±0.5, ±1.5, ±2.5} * dx
            for m in [-5, -3, -1, 1, 3, 5] {
                marks.push([m * half_dx, y]);
            }
        } else {
            // 7 marks: {0, ±1, ±2, ±3} * dx
            for m in -3..=3 {
                marks.push([m * dx, y]);
            }
        }
    }
    assert_eq!(marks.len(), 45);
    marks
}

/// Default V4-symmetric 45-mark grid parameters for n = 42, L = 6.90.
pub fn default_n42_marks() -> Vec<[i64; 2]> {
    // dx = 3_936_000 (0.984 U), dy = 3_413_333 (~0.8533 U, 3*dy = 10_240_000)
    build_n42_marks(3_936_000, [3_413_333, 6_826_667, 10_240_000])
}

/// Generalized centered staggered hexagonal mark builder (exact vertical symmetry when palindromic).
pub fn build_staggered_marks(
    half: i64,
    row_counts: &[usize],
    outer_y_margin: i64,
    dx_by_count: &[(usize, i64, i64)], // (count, dx, outer_pull_in)
) -> Vec<[i64; 2]> {
    let nrows = row_counts.len();
    assert!(nrows >= 2);
    let y_bot = -half + outer_y_margin;
    let y_top = half - outer_y_margin;
    let mut marks = Vec::new();
    for (r, &cnt) in row_counts.iter().enumerate() {
        let y = if nrows % 2 == 1 && r == nrows / 2 {
            0
        } else {
            let num = (y_bot as i128) * ((nrows - 1 - r) as i128) + (y_top as i128) * (r as i128);
            let den = (nrows - 1) as i128;
            if r * 2 < nrows - 1 {
                (num / den) as i64
            } else {
                let mir = nrows - 1 - r;
                let mir_num =
                    (y_bot as i128) * ((nrows - 1 - mir) as i128) + (y_top as i128) * (mir as i128);
                -((mir_num / den) as i64)
            }
        };
        let &(_, dx, outer_pull) = dx_by_count
            .iter()
            .find(|&&(c, _, _)| c == cnt)
            .expect("missing dx for row count");
        for j in 0..cnt {
            let mut x = (((2 * j as i64) - (cnt as i64 - 1)) * dx) / 2;
            if outer_pull != 0 {
                if j == 0 {
                    x += outer_pull;
                } else if j + 1 == cnt {
                    x -= outer_pull;
                }
            }
            marks.push([x, y]);
        }
    }
    marks.sort_by_key(|&[x, y]| (y, x));
    marks
}

/// Optimized 45-mark (6-7-6-7-6-7-6) V4-symmetric staggered layout for `n = 41, 42` (`L in [6.80, 6.999]`).
/// Matches `bnb/src/marks.rs::marks_45_for_side` for exact comparability on `L = 6.95, 6.955, 6.960+`.
pub fn marks_45_for_side(unit: i64, half: i64) -> Vec<[i64; 2]> {
    let l_ticks = 2 * half;
    let margin = if l_ticks <= (692 * unit) / 100 {
        (890 * unit) / 1000
    } else if l_ticks <= (696 * unit) / 100 {
        (900 * unit) / 1000
    } else if l_ticks <= (6985 * unit) / 1000 {
        (907 * unit) / 1000
    } else {
        (911 * unit) / 1000
    };
    let dx6 = (l_ticks / 7).min(unit - 100);
    let dx7 = dx6;
    let outer_pull = (dx7 / 20).min(half - 3 * dx7 - (51 * unit) / 100).max(0);
    build_staggered_marks(
        half,
        &[6, 7, 6, 7, 6, 7, 6],
        margin,
        &[(6, dx6, 0), (7, dx7, outer_pull)],
    )
}

/// Optimized 42-mark (7 staggered rows of 6, 180-deg rotational symmetry) layout for `n = 37, 39` (`L <= 6.68`).
pub fn marks_42_for_side(_unit: i64, half: i64) -> Vec<[i64; 2]> {
    let l_ticks = 2 * half;
    let margin = ((l_ticks as i128 * 135) / 1000) as i64; // ~0.884 at L=6.55, ~0.900 at L=6.67 (< 0.9142)
    let y_bot = -half + margin;
    let y_top = half - margin;
    let dx = ((l_ticks as i128 * 149) / 1000) as i64; // ~0.976 at L=6.55, ~0.994 at L=6.67 (< 1.0)
    let shift = ((l_ticks as i128 * 25) / 1000) as i64; // stagger 2*shift ~ 0.33
    let mut marks = Vec::with_capacity(42);
    for r in 0..7usize {
        let y = if r == 3 {
            0
        } else {
            ((y_bot as i128 * (6 - r) as i128 + y_top as i128 * r as i128) / 6) as i64
        };
        let row_shift = if r % 2 == 0 { -shift } else { shift };
        for j in 0..6usize {
            let x = (((2 * j as i64) - 5) * dx) / 2 + row_shift;
            marks.push([x, y]);
        }
    }
    marks.sort_by_key(|&[x, y]| (y, x));
    marks
}

/// Optimized 33-mark (5-6-5-6-5-6) staggered layout for `n = 28, 29, 30` (`L < 6.0`).
/// Matches `bnb/src/marks.rs::marks_33_for_side`.
pub fn marks_33_for_side(unit: i64, half: i64) -> Vec<[i64; 2]> {
    let _ = unit;
    let l_ticks = 2 * half;
    let margin = (l_ticks * 7) / 48; // 0.875 at L = 6
    let dx5 = l_ticks / 6;
    let dx6 = dx5;
    let mut marks = Vec::with_capacity(33);
    let y_bot = -half + margin;
    let y_top = half - margin;
    let row_counts = [5usize, 6, 5, 6, 5, 6];
    for (r, &cnt) in row_counts.iter().enumerate() {
        let y = (y_bot as i128 * (5 - r) as i128 + y_top as i128 * r as i128) / 5;
        let dx = if cnt == 5 { dx5 } else { dx6 };
        for j in 0..cnt {
            let x = (((2 * j as i64) - (cnt as i64 - 1)) * dx) / 2;
            marks.push([x, y as i64]);
        }
    }
    marks.sort_by_key(|&[x, y]| (y, x));
    marks
}

/// Optimized 30-mark (6 staggered rows of 5, 180-deg rotational symmetry) layout for `n = 26` (`L <= 5.62`).
/// Matches `bnb/src/marks.rs::marks_30_for_side`.
pub fn marks_30_for_side(unit: i64, half: i64) -> Vec<[i64; 2]> {
    let _ = unit;
    let l_ticks = 2 * half;
    let margin = ((l_ticks as i128 * 161) / 1000) as i64;
    let y_bot = -half + margin;
    let y_top = half - margin;
    let dx = ((l_ticks as i128 * 177) / 1000) as i64;
    let shift = ((l_ticks as i128 * 31) / 1000) as i64;
    let mut marks = Vec::with_capacity(30);
    for r in 0..6usize {
        let y = (y_bot as i128 * (5 - r) as i128 + y_top as i128 * r as i128) / 5;
        let row_shift = if r % 2 == 0 { -shift } else { shift };
        for j in 0..5usize {
            let x = (((2 * j as i64) - 4) * dx) / 2 + row_shift;
            marks.push([x, y as i64]);
        }
    }
    marks.sort_by_key(|&[x, y]| (y, x));
    marks
}

/// Select the built-in mark layout for supported `n` (`26, 28, 29, 30, 37, 39, 41, 42`).
pub fn default_marks_for_n(n: usize, unit: i64, half: i64) -> Result<Vec<[i64; 2]>, String> {
    match n {
        41 | 42 => Ok(marks_45_for_side(unit, half)),
        37 | 39 => {
            // Use 42-mark layout when L <= 6.68, else 45-mark layout (e.g., n=39 at L ~ 6.75).
            if 2 * half <= (668 * unit) / 100 {
                Ok(marks_42_for_side(unit, half))
            } else {
                Ok(marks_45_for_side(unit, half))
            }
        }
        28 | 29 | 30 => Ok(marks_33_for_side(unit, half)),
        26 => Ok(marks_30_for_side(unit, half)),
        _ => Err(format!(
            "no built-in mark template for n={n}; provide --marks-file"
        )),
    }
}

/// Load a custom mark set from a whitespace-separated text file (`x y` per line, `#` comments).
/// Integer values are interpreted as exact ticks; decimals/rationals are scaled by `unit`.
pub fn load_marks_file(path: &Path, unit: i64) -> Result<Vec<[i64; 2]>, String> {
    let txt = fs::read_to_string(path)
        .map_err(|e| format!("failed to read marks file {}: {e}", path.display()))?;
    let parse_coord = |tok: &str| -> Result<i64, String> {
        if let Ok(v) = tok.parse::<i64>() {
            return Ok(v);
        }
        if let Some((ns, ds)) = tok.split_once('/') {
            let n: i128 = ns
                .trim()
                .parse()
                .map_err(|_| format!("bad rational coord '{tok}'"))?;
            let d: i128 = ds
                .trim()
                .parse()
                .map_err(|_| format!("bad rational coord '{tok}'"))?;
            if d <= 0 {
                return Err(format!("non-positive denominator in '{tok}'"));
            }
            return Ok(((n * unit as i128) / d) as i64);
        }
        let f: f64 = tok
            .parse()
            .map_err(|_| format!("invalid mark coordinate '{tok}'"))?;
        Ok((f * unit as f64).round() as i64)
    };
    let mut marks = Vec::new();
    for line in txt.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() < 2 {
            return Err(format!("malformed mark line '{line}'"));
        }
        marks.push([parse_coord(parts[0])?, parse_coord(parts[1])?]);
    }
    if marks.is_empty() {
        return Err(format!("marks file {} is empty", path.display()));
    }
    marks.sort_by_key(|&[x, y]| (y, x));
    Ok(marks)
}

/// Apply one of the 8 elements of D4 to a 2D integer coordinate.
pub fn apply_d4(d4_id: u8, p: [i64; 2]) -> [i64; 2] {
    let [x, y] = p;
    match d4_id {
        0 => [x, y],   // id
        1 => [-y, x],  // r90
        2 => [-x, -y], // r180
        3 => [y, -x],  // r270
        4 => [-x, y],  // fx (reflect across y-axis)
        5 => [x, -y],  // fy (reflect across x-axis)
        6 => [y, x],   // fd1 (reflect across y = x)
        7 => [-y, -x], // fd2 (reflect across y = -x)
        _ => panic!("invalid d4_id {d4_id}"),
    }
}

pub fn d4_name(d4_id: u8) -> &'static str {
    match d4_id {
        0 => "id",
        1 => "r90",
        2 => "r180",
        3 => "r270",
        4 => "fx",
        5 => "fy",
        6 => "fd1",
        7 => "fd2",
        _ => panic!("invalid d4_id {d4_id}"),
    }
}

/// Discover the exact subgroup G <= D4 preserving the given mark set.
pub fn discover_symmetries(marks: &[[i64; 2]]) -> Vec<SymmetryElem> {
    let mut coord_to_idx: HashMap<[i64; 2], usize> = HashMap::with_capacity(marks.len());
    for (i, &m) in marks.iter().enumerate() {
        let prev = coord_to_idx.insert(m, i);
        assert!(prev.is_none(), "duplicate mark coordinate {:?}", m);
    }

    let mut syms = Vec::new();
    for d4_id in 0..8u8 {
        let mut perm = Vec::with_capacity(marks.len());
        let mut ok = true;
        for &m in marks {
            let img = apply_d4(d4_id, m);
            if let Some(&j) = coord_to_idx.get(&img) {
                perm.push(j);
            } else {
                ok = false;
                break;
            }
        }
        if ok {
            syms.push(SymmetryElem {
                name: d4_name(d4_id).to_string(),
                d4_id,
                perm,
            });
        }
    }
    syms
}

/// Apply a symmetry permutation to a 64-bit mark bitmask.
#[inline]
pub fn permute_mask(mask: u64, perm: &[usize]) -> u64 {
    let mut out = 0u64;
    let mut m = mask;
    while m != 0 {
        let i = m.trailing_zeros() as usize;
        m &= m - 1;
        out |= 1u64 << perm[i];
    }
    out
}

/// Canonical representative of a subset bitmask under a symmetry group (minimum bitmask).
#[inline]
pub fn canonical_mask(mask: u64, syms: &[SymmetryElem]) -> u64 {
    let mut best = mask;
    for s in syms {
        let img = permute_mask(mask, &s.perm);
        if img < best {
            best = img;
        }
    }
    best
}

/// Generate all k-subsets of `0..num_marks` in lexicographic order as u64 bitmasks.
pub fn all_k_subsets(num_marks: usize, k: usize) -> Vec<u64> {
    assert!(num_marks <= 64);
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(k);
    fn rec(start: usize, num_marks: usize, rem: usize, cur: &mut Vec<usize>, out: &mut Vec<u64>) {
        if rem == 0 {
            let mut mask = 0u64;
            for &i in cur.iter() {
                mask |= 1u64 << i;
            }
            out.push(mask);
            return;
        }
        if start + rem > num_marks {
            return;
        }
        for i in start..=(num_marks - rem) {
            cur.push(i);
            rec(i + 1, num_marks, rem - 1, cur, out);
            cur.pop();
        }
    }
    rec(0, num_marks, k, &mut cur, &mut out);
    out
}

/// Collapse all k-subsets of `0..num_marks` into canonical symmetry orbits.
/// Returns `(total_subsets, sorted_canonical_orbit_masks)`.
pub fn compute_canonical_orbits(
    num_marks: usize,
    k: usize,
    syms: &[SymmetryElem],
) -> (usize, Vec<u64>) {
    let all = all_k_subsets(num_marks, k);
    let total = all.len();
    let mut canons: Vec<u64> = all.into_iter().map(|m| canonical_mask(m, syms)).collect();
    canons.sort_unstable();
    canons.dedup();
    (total, canons)
}

/// Convert a sorted list of mark indices to a u64 bitmask.
pub fn indices_to_mask(indices: &[usize]) -> u64 {
    let mut m = 0u64;
    for &i in indices {
        assert!(i < 64);
        m |= 1u64 << i;
    }
    m
}

/// Convert a u64 bitmask to a sorted list of mark indices.
pub fn mask_to_indices(mut mask: u64) -> Vec<usize> {
    let mut out = Vec::with_capacity(mask.count_ones() as usize);
    while mask != 0 {
        let i = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        out.push(i);
    }
    out
}
