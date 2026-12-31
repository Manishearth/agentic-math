use std::collections::HashMap;

use crate::cert::SymmetryElem;

/// Standard tick scale for n = 42, L = 69/10 = 6.90.
pub const N42_UNIT: i64 = 4_000_000;
pub const N42_HALF_BOARD: i64 = 13_800_000; // 2 * 13_800_000 / 4_000_000 = 69 / 10 = 6.90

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

/// Generate all k-subsets of `0..num_marks` in lexicographic order as sorted Vecs and u64 bitmasks.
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
