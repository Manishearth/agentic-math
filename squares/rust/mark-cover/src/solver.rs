use rayon::prelude::*;
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use crate::cert::{CoreCert, LeafReason, ProofNode};
use crate::geom::GeomTable;
use crate::marks::{canonical_mask, indices_to_mask, mask_to_indices, permute_mask};
use crate::poly::{is_strictly_tighter, Poly};
use crate::cert::SymmetryElem;

/// Precomputed per-mark initial domains after C1 (board + reach), C2 (own mark), C4 (global Voronoi),
/// plus cached full-set C3 domains and C3 neighbor masks for fast core initialization.
#[derive(Debug, Clone)]
pub struct PrecomputedMarks {
    pub marks: Vec<[i64; 2]>,
    pub live: Vec<u128>,
    pub polys: Vec<Vec<Poly>>, // [mark_idx][bin]
    /// Bitmask of marks `t != mi` that can ever be excluded by C3 for mark `mi`.
    pub c3_nbr_mask: Vec<u64>,
    /// Domains after applying C3 against ALL marks in `c3_nbr_mask[mi]`.
    pub c3_all_live: Vec<u128>,
    pub c3_all_polys: Vec<Vec<Poly>>,
}

impl PrecomputedMarks {
    /// Precompute C1 + C2 + C4 domains (and full-set C3 cache) for all marks in parallel.
    pub fn build(marks: &[[i64; 2]], geom: &GeomTable) -> Self {
        let m = marks.len();
        let k = geom.k;
        // Exact C3 collision radius: square owning m_i has d_2(p, m_i) <= R*sqrt(2);
        // mark m_j inside open square has d_2(p, m_j) < (U/2)*sqrt(2);
        // hence d_2(m_i, m_j)^2 < 2 * (R + U/2)^2.
        let c3_rad = (geom.own_radius + (geom.unit + 1) / 2) as i128;
        let c3_dist_sq = 2 * c3_rad * c3_rad;

        let mut c3_nbr_mask = vec![0u64; m];
        for i in 0..m {
            for j in 0..m {
                if i == j {
                    continue;
                }
                let dx = (marks[i][0] - marks[j][0]) as i128;
                let dy = (marks[i][1] - marks[j][1]) as i128;
                if dx * dx + dy * dy < c3_dist_sq {
                    c3_nbr_mask[i] |= 1u64 << j;
                }
            }
        }

        let results: Vec<(u128, Vec<Poly>, u128, Vec<Poly>)> = (0..m)
            .into_par_iter()
            .map(|mi| {
                let (l, p) = compute_mark_c1_c2_c4(mi, marks, geom);
                let mut l_c3 = l;
                let mut p_c3 = p.clone();
                apply_c3_for_mark(mi, marks, c3_nbr_mask[mi], geom, &mut l_c3, &mut p_c3);
                (l, p, l_c3, p_c3)
            })
            .collect();

        let mut live = Vec::with_capacity(m);
        let mut polys = Vec::with_capacity(m);
        let mut c3_all_live = Vec::with_capacity(m);
        let mut c3_all_polys = Vec::with_capacity(m);
        for (l, p, lc, pc) in results {
            live.push(l);
            polys.push(p);
            c3_all_live.push(lc);
            c3_all_polys.push(pc);
        }
        debug_assert_eq!(polys[0].len(), k);
        Self {
            marks: marks.to_vec(),
            live,
            polys,
            c3_nbr_mask,
            c3_all_live,
            c3_all_polys,
        }
    }
}

/// Apply C3 exclusion for a single mark `mi` against all marks in `nbr_mask`.
#[inline]
fn apply_c3_for_mark(
    mi: usize,
    all_marks: &[[i64; 2]],
    nbr_mask: u64,
    geom: &GeomTable,
    live: &mut u128,
    polys: &mut [Poly],
) {
    if nbr_mask == 0 || *live == 0 {
        return;
    }
    let [mx, my] = all_marks[mi];
    let mut m = *live;
    while m != 0 {
        let b = m.trailing_zeros() as usize;
        m &= m - 1;
        let rays = geom.incident_rays(b);
        let mut p = polys[b];
        let mut nm = nbr_mask;
        while nm != 0 {
            let t = nm.trailing_zeros() as usize;
            nm &= nm - 1;
            let dx = mx - all_marks[t][0];
            let dy = my - all_marks[t][1];
            let (bx0, bx1, by0, by1) = p.bbox();
            // Quick exact separation check: if ANY incident ray covers the entire bbox of p, skip!
            let mut already_sep = false;
            let mut hps = [(0i64, 0i64, 0i128); 8];
            for (idx, &j) in rays.iter().enumerate() {
                let rx = geom.ray_x[j];
                let ry = geom.ray_y[j];
                let d_dot = (dx as i128) * (rx as i128) + (dy as i128) * (ry as i128);
                let rhs = (geom.half_width[b][j] as i128) - d_dot;
                let min_v = (if rx >= 0 { bx0 } else { bx1 } as i128) * (rx as i128)
                    + (if ry >= 0 { by0 } else { by1 } as i128) * (ry as i128);
                if min_v >= rhs {
                    already_sep = true;
                    break;
                }
                hps[idx] = (rx, ry, rhs);
            }
            if already_sep {
                continue;
            }
            p = p.clip_union(&hps);
            if p.is_empty() {
                break;
            }
        }
        if p.is_empty() {
            *live &= !(1u128 << b);
            polys[b] = Poly::EMPTY;
        } else {
            polys[b] = p;
        }
    }
}

/// Exact C1 + C2 + C4 initialization for a single global mark `mi`.
pub fn compute_mark_c1_c2_c4(mi: usize, marks: &[[i64; 2]], geom: &GeomTable) -> (u128, Vec<Poly>) {
    let k = geom.k;
    let n_rays = 4 * k;
    let [mx, my] = marks[mi];
    let h = geom.half_board;
    let r = geom.own_radius as i128;
    let close_dist = 2 * geom.unit; // Any mark farther than 2*U cannot affect Voronoi within R < 0.5*U

    // Collect close neighbor marks for C4.
    let close_marks: Vec<[i64; 2]> = marks
        .iter()
        .enumerate()
        .filter(|&(j, &[jx, jy])| {
            j != mi && (mx - jx).abs() <= close_dist && (my - jy).abs() <= close_dist
        })
        .map(|(_, &pt)| pt)
        .collect();

    let mut live = 0u128;
    let mut polys = vec![Poly::EMPTY; k];

    for b in 0..k {
        // C1: Board wall box intersected with own-mark reach box.
        let lim = h - geom.wall_off[b];
        let reach = geom.own_reach[b];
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

        // C2: Own-mark within d_inf^theta <= R (4 quadrants, 2-endpoint cone union).
        for q in 0..4 {
            let j0 = b + q * k;
            let j1 = (b + 1 + q * k) % n_rays;
            let hp0 = (-geom.ray_x[j0], -geom.ray_y[j0], -r * (geom.ray_l[j0] as i128));
            let hp1 = (-geom.ray_x[j1], -geom.ray_y[j1], -r * (geom.ray_l[j1] as i128));
            p = p.clip_union(&[hp0, hp1]);
            if p.is_empty() {
                break;
            }
        }
        if p.is_empty() {
            continue;
        }

        // C4: Global Voronoi minimality against all close marks.
        for &[jx, jy] in &close_marks {
            let dx = (mx - jx) as i128;
            let dy = (my - jy) as i128;
            let mut quad_polys = Vec::with_capacity(4);
            for q in 0..4 {
                let j0 = b + q * k;
                let j1 = (b + 1 + q * k) % n_rays;
                let d_r0 = dx * (geom.ray_x[j0] as i128) + dy * (geom.ray_y[j0] as i128);
                let d_r1 = dx * (geom.ray_x[j1] as i128) + dy * (geom.ray_y[j1] as i128);
                // Condition (a): d · e >= 0 requires max(d · r0, d · r1) >= 0.
                if d_r0 < 0 && d_r1 < 0 {
                    continue;
                }
                let j0p = (j0 + k) % n_rays;
                let j1p = (j1 + k) % n_rays;

                let mut pq = p;
                // Condition (b): (2*delta + d) · r >= 0
                pq = pq.clip_union(&[
                    (2 * geom.ray_x[j0], 2 * geom.ray_y[j0], -d_r0),
                    (2 * geom.ray_x[j1], 2 * geom.ray_y[j1], -d_r1),
                ]);
                if pq.is_empty() {
                    continue;
                }
                // Condition (c): delta · (r - r_perp) + d · r >= 0
                pq = pq.clip_union(&[
                    (
                        geom.ray_x[j0] - geom.ray_x[j0p],
                        geom.ray_y[j0] - geom.ray_y[j0p],
                        -d_r0,
                    ),
                    (
                        geom.ray_x[j1] - geom.ray_x[j1p],
                        geom.ray_y[j1] - geom.ray_y[j1p],
                        -d_r1,
                    ),
                ]);
                if pq.is_empty() {
                    continue;
                }
                // Condition (d): delta · (r + r_perp) + d · r >= 0
                pq = pq.clip_union(&[
                    (
                        geom.ray_x[j0] + geom.ray_x[j0p],
                        geom.ray_y[j0] + geom.ray_y[j0p],
                        -d_r0,
                    ),
                    (
                        geom.ray_x[j1] + geom.ray_x[j1p],
                        geom.ray_y[j1] + geom.ray_y[j1p],
                        -d_r1,
                    ),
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

/// Deterministic canonical H and V line positions for forbidden-slab propagation and line-cut checks.
pub fn canonical_lines(core_coords: &[[i64; 2]], unit: i64, half_board: i64) -> (Vec<i64>, Vec<i64>) {
    let build_axis = |is_x: bool| -> Vec<i64> {
        let mut mark_vals: Vec<i64> = core_coords
            .iter()
            .map(|p| if is_x { p[0] } else { p[1] })
            .collect();
        mark_vals.sort_unstable();
        mark_vals.dedup();

        let mut lines = mark_vals.clone();
        for w in mark_vals.windows(2) {
            lines.push(w[0] + (w[1] - w[0]) / 2);
        }
        let step = unit / 4;
        if step > 0 {
            let max_k = (half_board - 1) / step;
            for k in -max_k..=max_k {
                lines.push(k * step);
            }
        }
        lines.sort_unstable();
        lines.dedup();
        lines
    };
    (build_axis(false), build_axis(true))
}

/// Static core problem context (shared across all nodes in a core's proof tree).
pub struct CoreContext<'a> {
    pub geom: &'a GeomTable,
    pub core_marks: Vec<usize>,
    pub occ_mask: u64,
    pub coords: Vec<[i64; 2]>,
    /// Close neighbor pairs within `core_marks`: `neighbors[s]` lists local indices `t != s`.
    pub neighbors: Vec<Vec<usize>>,
    /// Ordered anchor rays pointing roughly from `s1` to `s2` (dyadic hierarchical order).
    pub pair_anchor_order: Vec<Vec<Vec<usize>>>,
    /// Ordered coarse rays (stride 16 -> 32 anchors) for fast Phase A convergence.
    pub pair_coarse_order: Vec<Vec<Vec<usize>>>,
    /// Canonical horizontal lines (y = c) and vertical lines (x = c) for forbidden-slab propagation.
    pub h_lines: Vec<i64>,
    pub v_lines: Vec<i64>,
    /// Max possible outer half-extent over all endpoints: ceil(U*sqrt(2)/2).
    pub max_xout: i64,
}

impl<'a> CoreContext<'a> {
    pub fn new(core_marks: &[usize], marks: &[[i64; 2]], geom: &'a GeomTable) -> Self {
        let nc = core_marks.len();
        let occ_mask = indices_to_mask(core_marks);
        let coords: Vec<[i64; 2]> = core_marks.iter().map(|&mi| marks[mi]).collect();
        // Two unit squares owning m_i and m_j can only intersect if
        // d_E(m_i, m_j) <= (2*R + U) * sqrt(2) <=> dx^2 + dy^2 <= 2 * (2*R + U)^2.
        let reach_sum = (2 * geom.own_radius + geom.unit) as i128;
        let pair_dist_sq = 2 * reach_sum * reach_sum;
        let n_anc = geom.n_anchors;
        let n_coarse = geom.n_coarse;

        let mut neighbors = vec![Vec::new(); nc];
        let mut pair_anchor_order = vec![vec![Vec::new(); nc]; nc];
        let mut pair_coarse_order = vec![vec![Vec::new(); nc]; nc];
        let build_order = |n_dir: usize, rx: &[i64], ry: &[i64], rl: &[i64], dx: i64, dy: i64| -> Vec<usize> {
            let mut best_a = 0usize;
            let mut best_sc = f64::NEG_INFINITY;
            for a in 0..n_dir {
                let sc = ((dx as f64) * (rx[a] as f64) + (dy as f64) * (ry[a] as f64))
                    / (rl[a] as f64);
                if sc > best_sc {
                    best_sc = sc;
                    best_a = a;
                }
            }
            let mut order = Vec::with_capacity(n_dir);
            let mut seen = vec![false; n_dir];
            order.push(best_a);
            seen[best_a] = true;
            let half_semi = n_dir / 4;
            let mut step = (half_semi / 2).max(1);
            while step >= 1 {
                let mut off = step;
                while off <= half_semi {
                    for a in [(best_a + off) % n_dir, (best_a + n_dir - off) % n_dir] {
                        if !seen[a] {
                            seen[a] = true;
                            order.push(a);
                        }
                    }
                    off += step;
                }
                if step == 1 {
                    break;
                }
                step /= 2;
            }
            for off in (half_semi + 1)..=(n_dir / 2) {
                for a in [(best_a + off) % n_dir, (best_a + n_dir - off) % n_dir] {
                    if !seen[a] {
                        seen[a] = true;
                        order.push(a);
                    }
                }
            }
            debug_assert_eq!(order.len(), n_dir);
            order
        };
        for i in 0..nc {
            for j in 0..nc {
                if i == j {
                    continue;
                }
                let dx = coords[j][0] - coords[i][0];
                let dy = coords[j][1] - coords[i][1];
                let dist_sq = (dx as i128) * (dx as i128) + (dy as i128) * (dy as i128);
                if dist_sq <= pair_dist_sq {
                    neighbors[i].push(j);
                    pair_anchor_order[i][j] =
                        build_order(n_anc, &geom.anchor_rx, &geom.anchor_ry, &geom.anchor_rl, dx, dy);
                    pair_coarse_order[i][j] =
                        build_order(n_coarse, &geom.coarse_rx, &geom.coarse_ry, &geom.coarse_rl, dx, dy);
                }
            }
        }

        let (h_lines, v_lines) = canonical_lines(&coords, geom.unit, geom.half_board);
        let max_xout = geom.end_xout.iter().copied().max().unwrap_or(geom.unit);

        Self {
            geom,
            core_marks: core_marks.to_vec(),
            occ_mask,
            coords,
            neighbors,
            pair_anchor_order,
            pair_coarse_order,
            h_lines,
            v_lines,
            max_xout,
        }
    }
}

/// Mutable search state for all squares in a core (single flat allocation for fast cloning).
#[derive(Debug, Clone)]
pub struct DomainState {
    pub k: usize,
    pub live: Vec<u128>,
    pub polys: Vec<Poly>, // flat [local_sq * k + bin]
    /// Cached overall relative bbox [x0, x1, y0, y1] per local square.
    pub bboxes: Vec<[i32; 4]>,
    /// Bitmask of local squares whose cached `bboxes[s]` needs recomputation.
    pub bbox_dirty: u64,
}

impl DomainState {
    /// Initialize from precomputed C1+C2+C4 domains, using cached full-C3 whenever possible!
    pub fn from_precomputed(ctx: &CoreContext, pre: &PrecomputedMarks) -> Self {
        let nc = ctx.core_marks.len();
        let k = ctx.geom.k;
        let occ_mask = ctx.occ_mask;
        let mut live = Vec::with_capacity(nc);
        let mut polys = vec![Poly::EMPTY; nc * k];

        for (s, &mi) in ctx.core_marks.iter().enumerate() {
            let nbr_m = pre.c3_nbr_mask[mi];
            let dst = &mut polys[s * k..(s + 1) * k];
            if (nbr_m & !occ_mask) == 0 {
                // All C3 neighbors of `mi` are occupied in this core: reuse precomputed C3!
                live.push(pre.c3_all_live[mi]);
                dst.copy_from_slice(&pre.c3_all_polys[mi]);
            } else {
                let mut l = pre.live[mi];
                dst.copy_from_slice(&pre.polys[mi]);
                apply_c3_for_mark(mi, &pre.marks, nbr_m & occ_mask, ctx.geom, &mut l, dst);
                live.push(l);
            }
        }

        let mut state = Self {
            k,
            live,
            polys,
            bboxes: vec![[0; 4]; nc],
            bbox_dirty: if nc >= 64 { u64::MAX } else { (1u64 << nc) - 1 },
        };
        for s in 0..nc {
            state.refresh_bbox(s);
        }
        state
    }

    #[inline]
    pub fn poly(&self, s: usize, b: usize) -> Poly {
        self.polys[s * self.k + b]
    }

    #[inline]
    pub fn set_poly(&mut self, s: usize, b: usize, p: Poly) {
        self.polys[s * self.k + b] = p;
        self.bbox_dirty |= 1u64 << s;
    }

    #[inline]
    fn refresh_bbox(&mut self, s: usize) {
        let mut m = self.live[s];
        if m == 0 {
            self.bboxes[s] = [0, -1, 0, -1];
            self.bbox_dirty &= !(1u64 << s);
            return;
        }
        let base = s * self.k;
        let b0 = m.trailing_zeros() as usize;
        m &= m - 1;
        let (mut x0, mut x1, mut y0, mut y1) = self.polys[base + b0].bbox();
        while m != 0 {
            let b = m.trailing_zeros() as usize;
            m &= m - 1;
            let (bx0, bx1, by0, by1) = self.polys[base + b].bbox();
            if bx0 < x0 { x0 = bx0; }
            if bx1 > x1 { x1 = bx1; }
            if by0 < y0 { y0 = by0; }
            if by1 > y1 { y1 = by1; }
        }
        self.bboxes[s] = [x0, x1, y0, y1];
        self.bbox_dirty &= !(1u64 << s);
    }

    #[inline]
    pub fn get_bbox(&mut self, s: usize) -> Option<(i32, i32, i32, i32)> {
        if self.live[s] == 0 {
            return None;
        }
        if (self.bbox_dirty & (1u64 << s)) != 0 {
            self.refresh_bbox(s);
        }
        let [x0, x1, y0, y1] = self.bboxes[s];
        Some((x0, x1, y0, y1))
    }

    /// Overall relative bounding box (xmin, xmax, ymin, ymax) across all live bins of `s`.
    pub fn overall_rel_bbox(&self, s: usize) -> Option<(i32, i32, i32, i32)> {
        let mut m = self.live[s];
        if m == 0 {
            return None;
        }
        if (self.bbox_dirty & (1u64 << s)) == 0 {
            let [x0, x1, y0, y1] = self.bboxes[s];
            return Some((x0, x1, y0, y1));
        }
        let base = s * self.k;
        let b0 = m.trailing_zeros() as usize;
        m &= m - 1;
        let (mut x0, mut x1, mut y0, mut y1) = self.polys[base + b0].bbox();
        while m != 0 {
            let b = m.trailing_zeros() as usize;
            m &= m - 1;
            let (bx0, bx1, by0, by1) = self.polys[base + b].bbox();
            x0 = x0.min(bx0);
            x1 = x1.max(bx1);
            y0 = y0.min(by0);
            y1 = y1.max(by1);
        }
        Some((x0, x1, y0, y1))
    }

    /// Apply a branch half-space / bin restriction to local square `sq`.
    pub fn apply_branch(&mut self, sq: usize, kind: u8, thresh: i64, is_left: bool) {
        let base = sq * self.k;
        self.bbox_dirty |= 1u64 << sq;
        if kind == 0 {
            // Bin split: left keeps b < thresh, right keeps b >= thresh.
            let t = thresh.clamp(0, 128) as u32;
            let mask = if t == 0 {
                0u128
            } else if t >= 128 {
                u128::MAX
            } else {
                (1u128 << t) - 1
            };
            let keep = if is_left { mask } else { !mask };
            let dead = self.live[sq] & !keep;
            self.live[sq] &= keep;
            let mut dm = dead;
            while dm != 0 {
                let b = dm.trailing_zeros() as usize;
                dm &= dm - 1;
                self.polys[base + b] = Poly::EMPTY;
            }
            return;
        }

        // Spatial half-plane clip:
        // Left:  a*dx + b*dy <= thresh  <=>  (-a)*dx + (-b)*dy >= -thresh
        // Right: a*dx + b*dy >= thresh
        let (a, b_coef) = match kind {
            1 => (1i64, 0i64),
            2 => (0i64, 1i64),
            3 => (1i64, 1i64),
            4 => (1i64, -1i64),
            _ => panic!("invalid branch kind {kind}"),
        };
        let (ha, hb, hc) = if is_left {
            (-a, -b_coef, -(thresh as i128))
        } else {
            (a, b_coef, thresh as i128)
        };

        let mut m = self.live[sq];
        while m != 0 {
            let bin = m.trailing_zeros() as usize;
            m &= m - 1;
            let next = self.polys[base + bin].clip_halfplane(ha, hb, hc, true);
            if next.is_empty() {
                self.live[sq] &= !(1u128 << bin);
                self.polys[base + bin] = Poly::EMPTY;
            } else {
                self.polys[base + bin] = next;
            }
        }
    }

    /// Compute guaranteed chord lower bound of local square `s` on line `coord = c`.
    #[inline]
    pub fn square_chord_lb(&self, ctx: &CoreContext, s: usize, is_vertical: bool, c: i64) -> i64 {
        let m_coord = if is_vertical {
            ctx.coords[s][0]
        } else {
            ctx.coords[s][1]
        };
        let mut m = self.live[s];
        if m == 0 {
            return i64::MAX / 64;
        }
        // O(1) bbox quick-reject if overall bbox is far from line c!
        if (self.bbox_dirty & (1u64 << s)) == 0 {
            let [bx0, bx1, by0, by1] = self.bboxes[s];
            let (lo, hi) = if is_vertical {
                (m_coord + bx0 as i64, m_coord + bx1 as i64)
            } else {
                (m_coord + by0 as i64, m_coord + by1 as i64)
            };
            if (lo - c).abs().max((hi - c).abs()) >= ctx.max_xout {
                // Might still be non-zero only if the extreme coord belongs to a different bin
                // than the min-xout bin, OR if lo > c + max_xout or hi < c - max_xout (guaranteed 0!).
                if lo >= c + ctx.max_xout || hi <= c - ctx.max_xout {
                    return 0;
                }
            }
        }
        let base = s * self.k;
        let mut best_min = i64::MAX;
        while m != 0 {
            let b = m.trailing_zeros() as usize;
            m &= m - 1;
            let (x0, x1, y0, y1) = self.polys[base + b].bbox();
            let (lo, hi) = if is_vertical {
                (m_coord + x0 as i64, m_coord + x1 as i64)
            } else {
                (m_coord + y0 as i64, m_coord + y1 as i64)
            };
            let delta = (lo - c).abs().max((hi - c).abs());
            let lb = ctx.geom.chord_lb(b, delta);
            if lb < best_min {
                best_min = lb;
                if best_min == 0 {
                    return 0;
                }
            }
        }
        best_min
    }
}

/// Propagate SAT pairwise separation + canonical H/V chord line cuts & forbidden slabs to fixpoint.
/// Returns `Some(LeafReason)` if refuted, `None` if still potentially feasible.
pub fn propagate(ctx: &CoreContext, state: &mut DomainState) -> Option<LeafReason> {
    propagate_from(ctx, state, None)
}

/// Ultra-fast 100% sound coarse Phase A propagation using `n_coarse = 32` all-sector anchors
/// (~14 active anchors per pair), zero Stage 1A-2, and O(16) chunk `s_all_lb`.
/// Shrinks domains ~90% of the way to fixpoint ~4-5x faster before Exact Phase B polish!
fn propagate_coarse(
    ctx: &CoreContext,
    state: &mut DomainState,
    dirty_sq: Option<usize>,
    max_rounds: usize,
) -> (Option<LeafReason>, Vec<bool>, Vec<u128>) {
    let nc = ctx.core_marks.len();
    let geom = ctx.geom;
    let k = geom.k;
    let n_rays = 4 * k;
    let n_c = geom.n_coarse;
    let c_stride = geom.coarse_stride;
    let n_chunks = geom.n_chunks;
    let board_len = 2 * geom.half_board;
    let max_reach_plus_u = geom.unit + geom.own_reach.iter().copied().max().unwrap();
    let wc_flat = &geom.w_coarse_flat;
    let hw_flat = &geom.half_width_flat;

    let mut dirty = match dirty_sq {
        Some(sq) => {
            let mut d = vec![false; nc];
            d[sq] = true;
            d
        }
        None => vec![true; nc],
    };
    let mut touched_dirty = dirty.clone();
    let mut touched_bins = match dirty_sq {
        Some(sq) => {
            let mut b = vec![0u128; nc];
            b[sq] = state.live[sq];
            b
        }
        None => vec![u128::MAX; nc],
    };

    let mut s_inc = vec![i64::MAX; n_rays];
    let mut s_c = vec![i64::MAX; n_c];
    let mut s_all_lb_cache = vec![i64::MAX; n_rays];
    let mut active_c: Vec<(usize, i64, i64, i64)> = Vec::with_capacity(n_c);
    let mut pair_gen: u32 = 0;
    let mut pair_all_gen = vec![0u32; n_rays];
    let mut pair_all_base = vec![i64::MAX; n_rays];
    let mut chunk_bbox = [[0i32; 4]; 16];
    let mut chunk_active = [false; 16];

    for round in 0..max_rounds {
        let mut any_changed = false;
        let mut any_bin_died = false;
        let mut max_drop: i64 = 0;
        let mut next_dirty = vec![false; nc];

        for step_idx in 0..nc {
            let s1 = if round % 2 == 0 {
                step_idx
            } else {
                nc - 1 - step_idx
            };
            if !dirty[s1] {
                continue;
            }
            let l1 = state.live[s1];
            if l1 == 0 {
                return (Some(LeafReason::EmptyDomain { sq: s1 }), touched_dirty, touched_bins);
            }
            let base1 = s1 * k;
            let [mx1, my1] = ctx.coords[s1];
            let Some((s1_x0, s1_x1, s1_y0, s1_y1)) = state.get_bbox(s1) else {
                return (Some(LeafReason::EmptyDomain { sq: s1 }), touched_dirty, touched_bins);
            };
            let c1x = ((s1_x0 as i64) + (s1_x1 as i64)) / 2;
            let c1y = ((s1_y0 as i64) + (s1_y1 as i64)) / 2;

            for j in 0..n_rays {
                let b_a = j % k;
                let b_b = (b_a + k - 1) % k;
                let mut best = i64::MAX;
                if (l1 & (1u128 << b_a)) != 0 {
                    let v = state.polys[base1 + b_a].min_proj_i64(geom.ray_x[j], geom.ray_y[j])
                        + hw_flat[b_a * n_rays + j];
                    if v < best {
                        best = v;
                    }
                }
                if (l1 & (1u128 << b_b)) != 0 {
                    let v = state.polys[base1 + b_b].min_proj_i64(geom.ray_x[j], geom.ray_y[j])
                        + hw_flat[b_b * n_rays + j];
                    if v < best {
                        best = v;
                    }
                }
                s_inc[j] = best;
                s_all_lb_cache[j] = i64::MAX;
            }

            for m in 0..n_c {
                s_c[m] = s_inc[m * c_stride];
            }
            if c_stride > 1 {
                for m in 0..n_c {
                    let m_next = (m + 1) % n_c;
                    let ja = m * c_stride;
                    let jb = m_next * c_stride;
                    let mut any_int = false;
                    for off in 1..c_stride {
                        if s_inc[ja + off] != i64::MAX {
                            any_int = true;
                            break;
                        }
                    }
                    if !any_int {
                        continue;
                    }
                    let si_a = s_inc[ja];
                    let si_b = s_inc[jb];
                    let (sa, sb) = if si_a != i64::MAX && si_b != i64::MAX {
                        let sa0 = si_a as i128;
                        let sb0 = si_b as i128;
                        let mut max_du = 0i128;
                        for off in 1..c_stride {
                            let j = ja + off;
                            let si = s_inc[j];
                            if si == i64::MAX {
                                continue;
                            }
                            let exc = geom.c_cone_a[j].wrapping_mul(sa0)
                                + geom.c_cone_b[j].wrapping_mul(sb0)
                                - geom.c_cone_d[j].wrapping_mul(si as i128);
                            if exc > 0 {
                                let du = (exc + geom.c_cone_den[j] - 1) / geom.c_cone_den[j];
                                if du > max_du {
                                    max_du = du;
                                }
                            }
                        }
                        (
                            (sa0 - max_du.wrapping_mul(geom.coarse_rl[m] as i128)) as i64,
                            (sb0 - max_du.wrapping_mul(geom.coarse_rl[m_next] as i128)) as i64,
                        )
                    } else {
                        let mut best_a = i64::MAX;
                        let mut best_b = i64::MAX;
                        for off in 1..c_stride {
                            let j = ja + off;
                            let si = s_inc[j];
                            if si == i64::MAX {
                                continue;
                            }
                            let s_cent = (si - (c1x * geom.ray_x[j] + c1y * geom.ray_y[j])) as i128;
                            let va = s_cent
                                .wrapping_mul(geom.c_cone_num_a[j])
                                .div_euclid(geom.c_cone_den_a[j]) as i64;
                            let vb = s_cent
                                .wrapping_mul(geom.c_cone_num_b[j])
                                .div_euclid(geom.c_cone_den_b[j]) as i64;
                            if va < best_a {
                                best_a = va;
                            }
                            if vb < best_b {
                                best_b = vb;
                            }
                        }
                        (
                            best_a + (c1x * geom.coarse_rx[m] + c1y * geom.coarse_ry[m]),
                            best_b + (c1x * geom.coarse_rx[m_next] + c1y * geom.coarse_ry[m_next]),
                        )
                    };
                    if sa < s_c[m] {
                        s_c[m] = sa;
                    }
                    if sb < s_c[m_next] {
                        s_c[m_next] = sb;
                    }
                }
            }

            for c in 0..n_chunks {
                let mut cm = l1 & geom.chunk_masks[c];
                if cm == 0 {
                    chunk_active[c] = false;
                    continue;
                }
                chunk_active[c] = true;
                let b0 = cm.trailing_zeros() as usize;
                cm &= cm - 1;
                let (mut x0, mut x1, mut y0, mut y1) = state.polys[base1 + b0].bbox();
                while cm != 0 {
                    let b = cm.trailing_zeros() as usize;
                    cm &= cm - 1;
                    let (bx0, bx1, by0, by1) = state.polys[base1 + b].bbox();
                    if bx0 < x0 { x0 = bx0; }
                    if bx1 > x1 { x1 = bx1; }
                    if by0 < y0 { y0 = by0; }
                    if by1 > y1 { y1 = by1; }
                }
                chunk_bbox[c] = [x0, x1, y0, y1];
            }

            for &s2 in &ctx.neighbors[s1] {
                let l2 = state.live[s2];
                if l2 == 0 {
                    return (Some(LeafReason::EmptyDomain { sq: s2 }), touched_dirty, touched_bins);
                }
                let base2 = s2 * k;
                let [mx2, my2] = ctx.coords[s2];
                let dmx = mx2 - mx1;
                let dmy = my2 - my1;
                let Some((s2_x0, s2_x1, s2_y0, s2_y1)) = state.get_bbox(s2) else {
                    return (Some(LeafReason::EmptyDomain { sq: s2 }), touched_dirty, touched_bins);
                };

                active_c.clear();
                let mut pair_sep = false;
                for &a in &ctx.pair_coarse_order[s1][s2] {
                    let sa = s_c[a];
                    if sa == i64::MAX {
                        continue;
                    }
                    let rx = geom.coarse_rx[a];
                    let ry = geom.coarse_ry[a];
                    let base = sa - (dmx * rx + dmy * ry);
                    let min_p2 = (if rx >= 0 { s2_x0 } else { s2_x1 } as i64) * rx
                        + (if ry >= 0 { s2_y0 } else { s2_y1 } as i64) * ry;
                    if min_p2 >= geom.max_w_coarse[a] + base {
                        pair_sep = true;
                        break;
                    }
                    let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
                        + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                    if max_p2 >= geom.min_w_coarse[a] + base {
                        active_c.push((a, rx, ry, base));
                    }
                }
                if pair_sep {
                    continue;
                }

                pair_gen = pair_gen.wrapping_add(1);
                if pair_gen == 0 {
                    pair_all_gen.fill(0);
                    pair_gen = 1;
                }

                let mut m2 = l2;
                while m2 != 0 {
                    let b2 = m2.trailing_zeros() as usize;
                    m2 &= m2 - 1;
                    let poly2 = state.polys[base2 + b2];
                    let nv = poly2.len as usize;
                    let all_mask: u8 = ((1u16 << nv) - 1) as u8;
                    let wc_b2 = &wc_flat[b2 * n_c..(b2 + 1) * n_c];
                    let hw_b2 = &hw_flat[b2 * n_rays..(b2 + 1) * n_rays];

                    let mut vx = [poly2.verts[0][0] as i64; 8];
                    let mut vy = [poly2.verts[0][1] as i64; 8];
                    for i in 1..nv {
                        vx[i] = poly2.verts[i][0] as i64;
                        vy[i] = poly2.verts[i][1] as i64;
                    }

                    // Coarse Stage 1A: only ~14 anchors!
                    let mut anchor_cov = [0u8; 32];
                    let mut cov_all = 0u8;
                    if nv <= 4 {
                        let (vx0, vx1, vx2, vx3) = (vx[0], vx[1], vx[2], vx[3]);
                        let (vy0, vy1, vy2, vy3) = (vy[0], vy[1], vy[2], vy[3]);
                        for (ai, &(a, rx, ry, base)) in active_c.iter().enumerate() {
                            let thresh = wc_b2[a] + base;
                            let cmask = (((vx0 * rx + vy0 * ry >= thresh) as u8)
                                | (((vx1 * rx + vy1 * ry >= thresh) as u8) << 1)
                                | (((vx2 * rx + vy2 * ry >= thresh) as u8) << 2)
                                | (((vx3 * rx + vy3 * ry >= thresh) as u8) << 3))
                                & all_mask;
                            anchor_cov[ai] = cmask;
                            cov_all |= cmask;
                            if cov_all == all_mask {
                                break;
                            }
                        }
                    } else {
                        let (vx0, vx1, vx2, vx3) = (vx[0], vx[1], vx[2], vx[3]);
                        let (vx4, vx5, vx6, vx7) = (vx[4], vx[5], vx[6], vx[7]);
                        let (vy0, vy1, vy2, vy3) = (vy[0], vy[1], vy[2], vy[3]);
                        let (vy4, vy5, vy6, vy7) = (vy[4], vy[5], vy[6], vy[7]);
                        for (ai, &(a, rx, ry, base)) in active_c.iter().enumerate() {
                            let thresh = wc_b2[a] + base;
                            let cmask = (((vx0 * rx + vy0 * ry >= thresh) as u8)
                                | (((vx1 * rx + vy1 * ry >= thresh) as u8) << 1)
                                | (((vx2 * rx + vy2 * ry >= thresh) as u8) << 2)
                                | (((vx3 * rx + vy3 * ry >= thresh) as u8) << 3)
                                | (((vx4 * rx + vy4 * ry >= thresh) as u8) << 4)
                                | (((vx5 * rx + vy5 * ry >= thresh) as u8) << 5)
                                | (((vx6 * rx + vy6 * ry >= thresh) as u8) << 6)
                                | (((vx7 * rx + vy7 * ry >= thresh) as u8) << 7))
                                & all_mask;
                            anchor_cov[ai] = cmask;
                            cov_all |= cmask;
                            if cov_all == all_mask {
                                break;
                            }
                        }
                    }
                    if cov_all == all_mask {
                        continue;
                    }
                    let mut uncovered = all_mask & !cov_all;

                    // Coarse Stage 1B: O(16) sound chunk lower bound on s_all[j] (zero bin scans!).
                    let inc2 = geom.incident_rays(b2);
                    let mut inc2_thresh = [i64::MAX; 8];
                    for (idx, &j) in inc2.iter().enumerate() {
                        let base = if pair_all_gen[j] == pair_gen {
                            pair_all_base[j]
                        } else {
                            pair_all_gen[j] = pair_gen;
                            let rx = geom.ray_x[j];
                            let ry = geom.ray_y[j];
                            let dm_dot = dmx * rx + dmy * ry;
                            let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
                                + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                            let min_p1 = (if rx >= 0 { s1_x0 } else { s1_x1 } as i64) * rx
                                + (if ry >= 0 { s1_y0 } else { s1_y1 } as i64) * ry;
                            let bval = if dm_dot + max_p2 - min_p1 < 2 * geom.min_half_width[j] {
                                i64::MAX
                            } else {
                                let mut sa = s_all_lb_cache[j];
                                if sa == i64::MAX {
                                    let mut lb = s_inc[j];
                                    for c in 0..n_chunks {
                                        if !chunk_active[c] {
                                            continue;
                                        }
                                        let [cx0, cx1, cy0, cy1] = chunk_bbox[c];
                                        let mp = (if rx >= 0 { cx0 } else { cx1 } as i64) * rx
                                            + (if ry >= 0 { cy0 } else { cy1 } as i64) * ry;
                                        let v = mp + geom.chunk_min_w[c][j];
                                        if v < lb {
                                            lb = v;
                                        }
                                    }
                                    sa = lb;
                                    s_all_lb_cache[j] = sa;
                                }
                                let b = sa - dm_dot;
                                if max_p2 >= geom.min_half_width[j] + b {
                                    b
                                } else {
                                    i64::MAX
                                }
                            };
                            pair_all_base[j] = bval;
                            bval
                        };
                        if base == i64::MAX {
                            continue;
                        }
                        let rx = geom.ray_x[j];
                        let ry = geom.ray_y[j];
                        let thresh = hw_b2[j] + base;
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
                        state.polys[base2 + b2] = Poly::EMPTY;
                        state.bbox_dirty |= 1u64 << s2;
                        any_changed = true;
                        any_bin_died = true;
                        next_dirty[s2] = true;
                        touched_dirty[s2] = true;
                        touched_bins[s2] |= 1u128 << b2;
                        if state.live[s2] == 0 {
                            return (
                                Some(LeafReason::EmptyDomain { sq: s2 }),
                                touched_dirty,
                                touched_bins,
                            );
                        }
                        continue;
                    }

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
                        for (ai, &(a, rx, ry, base)) in active_c.iter().enumerate() {
                            let cm = anchor_cov[ai];
                            if (cm & trans_in_mask) == 0 {
                                continue;
                            }
                            let thresh = wc_b2[a] + base;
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
                                        || (v_in as u128).wrapping_mul(best_den[ti] as u128)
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
                            let rx = geom.ray_x[j];
                            let ry = geom.ray_y[j];
                            for ti in 0..n_trans {
                                let (vi, vj) = trans_edges[ti];
                                let v_in = vx[vi] * rx + vy[vi] * ry - thresh;
                                if v_in > 0 {
                                    let v_out = vx[vj] * rx + vy[vj] * ry - thresh;
                                    let den = v_in - v_out;
                                    if best_den[ti] == 0
                                        || (v_in as u128).wrapping_mul(best_den[ti] as u128)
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
                            let den = best_den[ti];
                            if den > 0 {
                                let rem = den - best_num[ti];
                                let (vi, vj) = trans_edges[ti];
                                let md = (vx[vj] - vx[vi]).abs().max((vy[vj] - vy[vi]).abs());
                                if (rem as u128).wrapping_mul(md as u128) < (den as u128) {
                                    reemitted |= 1u8 << vj;
                                }
                            }
                        }
                        if reemitted == all_mask {
                            continue;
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
                        state.polys[base2 + b2] = Poly::EMPTY;
                        state.bbox_dirty |= 1u64 << s2;
                        any_changed = true;
                        any_bin_died = true;
                        next_dirty[s2] = true;
                        touched_dirty[s2] = true;
                        touched_bins[s2] |= 1u128 << b2;
                        if state.live[s2] == 0 {
                            return (
                                Some(LeafReason::EmptyDomain { sq: s2 }),
                                touched_dirty,
                                touched_bins,
                            );
                        }
                    } else if next != poly2 {
                        let drop = poly2.bbox_perim() - next.bbox_perim();
                        state.polys[base2 + b2] = next;
                        state.bbox_dirty |= 1u64 << s2;
                        touched_bins[s2] |= 1u128 << b2;
                        if drop > max_drop {
                            max_drop = drop;
                        }
                        if drop >= 20_000 {
                            any_changed = true;
                            next_dirty[s2] = true;
                            touched_dirty[s2] = true;
                        }
                    }
                }
            }
        }

        if state.bbox_dirty != 0 {
            let mut bm = state.bbox_dirty;
            while bm != 0 {
                let s = bm.trailing_zeros() as usize;
                bm &= bm - 1;
                state.refresh_bbox(s);
            }
        }

        // Quick line-cut & forbidden-slab pass inside coarse Phase A!
        for &(is_vertical, lines) in &[(false, &ctx.h_lines), (true, &ctx.v_lines)] {
            for &c in lines {
                let mut total: i64 = 0;
                for s in 0..nc {
                    let m_coord = if is_vertical { ctx.coords[s][0] } else { ctx.coords[s][1] };
                    if (m_coord - c).abs() > max_reach_plus_u {
                        continue;
                    }
                    total += state.square_chord_lb(ctx, s, is_vertical, c);
                }
                if total > board_len {
                    return (
                        Some(if is_vertical {
                            LeafReason::LineCutV { c }
                        } else {
                            LeafReason::LineCutH { c }
                        }),
                        touched_dirty,
                        touched_bins,
                    );
                }
            }
        }

        if !any_changed || (!any_bin_died && max_drop < 100_000) {
            break;
        }
        dirty = next_dirty;
    }

    (None, touched_dirty, touched_bins)
}

/// Propagation precision tier:
/// - `Fast` (0): fast sweep (`min_drop=6000, zeno=7/14000, smooth_du=5000`) — closes ~80% at ~5 orb/s!
/// - `Tight` (1): dip-exact (`min_drop=2000, zeno=14/4000, smooth_du=1500`) — closes ~99.5% fast!
/// - `Exact` (2): full 512-ray exact convergence (`min_drop=1, zeno=48/1, smooth_du=0`) — closes the final 0.5%!
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PropTier {
    Fast,
    Tight,
    Exact,
}

pub fn propagate_from(
    ctx: &CoreContext,
    state: &mut DomainState,
    dirty_sq: Option<usize>,
) -> Option<LeafReason> {
    propagate_from_tier(ctx, state, dirty_sq, PropTier::Fast)
}

pub fn propagate_from_mode(
    ctx: &CoreContext,
    state: &mut DomainState,
    dirty_sq: Option<usize>,
    tight: bool,
) -> Option<LeafReason> {
    propagate_from_tier(
        ctx,
        state,
        dirty_sq,
        if tight { PropTier::Tight } else { PropTier::Fast },
    )
}

pub fn propagate_from_tier(
    ctx: &CoreContext,
    state: &mut DomainState,
    dirty_sq: Option<usize>,
    tier: PropTier,
) -> Option<LeafReason> {
    let nc = ctx.core_marks.len();
    let geom = ctx.geom;
    let anc_stride = geom.anchor_stride;

    // Check immediate empty domains.
    for s in 0..nc {
        if state.live[s] == 0 {
            return Some(LeafReason::EmptyDomain { sq: s });
        }
    }

    // Two-phase coarse-to-fine on fresh root ONLY (child domains are already tight).
    let (dirty, prev_changed_bins) = if dirty_sq.is_none()
        && nc > 8
        && geom.coarse_stride > anc_stride
    {
        let (leaf_opt, _, _) = propagate_coarse(ctx, state, None, 5);
        if leaf_opt.is_some() {
            return leaf_opt;
        }
        (vec![true; nc], vec![u128::MAX; nc])
    } else {
        let d = match dirty_sq {
            Some(sq) => {
                let mut d = vec![false; nc];
                d[sq] = true;
                d
            }
            None => vec![true; nc],
        };
        let b = match dirty_sq {
            Some(sq) => {
                let mut b = vec![0u128; nc];
                b[sq] = state.live[sq];
                b
            }
            None => vec![u128::MAX; nc],
        };
        (d, b)
    };

    let (leaf, _, _, _) = propagate_exact_rounds(
        ctx,
        state,
        dirty,
        prev_changed_bins,
        dirty_sq.is_some(),
        0,
        48,
        true,
        tier,
    );
    leaf
}

/// Run up to `max_rounds` of exact stride-4 SAT + chord-sum propagation starting from
/// `(dirty, prev_changed_bins)`. Returns `(leaf_opt, next_dirty, next_changed_bins, converged)`
/// so 2-round lookahead probes in `choose_branch` can resume seamlessly with zero duplicate work!
fn propagate_exact_rounds(
    ctx: &CoreContext,
    state: &mut DomainState,
    mut dirty: Vec<bool>,
    mut prev_changed_bins: Vec<u128>,
    is_incremental: bool,
    start_round: usize,
    max_rounds: usize,
    run_extra_lines: bool,
    tier: PropTier,
) -> (Option<LeafReason>, Vec<bool>, Vec<u128>, bool) {
    let nc = ctx.core_marks.len();
    let geom = ctx.geom;
    let k = geom.k;
    let n_rays = 4 * k;
    let n_anc = geom.n_anchors;
    let anc_stride = geom.anchor_stride;
    let n_chunks = geom.n_chunks;
    let board_len = 2 * geom.half_board;
    let max_reach_plus_u = geom.unit + geom.own_reach.iter().copied().max().unwrap();

    for s in 0..nc {
        if state.live[s] == 0 {
            return (Some(LeafReason::EmptyDomain { sq: s }), dirty, prev_changed_bins, true);
        }
    }

    // Pre-allocated scratch buffers (pure i64/i32, zero inner-loop allocations!).
    let mut s_inc = vec![i64::MAX; n_rays];
    let mut s_env = vec![i64::MAX; n_anc];
    let mut s_all_anc = vec![i64::MAX; n_anc];
    let mut s_all_cache = vec![i64::MAX; n_rays];
    // Inline (anchor_idx, rx, ry, base) for zero-indirection Stage 1A-1 / Stage 2 loops.
    let mut active_anchors: Vec<(usize, i64, i64, i64)> = Vec::with_capacity(n_anc);
    let mut dip_sectors: Vec<usize> = Vec::with_capacity(n_anc);
    let mut pair_dip_rays: Vec<(usize, i64, i64, i64)> = Vec::with_capacity(n_rays);
    let mut sector_active = vec![false; n_anc];
    // Stamp-cached per-pair ray bases (zero `fill` cost between pairs!).
    let mut pair_gen: u32 = 0;
    let mut pair_inc_gen = vec![0u32; n_rays];
    let mut pair_inc_base = vec![i64::MAX; n_rays];
    let mut pair_all_gen = vec![0u32; n_rays];
    let mut pair_all_base = vec![i64::MAX; n_rays];
    let mut chunk_bbox = [[0i32; 4]; 16];
    let mut chunk_active = [false; 16];
    let sectors_per_quad = k / anc_stride;
    let hw_flat = &geom.half_width_flat;
    let we_flat = &geom.w_env_flat;
    let (min_drop_dirty, zeno_round, zeno_drop): (i64, usize, i64) = if nc <= 8 {
        (1_000, 48, 1)
    } else {
        match tier {
            PropTier::Fast => (6_000, 7, 14_000),
            PropTier::Tight => (2_000, 14, 4_000),
            PropTier::Exact => (1, 48, 1),
        }
    };
    let _ = (is_incremental, &prev_changed_bins);
    let mut converged = false;

    for round in start_round..(start_round + max_rounds) {
        let mut any_changed = false;
        let mut any_bin_died = false;
        let mut max_drop: i64 = 0;
        let mut next_dirty = vec![false; nc];
        let mut next_changed_bins = vec![0u128; nc];

        // --- 1. Pairwise SAT propagation (symmetric Gauss-Seidel + positive-cone envelope) ---
        for step_idx in 0..nc {
            let s1 = if round % 2 == 0 {
                step_idx
            } else {
                nc - 1 - step_idx
            };
            if !dirty[s1] {
                continue;
            }
            let l1 = state.live[s1];
            if l1 == 0 {
                return (Some(LeafReason::EmptyDomain { sq: s1 }), next_dirty, next_changed_bins, true);
            }
            let base1 = s1 * k;
            let [mx1, my1] = ctx.coords[s1];

            let Some((s1_x0, s1_x1, s1_y0, s1_y1)) = state.get_bbox(s1) else {
                return (Some(LeafReason::EmptyDomain { sq: s1 }), next_dirty, next_changed_bins, true);
            };
            let c1x = ((s1_x0 as i64) + (s1_x1 as i64)) / 2;
            let c1y = ((s1_y0 as i64) + (s1_y1 as i64)) / 2;

            // Compute exact s_inc[j] for sender s1 across all 4K rays in i64.
            for j in 0..n_rays {
                let b_a = j % k;
                let b_b = (b_a + k - 1) % k;
                let mut best = i64::MAX;
                if (l1 & (1u128 << b_a)) != 0 {
                    let v = state.polys[base1 + b_a].min_proj_i64(geom.ray_x[j], geom.ray_y[j])
                        + geom.half_width[b_a][j];
                    if v < best {
                        best = v;
                    }
                }
                if (l1 & (1u128 << b_b)) != 0 {
                    let v = state.polys[base1 + b_b].min_proj_i64(geom.ray_x[j], geom.ray_y[j])
                        + geom.half_width[b_b][j];
                    if v < best {
                        best = v;
                    }
                }
                s_inc[j] = best;
                s_all_cache[j] = i64::MAX;
            }

            // Build near-exact positive-cone envelope s_env[0..n_anc]:
            // only absorb smooth sectors (max_du <= 200 ticks = 0.00005 U);
            // keep sharp bin-to-bin dips / dead-bin sectors exact via `dip_sectors`!
            for a in 0..n_anc {
                s_env[a] = s_inc[a * anc_stride];
                s_all_anc[a] = i64::MAX;
            }
            dip_sectors.clear();
            if anc_stride > 1 {
                // Absorb smooth sectors while keeping sharp bin-to-bin dips / dead bins exact!
                let max_smooth_du: i128 = match tier {
                    PropTier::Fast => 5_000,
                    PropTier::Tight => 1_500,
                    PropTier::Exact => -1, // 100% raw exact 512 rays (zero cone loss!)
                };
                for m in 0..n_anc {
                    let m_next = (m + 1) % n_anc;
                    let ja = m * anc_stride;
                    let jb = m_next * anc_stride;
                    let mut any_int = false;
                    for off in 1..anc_stride {
                        if s_inc[ja + off] != i64::MAX {
                            any_int = true;
                            break;
                        }
                    }
                    if !any_int {
                        continue;
                    }
                    let si_a = s_inc[ja];
                    let si_b = s_inc[jb];
                    if si_a != i64::MAX && si_b != i64::MAX {
                        let sa0 = si_a as i128;
                        let sb0 = si_b as i128;
                        let mut max_du = 0i128;
                        for off in 1..anc_stride {
                            let j = ja + off;
                            let si = s_inc[j];
                            if si == i64::MAX {
                                continue;
                            }
                            let exc = geom.cone_a[j].wrapping_mul(sa0)
                                + geom.cone_b[j].wrapping_mul(sb0)
                                - geom.cone_d[j].wrapping_mul(si as i128);
                            if exc > 0 {
                                let du = (exc + geom.cone_den[j] - 1) / geom.cone_den[j];
                                if du > max_du {
                                    max_du = du;
                                }
                            }
                        }
                        if max_du <= max_smooth_du {
                            let sa = (sa0 - max_du * (geom.anchor_rl[m] as i128)) as i64;
                            let sb = (sb0 - max_du * (geom.anchor_rl[m_next] as i128)) as i64;
                            if sa < s_env[m] {
                                s_env[m] = sa;
                            }
                            if sb < s_env[m_next] {
                                s_env[m_next] = sb;
                            }
                        } else {
                            dip_sectors.push(m);
                        }
                    } else {
                        dip_sectors.push(m);
                    }
                }
            }
            let _ = (c1x, c1y);

            // Compute per-chunk bboxes for fast chunk-pruned exact s_all on the 64 anchor rays.
            for c in 0..n_chunks {
                let mut cm = l1 & geom.chunk_masks[c];
                if cm == 0 {
                    chunk_active[c] = false;
                    continue;
                }
                chunk_active[c] = true;
                let b0 = cm.trailing_zeros() as usize;
                cm &= cm - 1;
                let (mut x0, mut x1, mut y0, mut y1) = state.polys[base1 + b0].bbox();
                while cm != 0 {
                    let b = cm.trailing_zeros() as usize;
                    cm &= cm - 1;
                    let (bx0, bx1, by0, by1) = state.polys[base1 + b].bbox();
                    if bx0 < x0 { x0 = bx0; }
                    if bx1 > x1 { x1 = bx1; }
                    if by0 < y0 { y0 = by0; }
                    if by1 > y1 { y1 = by1; }
                }
                chunk_bbox[c] = [x0, x1, y0, y1];
            }

            // Lazy 16-chunk-pruned exact s_all on anchor ray `a` (at most n_anc = 64 per dirty s1!).
            let get_sall_anc = |a: usize, s_all_anc: &mut [i64], polys_s1: &[Poly]| -> i64 {
                let cached = s_all_anc[a];
                if cached != i64::MAX {
                    return cached;
                }
                let j = a * anc_stride;
                let rx = geom.ray_x[j];
                let ry = geom.ray_y[j];
                let mut best = s_inc[j];
                for c in 0..n_chunks {
                    if !chunk_active[c] {
                        continue;
                    }
                    let [cx0, cx1, cy0, cy1] = chunk_bbox[c];
                    let mp = (if rx >= 0 { cx0 } else { cx1 } as i64) * rx
                        + (if ry >= 0 { cy0 } else { cy1 } as i64) * ry;
                    if mp + geom.chunk_min_w[c][j] >= best {
                        continue;
                    }
                    let mut cm = l1 & geom.chunk_masks[c];
                    while cm != 0 {
                        let b1 = cm.trailing_zeros() as usize;
                        cm &= cm - 1;
                        let v = polys_s1[b1].min_proj_i64(rx, ry) + hw_flat[b1 * n_rays + j];
                        if v < best {
                            best = v;
                        }
                    }
                }
                s_all_anc[a] = best;
                best
            };

            for &s2 in &ctx.neighbors[s1] {
                let l2 = state.live[s2];
                if l2 == 0 {
                    return (Some(LeafReason::EmptyDomain { sq: s2 }), next_dirty, next_changed_bins, true);
                }
                let base2 = s2 * k;
                let [mx2, my2] = ctx.coords[s2];
                let dmx = mx2 - mx1;
                let dmy = my2 - my1;
                let anchor_order = &ctx.pair_anchor_order[s1][s2];

                let Some((s2_x0, s2_x1, s2_y0, s2_y1)) = state.get_bbox(s2) else {
                    return (Some(LeafReason::EmptyDomain { sq: s2 }), next_dirty, next_changed_bins, true);
                };

                // Pre-filter active envelope anchors ONCE for this (s1, s2) pair, with O(1) exact pair early-skip!
                active_anchors.clear();
                pair_dip_rays.clear();
                sector_active.fill(false);
                let mut pair_fully_sep = false;
                for &a in anchor_order {
                    let rx = geom.anchor_rx[a];
                    let ry = geom.anchor_ry[a];
                    let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
                        + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                    let min_p1 = (if rx >= 0 { s1_x0 } else { s1_x1 } as i64) * rx
                        + (if ry >= 0 { s1_y0 } else { s1_y1 } as i64) * ry;
                    if dmx * rx + dmy * ry + max_p2 - min_p1 >= 0 {
                        sector_active[a] = true;
                        sector_active[(a + n_anc - 1) % n_anc] = true;
                    }
                    let sa = s_env[a];
                    if sa == i64::MAX {
                        continue;
                    }
                    let base = sa - (dmx * rx + dmy * ry);
                    let min_p2 = (if rx >= 0 { s2_x0 } else { s2_x1 } as i64) * rx
                        + (if ry >= 0 { s2_y0 } else { s2_y1 } as i64) * ry;
                    if min_p2 >= geom.max_w_env[a] + base {
                        pair_fully_sep = true;
                        break;
                    }
                    if max_p2 >= geom.min_w_env[a] + base {
                        active_anchors.push((a, rx, ry, base));
                    }
                }
                if !pair_fully_sep && !dip_sectors.is_empty() {
                    'dip_outer: for &m in &dip_sectors {
                        let ja = m * anc_stride;
                        for off in 1..anc_stride {
                            let j = ja + off;
                            let si = s_inc[j];
                            if si == i64::MAX {
                                continue;
                            }
                            let rx = geom.ray_x[j];
                            let ry = geom.ray_y[j];
                            let base = si - (dmx * rx + dmy * ry);
                            let min_p2 = (if rx >= 0 { s2_x0 } else { s2_x1 } as i64) * rx
                                + (if ry >= 0 { s2_y0 } else { s2_y1 } as i64) * ry;
                            if min_p2 >= geom.max_half_width[j] + base {
                                pair_fully_sep = true;
                                break 'dip_outer;
                            }
                            let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
                                + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                            if max_p2 >= geom.min_half_width[j] + base {
                                pair_dip_rays.push((j, rx, ry, base));
                            }
                        }
                    }
                }
                if pair_fully_sep {
                    continue;
                }
                let mut m2 = l2;

                // Bump stamp generation for per-pair cached ray bases (wrap-safe).
                pair_gen = pair_gen.wrapping_add(1);
                if pair_gen == 0 {
                    pair_inc_gen.fill(0);
                    pair_all_gen.fill(0);
                    pair_gen = 1;
                }

                while m2 != 0 {
                    let b2 = m2.trailing_zeros() as usize;
                    m2 &= m2 - 1;
                    let poly2 = state.polys[base2 + b2];
                    let nv = poly2.len as usize;
                    let all_mask: u8 = ((1u16 << nv) - 1) as u8;
                    let we_b2 = &we_flat[b2 * n_anc..(b2 + 1) * n_anc];
                    let hw_b2 = &hw_flat[b2 * n_rays..(b2 + 1) * n_rays];

                    let mut vx = [poly2.verts[0][0] as i64; 8];
                    let mut vy = [poly2.verts[0][1] as i64; 8];
                    for i in 1..nv {
                        vx[i] = poly2.verts[i][0] as i64;
                        vy[i] = poly2.verts[i][1] as i64;
                    }

                    // --- STAGE 1A-1: Branchless unrolled 4-wide / 8-wide exact vertex-cover check ---
                    let mut anchor_cov = [0u8; 128];
                    let mut cov_all = 0u8;
                    if nv <= 4 {
                        let (vx0, vx1, vx2, vx3) = (vx[0], vx[1], vx[2], vx[3]);
                        let (vy0, vy1, vy2, vy3) = (vy[0], vy[1], vy[2], vy[3]);
                        for (ai, &(a, rx, ry, base)) in active_anchors.iter().enumerate() {
                            let thresh = we_b2[a] + base;
                            let cmask = (((vx0 * rx + vy0 * ry >= thresh) as u8)
                                | (((vx1 * rx + vy1 * ry >= thresh) as u8) << 1)
                                | (((vx2 * rx + vy2 * ry >= thresh) as u8) << 2)
                                | (((vx3 * rx + vy3 * ry >= thresh) as u8) << 3))
                                & all_mask;
                            anchor_cov[ai] = cmask;
                            cov_all |= cmask;
                            if cov_all == all_mask {
                                break;
                            }
                        }
                    } else {
                        let (vx0, vx1, vx2, vx3) = (vx[0], vx[1], vx[2], vx[3]);
                        let (vx4, vx5, vx6, vx7) = (vx[4], vx[5], vx[6], vx[7]);
                        let (vy0, vy1, vy2, vy3) = (vy[0], vy[1], vy[2], vy[3]);
                        let (vy4, vy5, vy6, vy7) = (vy[4], vy[5], vy[6], vy[7]);
                        for (ai, &(a, rx, ry, base)) in active_anchors.iter().enumerate() {
                            let thresh = we_b2[a] + base;
                            let cmask = (((vx0 * rx + vy0 * ry >= thresh) as u8)
                                | (((vx1 * rx + vy1 * ry >= thresh) as u8) << 1)
                                | (((vx2 * rx + vy2 * ry >= thresh) as u8) << 2)
                                | (((vx3 * rx + vy3 * ry >= thresh) as u8) << 3)
                                | (((vx4 * rx + vy4 * ry >= thresh) as u8) << 4)
                                | (((vx5 * rx + vy5 * ry >= thresh) as u8) << 5)
                                | (((vx6 * rx + vy6 * ry >= thresh) as u8) << 6)
                                | (((vx7 * rx + vy7 * ry >= thresh) as u8) << 7))
                                & all_mask;
                            anchor_cov[ai] = cmask;
                            cov_all |= cmask;
                            if cov_all == all_mask {
                                break;
                            }
                        }
                    }
                    if cov_all == all_mask {
                        continue;
                    }
                    let mut uncovered: u8 = all_mask & !cov_all;

                    // --- STAGE 1A-2: Exact raw interior rays for dip sectors + active incident sectors of b2 ---
                    let mut dip_cov = [0u8; 384];
                    if !pair_dip_rays.is_empty() {
                        if nv <= 4 {
                            let (vx0, vx1, vx2, vx3) = (vx[0], vx[1], vx[2], vx[3]);
                            let (vy0, vy1, vy2, vy3) = (vy[0], vy[1], vy[2], vy[3]);
                            for (di, &(j, rx, ry, base)) in pair_dip_rays.iter().enumerate() {
                                let thresh = hw_b2[j] + base;
                                let cmask = (((vx0 * rx + vy0 * ry >= thresh) as u8)
                                    | (((vx1 * rx + vy1 * ry >= thresh) as u8) << 1)
                                    | (((vx2 * rx + vy2 * ry >= thresh) as u8) << 2)
                                    | (((vx3 * rx + vy3 * ry >= thresh) as u8) << 3))
                                    & all_mask;
                                dip_cov[di] = cmask;
                                uncovered &= !cmask;
                                if uncovered == 0 {
                                    break;
                                }
                            }
                        } else {
                            let (vx0, vx1, vx2, vx3) = (vx[0], vx[1], vx[2], vx[3]);
                            let (vx4, vx5, vx6, vx7) = (vx[4], vx[5], vx[6], vx[7]);
                            let (vy0, vy1, vy2, vy3) = (vy[0], vy[1], vy[2], vy[3]);
                            let (vy4, vy5, vy6, vy7) = (vy[4], vy[5], vy[6], vy[7]);
                            for (di, &(j, rx, ry, base)) in pair_dip_rays.iter().enumerate() {
                                let thresh = hw_b2[j] + base;
                                let cmask = (((vx0 * rx + vy0 * ry >= thresh) as u8)
                                    | (((vx1 * rx + vy1 * ry >= thresh) as u8) << 1)
                                    | (((vx2 * rx + vy2 * ry >= thresh) as u8) << 2)
                                    | (((vx3 * rx + vy3 * ry >= thresh) as u8) << 3)
                                    | (((vx4 * rx + vy4 * ry >= thresh) as u8) << 4)
                                    | (((vx5 * rx + vy5 * ry >= thresh) as u8) << 5)
                                    | (((vx6 * rx + vy6 * ry >= thresh) as u8) << 6)
                                    | (((vx7 * rx + vy7 * ry >= thresh) as u8) << 7))
                                    & all_mask;
                                dip_cov[di] = cmask;
                                uncovered &= !cmask;
                                if uncovered == 0 {
                                    break;
                                }
                            }
                        }
                        if uncovered == 0 {
                            continue;
                        }
                    }
                    let mut inc_sec_list = [0usize; 4];
                    let mut n_inc_sec = 0usize;
                    if anc_stride > 1 {
                        let m0 = b2 / anc_stride;
                        for q in 0..4 {
                            let mq = m0 + q * sectors_per_quad;
                            if !sector_active[mq] {
                                continue;
                            }
                            inc_sec_list[n_inc_sec] = mq;
                            n_inc_sec += 1;
                            let ja = mq * anc_stride;
                            for off in 1..anc_stride {
                                let j = ja + off;
                                let base = if pair_inc_gen[j] == pair_gen {
                                    pair_inc_base[j]
                                } else {
                                    pair_inc_gen[j] = pair_gen;
                                    let si = s_inc[j];
                                    let bval = if si == i64::MAX {
                                        i64::MAX
                                    } else {
                                        let rx = geom.ray_x[j];
                                        let ry = geom.ray_y[j];
                                        let b = si - (dmx * rx + dmy * ry);
                                        let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
                                            + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                                        if max_p2 >= geom.min_half_width[j] + b {
                                            b
                                        } else {
                                            i64::MAX
                                        }
                                    };
                                    pair_inc_base[j] = bval;
                                    bval
                                };
                                if base == i64::MAX {
                                    continue;
                                }
                                let rx = geom.ray_x[j];
                                let ry = geom.ray_y[j];
                                let thresh = hw_b2[j] + base;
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
                                break;
                            }
                        }
                    }
                    if uncovered == 0 {
                        continue;
                    }

                    // --- STAGE 1B: 8 rays incident to b2 via O(8) chunk-pruned exact s_all + dominance skip! ---
                    let inc2 = geom.incident_rays(b2);
                    let mut inc2_thresh = [i64::MAX; 8];
                    let polys_s1 = &state.polys[base1..base1 + k];
                    for (idx, &j) in inc2.iter().enumerate() {
                        let base = if pair_all_gen[j] == pair_gen {
                            pair_all_base[j]
                        } else {
                            pair_all_gen[j] = pair_gen;
                            let rx = geom.ray_x[j];
                            let ry = geom.ray_y[j];
                            let dm_dot = dmx * rx + dmy * ry;
                            let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
                                + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                            let min_p1 = (if rx >= 0 { s1_x0 } else { s1_x1 } as i64) * rx
                                + (if ry >= 0 { s1_y0 } else { s1_y1 } as i64) * ry;
                            let bval = if dm_dot + max_p2 - min_p1 < 2 * geom.min_half_width[j] {
                                i64::MAX
                            } else {
                                let mut sa = s_all_cache[j];
                                if sa == i64::MAX {
                                    let m = j / anc_stride;
                                    let off = j % anc_stride;
                                    if off == 0 {
                                        sa = get_sall_anc(m, &mut s_all_anc, polys_s1);
                                    } else {
                                        let m_next = (m + 1) % n_anc;
                                        let sa_a = get_sall_anc(m, &mut s_all_anc, polys_s1);
                                        let sa_b = get_sall_anc(m_next, &mut s_all_anc, polys_s1);
                                        let num_out = geom.cone_a[j]
                                            .wrapping_mul(sa_a as i128)
                                            .wrapping_add(
                                                geom.cone_b[j].wrapping_mul(sa_b as i128),
                                            )
                                            .wrapping_sub(geom.sector_out_slack[j]);
                                        let mut best = num_out.div_euclid(geom.cone_d[j]) as i64;
                                        let mut sm = l1 & geom.sector_bin_mask[m];
                                        while sm != 0 {
                                            let b1 = sm.trailing_zeros() as usize;
                                            sm &= sm - 1;
                                            let v = polys_s1[b1].min_proj_i64(rx, ry)
                                                + hw_flat[b1 * n_rays + j];
                                            if v < best {
                                                best = v;
                                            }
                                        }
                                        sa = best;
                                    }
                                    s_all_cache[j] = sa;
                                }
                                if sa == i64::MAX {
                                    i64::MAX
                                } else {
                                    let covered_by_1a =
                                        j % anc_stride == 0 || sector_active[j / anc_stride];
                                    if sa >= s_inc[j] && covered_by_1a {
                                        i64::MAX
                                    } else {
                                        let b = sa - dm_dot;
                                        if max_p2 >= geom.min_half_width[j] + b {
                                            b
                                        } else {
                                            i64::MAX
                                        }
                                    }
                                }
                            };
                            pair_all_base[j] = bval;
                            bval
                        };
                        if base == i64::MAX {
                            continue;
                        }
                        let rx = geom.ray_x[j];
                        let ry = geom.ray_y[j];
                        let thresh = hw_b2[j] + base;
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
                        state.polys[base2 + b2] = Poly::EMPTY;
                        state.bbox_dirty |= 1u64 << s2;
                        any_changed = true;
                        any_bin_died = true;
                        next_dirty[s2] = true;
                        next_changed_bins[s2] |= 1u128 << b2;
                        if state.live[s2] == 0 {
                            return (Some(LeafReason::EmptyDomain { sq: s2 }), next_dirty, next_changed_bins, true);
                        }
                        continue;
                    }

                    // --- STAGE 2: Exact max crossing on the <= 2 transition edges (u128::wrapping_mul, exact < 2^94) ---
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
                        for (ai, &(a, rx, ry, base)) in active_anchors.iter().enumerate() {
                            let cm = anchor_cov[ai];
                            if (cm & trans_in_mask) == 0 {
                                continue;
                            }
                            let thresh = we_b2[a] + base;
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
                                        || (v_in as u128).wrapping_mul(best_den[ti] as u128)
                                            > (best_num[ti] as u128).wrapping_mul(den as u128)
                                    {
                                        best_num[ti] = v_in;
                                        best_den[ti] = den;
                                    }
                                }
                            }
                        }
                        for (di, &(j, rx, ry, base)) in pair_dip_rays.iter().enumerate() {
                            let cm = dip_cov[di];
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
                                        || (v_in as u128).wrapping_mul(best_den[ti] as u128)
                                            > (best_num[ti] as u128).wrapping_mul(den as u128)
                                    {
                                        best_num[ti] = v_in;
                                        best_den[ti] = den;
                                    }
                                }
                            }
                        }
                        for &mq in &inc_sec_list[..n_inc_sec] {
                            let ja = mq * anc_stride;
                            for off in 1..anc_stride {
                                let j = ja + off;
                                let base = pair_inc_base[j];
                                if base == i64::MAX {
                                    continue;
                                }
                                let rx = geom.ray_x[j];
                                let ry = geom.ray_y[j];
                                let thresh = hw_b2[j] + base;
                                for ti in 0..n_trans {
                                    let (vi, vj) = trans_edges[ti];
                                    let v_in = vx[vi] * rx + vy[vi] * ry - thresh;
                                    if v_in > 0 {
                                        let v_out = vx[vj] * rx + vy[vj] * ry - thresh;
                                        let den = v_in - v_out;
                                        if best_den[ti] == 0
                                            || (v_in as u128).wrapping_mul(best_den[ti] as u128)
                                                > (best_num[ti] as u128).wrapping_mul(den as u128)
                                        {
                                            best_num[ti] = v_in;
                                            best_den[ti] = den;
                                        }
                                    }
                                }
                            }
                        }
                        for (idx, &j) in inc2.iter().enumerate() {
                            let thresh = inc2_thresh[idx];
                            if thresh == i64::MAX {
                                continue;
                            }
                            let rx = geom.ray_x[j];
                            let ry = geom.ray_y[j];
                            for ti in 0..n_trans {
                                let (vi, vj) = trans_edges[ti];
                                let v_in = vx[vi] * rx + vy[vi] * ry - thresh;
                                if v_in > 0 {
                                    let v_out = vx[vj] * rx + vy[vj] * ry - thresh;
                                    let den = v_in - v_out;
                                    if best_den[ti] == 0
                                        || (v_in as u128).wrapping_mul(best_den[ti] as u128)
                                            > (best_num[ti] as u128).wrapping_mul(den as u128)
                                    {
                                        best_num[ti] = v_in;
                                        best_den[ti] = den;
                                    }
                                }
                            }
                        }
                    }

                    // Exact zero-change fast exit: if every uncovered vertex vj is adjacent to a
                    // transition edge whose crossing lies strictly inside the 1x1 cell of vj,
                    // then emit_frac_cell_arr emits vj itself and the hull cannot shrink!
                    if n_trans > 0 {
                        let mut reemitted_mask = covered_mask;
                        for ti in 0..n_trans {
                            let den = best_den[ti];
                            if den > 0 {
                                let rem = den - best_num[ti];
                                let (vi, vj) = trans_edges[ti];
                                let md = (vx[vj] - vx[vi]).abs().max((vy[vj] - vy[vi]).abs());
                                if (rem as u128).wrapping_mul(md as u128) < (den as u128) {
                                    reemitted_mask |= 1u8 << vj;
                                }
                            }
                        }
                        if reemitted_mask == all_mask {
                            continue;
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
                        state.polys[base2 + b2] = Poly::EMPTY;
                        state.bbox_dirty |= 1u64 << s2;
                        any_changed = true;
                        any_bin_died = true;
                        next_dirty[s2] = true;
                        next_changed_bins[s2] |= 1u128 << b2;
                        if state.live[s2] == 0 {
                            return (Some(LeafReason::EmptyDomain { sq: s2 }), next_dirty, next_changed_bins, true);
                        }
                    } else if next != poly2 {
                        let old_p = poly2.bbox_perim();
                        let new_p = next.bbox_perim();
                        state.polys[base2 + b2] = next;
                        state.bbox_dirty |= 1u64 << s2;
                        next_changed_bins[s2] |= 1u128 << b2;
                        let drop = old_p - new_p;
                        if drop > max_drop {
                            max_drop = drop;
                        }
                        if drop >= min_drop_dirty {
                            any_changed = true;
                            next_dirty[s2] = true;
                        }
                    }
                }
            }
        }

        // Refresh any dirty cached bboxes before Section 2 line cuts.
        if state.bbox_dirty != 0 {
            let mut bm = state.bbox_dirty;
            while bm != 0 {
                let s = bm.trailing_zeros() as usize;
                bm &= bm - 1;
                state.refresh_bbox(s);
            }
        }

        // --- 2. Canonical H & V Chord-Sum Line Cuts & Forbidden-Slab Clipping ---
        for &(is_vertical, lines) in &[(false, &ctx.h_lines), (true, &ctx.v_lines)] {
            for &c in lines {
                let mut total: i64 = 0;
                let mut contrib = [0i64; 64];
                for s in 0..nc {
                    let m_coord = if is_vertical {
                        ctx.coords[s][0]
                    } else {
                        ctx.coords[s][1]
                    };
                    if (m_coord - c).abs() > max_reach_plus_u {
                        continue;
                    }
                    let lb = state.square_chord_lb(ctx, s, is_vertical, c);
                    contrib[s] = lb;
                    total += lb;
                }
                if total > board_len {
                    let leaf = if is_vertical {
                        LeafReason::LineCutV { c }
                    } else {
                        LeafReason::LineCutH { c }
                    };
                    return (Some(leaf), next_dirty, next_changed_bins, true);
                }

                // Forbidden-slab clipping when total is within 2*U of board_len
                // (since max possible chord_plateau is sqrt(2)*U < 1.5*U).
                if total + 2 * geom.unit > board_len {
                    for s in 0..nc {
                        let m_coord = if is_vertical {
                            ctx.coords[s][0]
                        } else {
                            ctx.coords[s][1]
                        };
                        if (m_coord - c).abs() > max_reach_plus_u {
                            continue;
                        }
                        let slack = board_len - (total - contrib[s]);
                        let base_s = s * k;
                        let mut m = state.live[s];
                        while m != 0 {
                            let b = m.trailing_zeros() as usize;
                            m &= m - 1;
                            let Some(df) = geom.forbidden_slab_radius(b, slack) else {
                                continue;
                            };
                            let poly = state.polys[base_s + b];
                            let (x0, x1, y0, y1) = poly.bbox();
                            let (lo, hi) = if is_vertical {
                                (m_coord + x0 as i64, m_coord + x1 as i64)
                            } else {
                                (m_coord + y0 as i64, m_coord + y1 as i64)
                            };
                            // Forbidden: |coord - c| <= df  =>  coord < c - df OR coord > c + df
                            let left_dead = lo >= c - df;
                            let right_dead = hi <= c + df;
                            if left_dead && right_dead {
                                state.live[s] &= !(1u128 << b);
                                state.polys[base_s + b] = Poly::EMPTY;
                                state.bbox_dirty |= 1u64 << s;
                                any_changed = true;
                                next_dirty[s] = true;
                                next_changed_bins[s] |= 1u128 << b;
                                if state.live[s] == 0 {
                                    return (Some(LeafReason::EmptyDomain { sq: s }), next_dirty, next_changed_bins, true);
                                }
                            } else if left_dead {
                                // Must have coord >= c + df => rel >= c + df - m_coord
                                let thr = (c + df - m_coord) as i128;
                                let next = if is_vertical {
                                    poly.clip_halfplane(1, 0, thr, false)
                                } else {
                                    poly.clip_halfplane(0, 1, thr, false)
                                };
                                if next != poly {
                                    if next.is_empty() {
                                        state.live[s] &= !(1u128 << b);
                                        state.polys[base_s + b] = Poly::EMPTY;
                                        if state.live[s] == 0 {
                                            return (Some(LeafReason::EmptyDomain { sq: s }), next_dirty, next_changed_bins, true);
                                        }
                                    } else {
                                        state.polys[base_s + b] = next;
                                    }
                                    state.bbox_dirty |= 1u64 << s;
                                    any_changed = true;
                                    next_dirty[s] = true;
                                    next_changed_bins[s] |= 1u128 << b;
                                }
                            } else if right_dead {
                                // Must have coord <= c - df => -rel >= -(c - df - m_coord)
                                let thr = -((c - df - m_coord) as i128);
                                let next = if is_vertical {
                                    poly.clip_halfplane(-1, 0, thr, false)
                                } else {
                                    poly.clip_halfplane(0, -1, thr, false)
                                };
                                if next != poly {
                                    if next.is_empty() {
                                        state.live[s] &= !(1u128 << b);
                                        state.polys[base_s + b] = Poly::EMPTY;
                                        if state.live[s] == 0 {
                                            return (Some(LeafReason::EmptyDomain { sq: s }), next_dirty, next_changed_bins, true);
                                        }
                                    } else {
                                        state.polys[base_s + b] = next;
                                    }
                                    state.bbox_dirty |= 1u64 << s;
                                    any_changed = true;
                                    next_dirty[s] = true;
                                    next_changed_bins[s] |= 1u128 << b;
                                }
                            }
                        }
                    }
                }
            }
        }

        if !any_changed || (round >= zeno_round && !any_bin_died && max_drop < zeno_drop) {
            converged = true;
            break;
        }
        prev_changed_bins = next_changed_bins;
        dirty = next_dirty;
    }

    // Final fine line-cut scan around current square midpoints to catch any tight LineCut leaf.
    if run_extra_lines {
        if let Some(leaf) = find_extra_line_cut(ctx, state) {
            return (Some(leaf), dirty, prev_changed_bins, true);
        }
    }

    (None, dirty, prev_changed_bins, converged)
}

/// Check additional candidate lines (current square center midpoints) for an immediate LineCut leaf.
fn find_extra_line_cut(ctx: &CoreContext, state: &DomainState) -> Option<LeafReason> {
    let nc = ctx.core_marks.len();
    let board_len = 2 * ctx.geom.half_board;
    let max_reach_plus_u = ctx.geom.unit + ctx.geom.own_reach.iter().copied().max().unwrap();

    for is_vertical in [false, true] {
        let mut cands = Vec::with_capacity(nc);
        for s in 0..nc {
            if let Some((x0, x1, y0, y1)) = state.overall_rel_bbox(s) {
                let c = if is_vertical {
                    ctx.coords[s][0] + ((x0 as i64 + x1 as i64) / 2)
                } else {
                    ctx.coords[s][1] + ((y0 as i64 + y1 as i64) / 2)
                };
                cands.push(c);
            }
        }
        cands.sort_unstable();
        cands.dedup();
        for c in cands {
            let mut total = 0i64;
            for s in 0..nc {
                let m_coord = if is_vertical {
                    ctx.coords[s][0]
                } else {
                    ctx.coords[s][1]
                };
                if (m_coord - c).abs() > max_reach_plus_u {
                    continue;
                }
                total += state.square_chord_lb(ctx, s, is_vertical, c);
            }
            if total > board_len {
                return Some(if is_vertical {
                    LeafReason::LineCutV { c }
                } else {
                    LeafReason::LineCutH { c }
                });
            }
        }
    }
    None
}

/// Measure state "size" (smaller = closer to UNSAT).
fn state_measure(ctx: &CoreContext, state: &DomainState) -> f64 {
    let nc = ctx.core_marks.len();
    let mut sum_bins = 0.0f64;
    let mut sum_span = 0.0f64;
    let scale = ctx.geom.unit as f64;
    for s in 0..nc {
        let nb = state.live[s].count_ones() as f64;
        sum_bins += nb;
        if let Some((x0, x1, y0, y1)) = state.overall_rel_bbox(s) {
            sum_span += ((x1 - x0) as f64 + (y1 - y0) as f64) / scale;
        }
    }
    sum_bins + 20.0 * sum_span
}

/// Pure spatial perimeter measure (used by `RowLock` to prioritize spatial row compression over bin-count noise).
fn state_perim(ctx: &CoreContext, state: &DomainState) -> f64 {
    let nc = ctx.core_marks.len();
    let mut sum_span = 0i64;
    for s in 0..nc {
        if let Some((x0, x1, y0, y1)) = state.overall_rel_bbox(s) {
            sum_span += (x1 - x0) as i64 + (y1 - y0) as i64;
        }
    }
    (sum_span as f64) / (ctx.geom.unit as f64)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BranchStrategy {
    /// Mixed BinSplit + spatial X/Y splits with strong branching at shallow depth.
    Mixed,
    /// Pure BinSplit-first wave (separating axis vs diag, then bisecting bins).
    BinFirst,
    /// Spatial-first (Y-splits on tightest intact 7-mark row + fallback).
    SpatialFirst,
    /// Most-crushed-square spatial splits (smallest non-trivial bbox_perim).
    WallFirst,
    /// Permanently lock onto ONE fixed intact over-packed row/col (`is_vert, coord`) for the entire tree!
    RowLock { is_vert: bool, coord: i64 },
}

/// Pick the best `(sq, kind, thresh)` branch using pressure + strong-branching avalanche search.
fn choose_branch(
    ctx: &CoreContext,
    state: &DomainState,
    depth: usize,
    last_sq: Option<usize>,
    prev_live: &[u128],
    strategy: BranchStrategy,
    tier: PropTier,
) -> Option<(usize, u8, i64, DomainState, Option<LeafReason>, DomainState, Option<LeafReason>)> {
    let nc = ctx.core_marks.len();
    let board_len = 2 * ctx.geom.half_board;
    let max_reach_plus_u = ctx.geom.unit + ctx.geom.own_reach.iter().copied().max().unwrap();

    // Detect exact over-packed rows (horizontal y=ry) and columns (vertical x=rx)
    // where mark_count * unit > board_len (e.g., intact 7-mark rows in L = 6.90).
    let mut overpacked: Vec<(i64, bool, i64, Vec<usize>)> = Vec::new();
    for is_vert in [false, true] {
        let mut by_coord: HashMap<i64, Vec<usize>> = HashMap::new();
        for s in 0..nc {
            let coord = if is_vert { ctx.coords[s][0] } else { ctx.coords[s][1] };
            by_coord.entry(coord).or_default().push(s);
        }
        for (coord, sqs) in by_coord {
            if (sqs.len() as i64) * ctx.geom.unit > board_len {
                let mut sum_lb = 0i64;
                for &s in &sqs {
                    sum_lb += state.square_chord_lb(ctx, s, is_vert, coord);
                }
                overpacked.push((sum_lb, is_vert, coord, sqs));
            }
        }
    }
    // Tightest over-packed row/col first (highest guaranteed chord sum = farthest from holes!).
    overpacked.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.2.cmp(&b.2)));

    // Find the tightest H or V line overall as fallback.
    let mut best_line_total = -1i64;
    let mut best_line_vert = false;
    let mut best_line_c = 0i64;
    if let Some(&(sum_lb, is_vert, coord, _)) = overpacked.first() {
        best_line_total = sum_lb;
        best_line_vert = is_vert;
        best_line_c = coord;
    } else {
        for &(is_vertical, lines) in &[(false, &ctx.h_lines), (true, &ctx.v_lines)] {
            for &c in lines {
                let mut total = 0i64;
                for s in 0..nc {
                    let m_coord = if is_vertical {
                        ctx.coords[s][0]
                    } else {
                        ctx.coords[s][1]
                    };
                    if (m_coord - c).abs() > max_reach_plus_u {
                        continue;
                    }
                    total += state.square_chord_lb(ctx, s, is_vertical, c);
                }
                if total > best_line_total {
                    best_line_total = total;
                    best_line_vert = is_vertical;
                    best_line_c = c;
                }
            }
        }
    }

    let mut sq_scores: Vec<(f64, usize)> = Vec::with_capacity(nc);
    let k = ctx.geom.k;
    let k_u32 = k as u32;
    let q1 = k / 4;
    let q3 = (3 * k) / 4;

    for s in 0..nc {
        let live = state.live[s];
        let nb = live.count_ones();
        let Some((x0, x1, y0, y1)) = state.overall_rel_bbox(s) else {
            continue;
        };
        let span = (x1 - x0) as i64 + (y1 - y0) as i64;
        let span_u = (span as f64) / (ctx.geom.unit as f64);
        if nb <= 1 && span <= 4000 {
            continue;
        }
        let mut score = 0.0f64;

        let b_lo = live.trailing_zeros() as usize;
        let b_hi = 127 - live.leading_zeros() as usize;
        let spans_regime = (b_lo < q1 && b_hi >= q1) || (b_lo < q3 && b_hi >= q3);

        // 1. Strongly reward squares that just lost bins in the last propagation (avalanche front!)
        let prev_nb = prev_live[s].count_ones();
        if prev_nb > nb && nb > 1 {
            score += 30.0 * ((prev_nb - nb) as f64).ln_1p();
        }

        // 2. Regime-splitting & partial-pressure bonus
        if spans_regime {
            score += 28.0;
            if nb < k_u32 {
                score += 20.0 * ((k_u32 - nb) as f64 / k_u32 as f64).sqrt();
            }
        } else if nb > 8 {
            score += 14.0;
            if nb < k_u32 / 2 {
                score += 8.0;
            }
        } else if nb > 1 {
            score += 5.0;
        } else {
            score += 3.0 * span_u;
        }

        // 3. Wave locality around `last_sq`
        if let Some(lsq) = last_sq {
            let dx = (ctx.coords[s][0] - ctx.coords[lsq][0]).abs();
            let dy = (ctx.coords[s][1] - ctx.coords[lsq][1]).abs();
            let d_u = ((dx as f64).hypot(dy as f64)) / (ctx.geom.unit as f64);
            if s == lsq && spans_regime {
                score += 22.0;
            } else if d_u <= 1.15 && (spans_regime || nb > 8 || span_u > 0.30) {
                score += 16.0;
            } else if d_u <= 2.1 && (spans_regime || nb > 16) {
                score += 6.0;
            }
        }

        // 4. Strong priority for squares actually ON the tightest row/line!
        if best_line_total > board_len - 5 * ctx.geom.unit {
            let m_coord = if best_line_vert {
                ctx.coords[s][0]
            } else {
                ctx.coords[s][1]
            };
            if (m_coord - best_line_c).abs() <= ctx.geom.unit / 2 {
                let cur_lb = state.square_chord_lb(ctx, s, best_line_vert, best_line_c);
                let potential = (ctx.geom.unit - cur_lb).max(0) as f64 / (ctx.geom.unit as f64);
                score += 45.0 * potential + 35.0;
            }
        }

        // 5. Wall-pinned boundary squares & remaining span
        let near_x_wall = ctx.coords[s][0].abs() >= ctx.geom.half_board - (ctx.geom.unit * 11) / 10;
        let near_y_wall = ctx.coords[s][1].abs() >= ctx.geom.half_board - (ctx.geom.unit * 11) / 10;
        if strategy == BranchStrategy::WallFirst {
            if (near_x_wall || near_y_wall) && span_u >= 0.12 {
                score += 60.0;
                if near_x_wall && near_y_wall {
                    score += 10.0;
                }
            }
            // Prefer moderately constrained wall squares (not already collapsed, not wide-open next to holes)
            if span_u >= 0.15 && span_u <= 0.85 {
                score += 15.0;
            }
        } else {
            if ctx.coords[s][0].abs() >= ctx.geom.half_board - ctx.geom.unit
                || ctx.coords[s][1].abs() >= ctx.geom.half_board - ctx.geom.unit
            {
                score += 6.0;
            }
            score += 1.5 * span_u;
        }

        sq_scores.push((score, s));
    }
    sq_scores.sort_by(|a, b| b.0.total_cmp(&a.0));
    if sq_scores.is_empty() {
        return None;
    }

    let bin_split_for = |s: usize| -> Option<(usize, u8, i64)> {
        let live = state.live[s];
        let nb = live.count_ones();
        if nb <= 1 {
            return None;
        }
        let b_lo = live.trailing_zeros() as usize;
        let b_hi = 127 - live.leading_zeros() as usize;
        let thresh = if b_lo < q1 && b_hi >= q1 {
            q1 as i64
        } else if b_lo < q3 && b_hi >= q3 {
            q3 as i64
        } else {
            let target = nb / 2;
            let mut m = live;
            let mut cnt = 0u32;
            let mut th = (b_lo + 1) as i64;
            while m != 0 {
                let b = m.trailing_zeros() as usize;
                m &= m - 1;
                if cnt == target {
                    th = b as i64;
                    break;
                }
                cnt += 1;
            }
            th
        };
        Some((s, 0, thresh))
    };

    let spatial_splits_for = |s: usize, out: &mut Vec<(usize, u8, i64)>| {
        if let Some((x0, x1, y0, y1)) = state.overall_rel_bbox(s) {
            let dx = (x1 as i64) - (x0 as i64);
            let dy = (y1 as i64) - (y0 as i64);
            // Prefer splitting perpendicular to the tightest line (Y-split for horizontal rows, X-split for vertical cols).
            if !best_line_vert {
                if dy >= 2000 {
                    out.push((s, 2, (y0 as i64 + y1 as i64) / 2));
                }
                if dx >= 2000 {
                    out.push((s, 1, (x0 as i64 + x1 as i64) / 2));
                }
            } else {
                if dx >= 2000 {
                    out.push((s, 1, (x0 as i64 + x1 as i64) / 2));
                }
                if dy >= 2000 {
                    out.push((s, 2, (y0 as i64 + y1 as i64) / 2));
                }
            }
        }
    };

    // Build candidate splits according to strategy!
    let top_sq = if depth <= 3 { 3 } else if depth <= 8 { 2 } else { 1 };
    let mut cands: Vec<(usize, u8, i64)> = Vec::new();
    match strategy {
        BranchStrategy::Mixed => {
            for &(_, s) in sq_scores.iter().take(top_sq.min(2)) {
                spatial_splits_for(s, &mut cands);
            }
            for &(_, s) in sq_scores.iter().take(top_sq) {
                if let Some(c) = bin_split_for(s) {
                    cands.push(c);
                }
            }
        }
        BranchStrategy::BinFirst => {
            for &(_, s) in sq_scores.iter().take(top_sq) {
                if let Some(c) = bin_split_for(s) {
                    cands.push(c);
                }
            }
            if cands.is_empty() {
                for &(_, s) in sq_scores.iter().take(top_sq) {
                    spatial_splits_for(s, &mut cands);
                }
            }
        }
        BranchStrategy::SpatialFirst => {
            // Prioritize perpendicular splits on squares directly ON intact over-packed rows/cols!
            for &(_, is_vert, coord, ref sqs) in overpacked.iter().take(2) {
                let mut row_cands: Vec<(f64, usize, u8, i64)> = Vec::with_capacity(sqs.len());
                for &s in sqs {
                    if let Some((x0, x1, y0, y1)) = state.overall_rel_bbox(s) {
                        let (lo, hi, kind) = if is_vert {
                            (x0 as i64, x1 as i64, 1u8)
                        } else {
                            (y0 as i64, y1 as i64, 2u8)
                        };
                        let span_p = hi - lo;
                        if span_p < 4000 {
                            continue;
                        }
                        let cur_lb = state.square_chord_lb(ctx, s, is_vert, coord);
                        let nb = state.live[s].count_ones();
                        let prev_nb = prev_live[s].count_ones();
                        let mut rsc = (span_p as f64) / (ctx.geom.unit as f64) * 30.0
                            + ((ctx.geom.unit - cur_lb).max(0) as f64 / ctx.geom.unit as f64) * 20.0;
                        if prev_nb > nb {
                            rsc += 25.0 * ((prev_nb - nb) as f64).ln_1p();
                        }
                        if let Some(lsq) = last_sq {
                            let dx = (ctx.coords[s][0] - ctx.coords[lsq][0]).abs();
                            let dy = (ctx.coords[s][1] - ctx.coords[lsq][1]).abs();
                            if dx <= ctx.geom.unit * 5 / 4 && dy <= ctx.geom.unit {
                                rsc += 18.0;
                            }
                        }
                        row_cands.push((rsc, s, kind, (lo + hi) / 2));
                    }
                }
                row_cands.sort_by(|a, b| b.0.total_cmp(&a.0));
                for (_, s, kind, mid) in row_cands {
                    cands.push((s, kind, mid));
                }
            }
            for &(_, s) in sq_scores.iter().take(top_sq) {
                spatial_splits_for(s, &mut cands);
            }
            for &(_, s) in sq_scores.iter().take(top_sq) {
                if let Some(c) = bin_split_for(s) {
                    cands.push(c);
                }
            }
        }
        BranchStrategy::WallFirst => {
            // Most-crushed-square spatial splits (smallest non-trivial bbox_perim -> automatically
            // targets the tightest hole-free region of the board, e.g. m=24/31 on [9,19,27]!).
            let mut crushed: Vec<(f64, usize)> = Vec::with_capacity(nc);
            for s in 0..nc {
                let Some((x0, x1, y0, y1)) = state.overall_rel_bbox(s) else {
                    continue;
                };
                let dx = (x1 as i64) - (x0 as i64);
                let dy = (y1 as i64) - (y0 as i64);
                let perim = dx + dy;
                if perim < 8_000 {
                    continue;
                }
                let perim_u = (perim as f64) / (ctx.geom.unit as f64);
                let nb = state.live[s].count_ones();
                let prev_nb = prev_live[s].count_ones();
                // Lower perim_u = MORE crushed = HIGHER score!
                let mut sc = 100.0 / (perim_u + 0.15);
                if prev_nb > nb {
                    sc += 35.0 * ((prev_nb - nb) as f64).ln_1p();
                }
                if let Some(lsq) = last_sq {
                    let mdx = (ctx.coords[s][0] - ctx.coords[lsq][0]).abs();
                    let mdy = (ctx.coords[s][1] - ctx.coords[lsq][1]).abs();
                    if mdx <= ctx.geom.unit * 5 / 4 && mdy <= ctx.geom.unit * 5 / 4 {
                        sc += 25.0;
                    }
                }
                crushed.push((sc, s));
            }
            crushed.sort_by(|a, b| b.0.total_cmp(&a.0));
            let top_c = if depth == 0 { 10 } else if depth <= 2 { 4 } else { 2 };
            for &(_, s) in crushed.iter().take(top_c) {
                if let Some((x0, x1, y0, y1)) = state.overall_rel_bbox(s) {
                    let (x0, x1, y0, y1) = (x0 as i64, x1 as i64, y0 as i64, y1 as i64);
                    let dx = x1 - x0;
                    let dy = y1 - y0;
                    // Split along the larger spatial axis first, then the perpendicular axis.
                    if dy >= dx {
                        if dy >= 4000 { cands.push((s, 2, (y0 + y1) / 2)); }
                        if dx >= 4000 { cands.push((s, 1, (x0 + x1) / 2)); }
                    } else {
                        if dx >= 4000 { cands.push((s, 1, (x0 + x1) / 2)); }
                        if dy >= 4000 { cands.push((s, 2, (y0 + y1) / 2)); }
                    }
                }
            }
            for &(_, s) in crushed.iter().take(top_sq) {
                if let Some(c) = bin_split_for(s) {
                    cands.push(c);
                }
            }
        }
        BranchStrategy::RowLock { is_vert, coord } => {
            let mut row_cands: Vec<(f64, usize, u8, i64)> = Vec::with_capacity(nc * 2);
            for s in 0..nc {
                let c_sq = if is_vert { ctx.coords[s][0] } else { ctx.coords[s][1] };
                if (c_sq - coord).abs() > 10_000 {
                    continue;
                }
                let Some((x0, x1, y0, y1)) = state.overall_rel_bbox(s) else {
                    continue;
                };
                let dx = (x1 as i64) - (x0 as i64);
                let dy = (y1 as i64) - (y0 as i64);
                let (span_p, mid_p, kind_p, span_q, mid_q, kind_q) = if is_vert {
                    (dx, (x0 as i64 + x1 as i64) / 2, 1u8, dy, (y0 as i64 + y1 as i64) / 2, 2u8)
                } else {
                    (dy, (y0 as i64 + y1 as i64) / 2, 2u8, dx, (x0 as i64 + x1 as i64) / 2, 1u8)
                };
                let cur_lb = state.square_chord_lb(ctx, s, is_vert, coord);
                let gap = ((ctx.geom.unit - cur_lb).max(0) as f64) / (ctx.geom.unit as f64);
                let base = gap * 50.0 + (span_p as f64) / (ctx.geom.unit as f64) * 20.0;
                if span_p >= 4000 {
                    row_cands.push((base, s, kind_p, mid_p));
                }
                if span_q >= 4000 {
                    row_cands.push((base * 0.65, s, kind_q, mid_q));
                }
            }
            // Secondary candidates on the adjacent outer row (pushes outer neighbors against the wall).
            let outer_lo = if coord > 0 { coord + ctx.geom.unit / 2 } else if coord < 0 { coord - 3 * ctx.geom.unit / 2 } else { ctx.geom.unit / 2 };
            let outer_hi = if coord > 0 { coord + 3 * ctx.geom.unit / 2 } else if coord < 0 { coord - ctx.geom.unit / 2 } else { 3 * ctx.geom.unit / 2 };
            for s in 0..nc {
                let c_sq = if is_vert { ctx.coords[s][0] } else { ctx.coords[s][1] };
                if c_sq < outer_lo || c_sq > outer_hi {
                    continue;
                }
                let Some((x0, x1, y0, y1)) = state.overall_rel_bbox(s) else {
                    continue;
                };
                let dx = (x1 as i64) - (x0 as i64);
                let dy = (y1 as i64) - (y0 as i64);
                let (span_q, mid_q, kind_q, span_p, mid_p, kind_p) = if is_vert {
                    (dy, (y0 as i64 + y1 as i64) / 2, 2u8, dx, (x0 as i64 + x1 as i64) / 2, 1u8)
                } else {
                    (dx, (x0 as i64 + x1 as i64) / 2, 1u8, dy, (y0 as i64 + y1 as i64) / 2, 2u8)
                };
                if span_q >= 4000 {
                    row_cands.push((10.0 + (span_q as f64) / (ctx.geom.unit as f64) * 10.0, s, kind_q, mid_q));
                }
                if span_p >= 4000 {
                    row_cands.push((8.0 + (span_p as f64) / (ctx.geom.unit as f64) * 10.0, s, kind_p, mid_p));
                }
            }
            row_cands.sort_by(|a, b| b.0.total_cmp(&a.0));
            for (_, s, kind, mid) in row_cands {
                cands.push((s, kind, mid));
            }
            if cands.is_empty() {
                for &(_, s) in sq_scores.iter().take(top_sq) {
                    spatial_splits_for(s, &mut cands);
                }
            }
        }
    }

    if cands.is_empty() {
        for &(_, s) in &sq_scores {
            if let Some((x0, x1, y0, y1)) = state.overall_rel_bbox(s) {
                let dx = (x1 as i64) - (x0 as i64);
                let dy = (y1 as i64) - (y0 as i64);
                if dx >= dy && dx >= 4 {
                    cands.push((s, 1, (x0 as i64 + x1 as i64) / 2));
                    break;
                } else if dy >= 4 {
                    cands.push((s, 2, (y0 as i64 + y1 as i64) / 2));
                    break;
                }
            }
        }
    }

    if cands.is_empty() {
        return None;
    }

    let max_probes = match strategy {
        BranchStrategy::Mixed => {
            if depth == 0 { 4 } else if depth <= 2 { 2 } else { 1 }
        }
        BranchStrategy::BinFirst => {
            if depth <= 1 { 3 } else if depth <= 3 { 2 } else { 1 }
        }
        BranchStrategy::SpatialFirst => {
            if depth == 0 {
                if !overpacked.is_empty() { 6 } else { 4 }
            } else if depth <= 2 {
                3
            } else if depth <= 4 {
                2
            } else {
                1
            }
        }
        BranchStrategy::WallFirst => {
            if depth == 0 { 12 } else if depth <= 2 { 4 } else if depth <= 4 { 2 } else { 1 }
        }
        BranchStrategy::RowLock { .. } => {
            if depth == 0 { 10 } else if depth <= 2 { 4 } else if depth <= 4 { 2 } else { 1 }
        }
    };
    let n_cands = cands.len().min(max_probes);
    if n_cands == 1 {
        let (sq, kind, thresh) = cands[0];
        let mut left_st = state.clone();
        left_st.apply_branch(sq, kind, thresh, true);
        let left_res = propagate_from_tier(ctx, &mut left_st, Some(sq), tier);
        let mut right_st = state.clone();
        right_st.apply_branch(sq, kind, thresh, false);
        let right_res = propagate_from_tier(ctx, &mut right_st, Some(sq), tier);
        return Some((sq, kind, thresh, left_st, left_res, right_st, right_res));
    }

    // Fast 2-round exact lookahead probing (~10ms per child instead of ~150ms!):
    // probes all 7 squares of an intact 7-mark row at depth 0, then resumes ONLY the winner
    // seamlessly from round 2 with zero duplicate work!
    let is_row_lock = matches!(strategy, BranchStrategy::RowLock { .. });
    let measure = |st: &DomainState| -> f64 {
        if is_row_lock {
            state_perim(ctx, st)
        } else {
            state_measure(ctx, st)
        }
    };
    let parent_meas = measure(state);
    struct Probe {
        score: f64,
        sq: usize,
        kind: u8,
        thresh: i64,
        ls: DomainState,
        lr: Option<LeafReason>,
        ld: Vec<bool>,
        lb: Vec<u128>,
        l_conv: bool,
        rs: DomainState,
        rr: Option<LeafReason>,
        rd: Vec<bool>,
        rb: Vec<u128>,
        r_conv: bool,
    }
    let probe_rounds = if nc <= 8 {
        48
    } else if is_row_lock && tier != PropTier::Fast {
        // A 7-mark row wave needs ~12-16 rounds to cross all 7 squares and detect 1-step child refutations!
        if depth == 0 { 16 } else if depth <= 2 { 12 } else { 8 }
    } else if tier == PropTier::Exact && depth == 0 {
        5
    } else if tier != PropTier::Fast && depth == 0 {
        4
    } else if depth == 0 {
        3
    } else {
        2
    };
    let mut best_probe: Option<Probe> = None;

    for &(sq, kind, thresh) in cands.iter().take(n_cands) {
        let mut ls = state.clone();
        ls.apply_branch(sq, kind, thresh, true);
        let mut ld0 = vec![false; nc];
        ld0[sq] = true;
        let mut lb0 = vec![0u128; nc];
        lb0[sq] = ls.live[sq];
        let (lr, ld, lb, l_conv) =
            propagate_exact_rounds(ctx, &mut ls, ld0, lb0, true, 0, probe_rounds, nc <= 8 || probe_rounds >= 48, tier);

        let mut rs = state.clone();
        rs.apply_branch(sq, kind, thresh, false);
        let mut rd0 = vec![false; nc];
        rd0[sq] = true;
        let mut rb0 = vec![0u128; nc];
        rb0[sq] = rs.live[sq];
        let (rr, rd, rb, r_conv) =
            propagate_exact_rounds(ctx, &mut rs, rd0, rb0, true, 0, probe_rounds, nc <= 8 || probe_rounds >= 48, tier);

        if lr.is_some() && rr.is_some() {
            return Some((sq, kind, thresh, ls, lr, rs, rr));
        }

        let score = match (&lr, &rr) {
            (Some(_), None) => 1e9 + (parent_meas - measure(&rs)),
            (None, Some(_)) => 1e9 + (parent_meas - measure(&ls)),
            (None, None) => {
                let dl = (parent_meas - measure(&ls)).max(1e-6);
                let dr = (parent_meas - measure(&rs)).max(1e-6);
                dl.min(dr) * 10.0 + (dl * dr).sqrt()
            }
            (Some(_), Some(_)) => unreachable!(),
        };

        if best_probe.as_ref().map_or(true, |b| score > b.score) {
            best_probe = Some(Probe {
                score,
                sq,
                kind,
                thresh,
                ls,
                lr,
                ld,
                lb,
                l_conv,
                rs,
                rr,
                rd,
                rb,
                r_conv,
            });
            // If a probe already refuted one child at depth >= 1, stop probing immediately!
            if depth >= 1 && score >= 1e9 {
                break;
            }
        }
    }

    let mut w = best_probe?;
    if w.lr.is_none() && !w.l_conv {
        let (lr2, _, _, _) = propagate_exact_rounds(
            ctx,
            &mut w.ls,
            w.ld,
            w.lb,
            true,
            probe_rounds,
            48 - probe_rounds,
            true,
            tier,
        );
        w.lr = lr2;
    } else if w.lr.is_none() && nc > 8 {
        if let Some(leaf) = find_extra_line_cut(ctx, &w.ls) {
            w.lr = Some(leaf);
        }
    }
    if w.rr.is_none() && !w.r_conv {
        let (rr2, _, _, _) = propagate_exact_rounds(
            ctx,
            &mut w.rs,
            w.rd,
            w.rb,
            true,
            probe_rounds,
            48 - probe_rounds,
            true,
            tier,
        );
        w.rr = rr2;
    } else if w.rr.is_none() && nc > 8 {
        if let Some(leaf) = find_extra_line_cut(ctx, &w.rs) {
            w.rr = Some(leaf);
        }
    }
    Some((w.sq, w.kind, w.thresh, w.ls, w.lr, w.rs, w.rr))
}

fn solve_from_root(
    ctx: &CoreContext,
    root: &DomainState,
    init_live: &[u128],
    max_nodes: usize,
    max_depth: usize,
    strategy: BranchStrategy,
    tier: PropTier,
) -> Option<ProofNode> {
    if max_nodes <= 1 || max_depth == 0 {
        return None;
    }

    let mut nodes_used = 1usize;

    fn rec(
        ctx: &CoreContext,
        state: &DomainState,
        depth: usize,
        max_depth: usize,
        nodes_used: &mut usize,
        max_nodes: usize,
        last_sq: Option<usize>,
        prev_live: &[u128],
        strategy: BranchStrategy,
        tier: PropTier,
    ) -> Option<ProofNode> {
        if depth >= max_depth || *nodes_used >= max_nodes {
            return None;
        }
        let (sq, kind, thresh, left_st, left_res, right_st, right_res) =
            choose_branch(ctx, state, depth, last_sq, prev_live, strategy, tier)?;
        *nodes_used += 2;

        let left_node = match left_res {
            Some(reason) => ProofNode::Leaf { reason },
            None => rec(
                ctx,
                &left_st,
                depth + 1,
                max_depth,
                nodes_used,
                max_nodes,
                Some(sq),
                &state.live,
                strategy,
                tier,
            )?,
        };
        let right_node = match right_res {
            Some(reason) => ProofNode::Leaf { reason },
            None => rec(
                ctx,
                &right_st,
                depth + 1,
                max_depth,
                nodes_used,
                max_nodes,
                Some(sq),
                &state.live,
                strategy,
                tier,
            )?,
        };

        Some(ProofNode::Branch {
            sq,
            kind,
            thresh,
            left: Box::new(left_node),
            right: Box::new(right_node),
        })
    }

    rec(
        ctx,
        root,
        0,
        max_depth,
        &mut nodes_used,
        max_nodes,
        None,
        init_live,
        strategy,
        tier,
    )
}

/// Solve a candidate core with a specific branching strategy, node budget, and max depth.
pub fn solve_core_strategy(
    core_marks: &[usize],
    pre: &PrecomputedMarks,
    geom: &GeomTable,
    max_nodes: usize,
    max_depth: usize,
    strategy: BranchStrategy,
) -> Option<ProofNode> {
    let ctx = CoreContext::new(core_marks, &pre.marks, geom);
    let mut root = DomainState::from_precomputed(&ctx, pre);
    let init_live = root.live.clone();
    if let Some(reason) = propagate(&ctx, &mut root) {
        return Some(ProofNode::Leaf { reason });
    }
    solve_from_root(&ctx, &root, &init_live, max_nodes, max_depth, strategy, PropTier::Fast)
}

/// Solve a candidate core using the default SpatialFirst strategy.
pub fn solve_core(
    core_marks: &[usize],
    pre: &PrecomputedMarks,
    geom: &GeomTable,
    max_nodes: usize,
    max_depth: usize,
) -> Option<ProofNode> {
    solve_core_strategy(
        core_marks,
        pre,
        geom,
        max_nodes,
        max_depth,
        BranchStrategy::SpatialFirst,
    )
}

/// Find all intact over-packed rows/columns (`count * unit > board_len`) at the current state,
/// sorted by tightest chord sum descending.
fn detect_overpacked_lines(ctx: &CoreContext, state: &DomainState) -> Vec<(bool, i64)> {
    let nc = ctx.core_marks.len();
    let board_len = 2 * ctx.geom.half_board;
    let mut rows: Vec<(i64, bool, i64)> = Vec::new();
    for is_vert in [false, true] {
        let mut by_coord: HashMap<i64, Vec<usize>> = HashMap::new();
        for s in 0..nc {
            let coord = if is_vert { ctx.coords[s][0] } else { ctx.coords[s][1] };
            by_coord.entry(coord).or_default().push(s);
        }
        for (coord, sqs) in by_coord {
            if (sqs.len() as i64) * ctx.geom.unit > board_len {
                let mut sum_lb = 0i64;
                for &s in &sqs {
                    sum_lb += state.square_chord_lb(ctx, s, is_vert, coord);
                }
                rows.push((sum_lb, is_vert, coord));
            }
        }
    }
    rows.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.2.cmp(&b.2)));
    rows.into_iter().map(|(_, iv, c)| (iv, c)).collect()
}

/// Fast full-board depth-0 2-leaf scan: tests X and Y midpoint splits across ALL squares in the core
/// (skipping the right child whenever the left child does not immediately close!).
/// Returns immediately on any 2-leaf proof (`Leaf + Leaf`), catching depth-1 wins on 0-intact-row cores
/// in ~1-3 seconds instead of burning minutes in deep DFS!
fn scan_depth0_two_leaf(
    ctx: &CoreContext,
    root: &DomainState,
    tier: PropTier,
) -> Option<ProofNode> {
    let nc = ctx.core_marks.len();
    let mut order: Vec<(i64, usize)> = (0..nc)
        .filter_map(|s| {
            let (x0, x1, y0, y1) = root.overall_rel_bbox(s)?;
            Some(((x1 - x0) as i64 + (y1 - y0) as i64, s))
        })
        .collect();
    order.sort_unstable();

    for &(_, s) in &order {
        let Some((x0, x1, y0, y1)) = root.overall_rel_bbox(s) else {
            continue;
        };
        let (x0, x1, y0, y1) = (x0 as i64, x1 as i64, y0 as i64, y1 as i64);
        let splits = [
            (1u8, (x0 + x1) / 2, x1 - x0),
            (2u8, (y0 + y1) / 2, y1 - y0),
        ];
        for (kind, thresh, span) in splits {
            if span < 4000 {
                continue;
            }
            let mut ls = root.clone();
            ls.apply_branch(s, kind, thresh, true);
            let Some(lr) = propagate_from_tier(ctx, &mut ls, Some(s), tier) else {
                continue;
            };
            let mut rs = root.clone();
            rs.apply_branch(s, kind, thresh, false);
            if let Some(rr) = propagate_from_tier(ctx, &mut rs, Some(s), tier) {
                return Some(ProofNode::Branch {
                    sq: s,
                    kind,
                    thresh,
                    left: Box::new(ProofNode::Leaf { reason: lr }),
                    right: Box::new(ProofNode::Leaf { reason: rr }),
                });
            }
        }
    }
    None
}

/// Three-tier zero-waste portfolio solver (computes root propagation ONCE per core!):
/// - Stage 1 (Fast Tier): Crushed-Square WallFirst(20, 8) + RowLock(#0, 28, 10) / SpatialFirst(28, 10)
/// - Stage 2 (Tight Tier): polishes root once, then RowLock(#0, #1) + WallFirst + Mixed
/// - Stage 3 (Tight Tier): full-board depth-0 2-leaf scan + RowLock(#0, #1, #2) + WallFirst + SpatialFirst + BinFirst
/// - Stage 4 (Exact 512-ray Tier, fallback if needed): polishes root to exact 1-tick fixpoint,
///   then full-board depth-0 2-leaf scan + RowLock / WallFirst / SpatialFirst / Mixed!
pub fn solve_core_portfolio_capped(
    core_marks: &[usize],
    pre: &PrecomputedMarks,
    geom: &GeomTable,
    max_stage: usize,
) -> Option<ProofNode> {
    let ctx = CoreContext::new(core_marks, &pre.marks, geom);
    let mut root = DomainState::from_precomputed(&ctx, pre);
    let init_live = root.live.clone();
    if let Some(reason) = propagate_from_tier(&ctx, &mut root, None, PropTier::Fast) {
        return Some(ProofNode::Leaf { reason });
    }
    let locked_rows = detect_overpacked_lines(&ctx, &root);

    // Fast Tier Stage 1: Crushed-Square WallFirst(20, 8) + RowLock(#0, 28, 10) (or SpatialFirst)!
    let s1_second = if let Some(&(is_vert, coord)) = locked_rows.first() {
        BranchStrategy::RowLock { is_vert, coord }
    } else {
        BranchStrategy::SpatialFirst
    };
    for (budget, depth, strat) in [
        (20usize, 8usize, BranchStrategy::WallFirst),
        (28, 10, s1_second),
    ] {
        if let Some(t) = solve_from_root(&ctx, &root, &init_live, budget, depth, strat, PropTier::Fast) {
            return Some(t);
        }
    }
    if max_stage <= 1 {
        return None;
    }
    // Polish root to Tight fixpoint ONCE before Stage 2+!
    if let Some(reason) = propagate_exact_rounds(
        &ctx,
        &mut root,
        vec![true; ctx.core_marks.len()],
        vec![u128::MAX; ctx.core_marks.len()],
        true,
        0,
        24,
        true,
        PropTier::Tight,
    )
    .0
    {
        return Some(ProofNode::Leaf { reason });
    }
    let locked_rows = detect_overpacked_lines(&ctx, &root);
    let mut stage2: Vec<(usize, usize, BranchStrategy)> = Vec::new();
    for &(is_vert, coord) in locked_rows.iter().take(2) {
        stage2.push((96, 18, BranchStrategy::RowLock { is_vert, coord }));
    }
    if locked_rows.is_empty() {
        stage2.push((96, 16, BranchStrategy::SpatialFirst));
    }
    stage2.push((64, 14, BranchStrategy::WallFirst));
    stage2.push((64, 14, BranchStrategy::Mixed));
    for (budget, depth, strat) in stage2 {
        if let Some(t) = solve_from_root(&ctx, &root, &init_live, budget, depth, strat, PropTier::Tight) {
            return Some(t);
        }
    }
    if max_stage <= 2 {
        return None;
    }
    // Stage 3: Fast full-board depth-0 2-leaf scan first (~1-3s, catches 0-intact-row 2-leaf wins!),
    // then deeper RowLock / WallFirst / SpatialFirst / BinFirst!
    if let Some(t) = scan_depth0_two_leaf(&ctx, &root, PropTier::Tight) {
        return Some(t);
    }
    let mut stage3: Vec<(usize, usize, BranchStrategy)> = Vec::new();
    for &(is_vert, coord) in locked_rows.iter().take(3) {
        stage3.push((260, 22, BranchStrategy::RowLock { is_vert, coord }));
    }
    stage3.push((180, 18, BranchStrategy::WallFirst));
    stage3.push((180, 18, BranchStrategy::SpatialFirst));
    stage3.push((160, 18, BranchStrategy::BinFirst));
    for (budget, depth, strat) in stage3 {
        if let Some(t) = solve_from_root(&ctx, &root, &init_live, budget, depth, strat, PropTier::Tight) {
            return Some(t);
        }
    }
    if max_stage <= 3 {
        return None;
    }
    // Stage 4 (Exact 512-ray Tier, fallback): polish root to exact 1-tick fixpoint!
    if let Some(reason) = propagate_exact_rounds(
        &ctx,
        &mut root,
        vec![true; ctx.core_marks.len()],
        vec![u128::MAX; ctx.core_marks.len()],
        true,
        0,
        48,
        true,
        PropTier::Exact,
    )
    .0
    {
        return Some(ProofNode::Leaf { reason });
    }
    if let Some(t) = scan_depth0_two_leaf(&ctx, &root, PropTier::Exact) {
        return Some(t);
    }
    let mut stage4: Vec<(usize, usize, BranchStrategy)> = Vec::new();
    for &(is_vert, coord) in locked_rows.iter().take(3) {
        stage4.push((360, 24, BranchStrategy::RowLock { is_vert, coord }));
    }
    stage4.push((360, 24, BranchStrategy::WallFirst));
    stage4.push((360, 24, BranchStrategy::SpatialFirst));
    stage4.push((360, 24, BranchStrategy::Mixed));
    for (budget, depth, strat) in stage4 {
        if let Some(t) = solve_from_root(&ctx, &root, &init_live, budget, depth, strat, PropTier::Exact) {
            return Some(t);
        }
    }
    None
}

/// Portfolio solver: computes root propagation ONCE, then tries escalating budgets across
/// SpatialFirst, WallFirst, Mixed, and BinFirst strategies.
pub fn solve_core_portfolio(
    core_marks: &[usize],
    pre: &PrecomputedMarks,
    geom: &GeomTable,
) -> Option<ProofNode> {
    solve_core_portfolio_capped(core_marks, pre, geom, 4)
}

/// Fast greedy hole-growing / core shrinking along a specified candidate drop order.
/// Keeps proof trees compact by using a tight node budget `budget` and stops early after
/// `max_consec_fails` consecutive failed drops so unshrinkable cores do not burn time.
pub fn shrink_core_with_order(
    mut core_marks: Vec<usize>,
    mut tree: ProofNode,
    drop_order: &[usize],
    pre: &PrecomputedMarks,
    geom: &GeomTable,
    budget: usize,
    max_depth: usize,
    min_size: usize,
    max_tries: usize,
    max_consec_fails: usize,
) -> (Vec<usize>, ProofNode) {
    let mut tries = 0usize;
    let mut consec_fails = 0usize;
    let mut idx = 0usize;
    while idx < drop_order.len()
        && core_marks.len() > min_size
        && tries < max_tries
        && consec_fails < max_consec_fails
    {
        let mi = drop_order[idx];
        if !core_marks.contains(&mi) {
            idx += 1;
            continue;
        }
        // Try dropping a pair if we still have plenty of marks
        let mut dropped = false;
        if idx + 1 < drop_order.len() && core_marks.len() >= min_size + 4 && consec_fails == 0 {
            let m2 = drop_order[idx + 1];
            if m2 != mi && core_marks.contains(&m2) {
                let cand: Vec<usize> = core_marks
                    .iter()
                    .copied()
                    .filter(|&x| x != mi && x != m2)
                    .collect();
                tries += 1;
                if let Some(t) = solve_core(&cand, pre, geom, budget, max_depth) {
                    core_marks = cand;
                    tree = t;
                    idx += 2;
                    dropped = true;
                    consec_fails = 0;
                }
            }
        }
        if !dropped {
            let cand: Vec<usize> = core_marks.iter().copied().filter(|&x| x != mi).collect();
            tries += 1;
            if let Some(t) = solve_core(&cand, pre, geom, budget, max_depth) {
                core_marks = cand;
                tree = t;
                consec_fails = 0;
            } else {
                consec_fails += 1;
            }
            idx += 1;
        }
    }
    core_marks.sort_unstable();
    (core_marks, tree)
}

/// Collect which local squares were directly branched on or died in a proof tree.
fn collect_active_local_squares(tree: &ProofNode, out: &mut HashSet<usize>) {
    match tree {
        ProofNode::Leaf { reason } => {
            if let LeafReason::EmptyDomain { sq } = reason {
                out.insert(*sq);
            }
        }
        ProofNode::Branch { sq, left, right, .. } => {
            out.insert(*sq);
            collect_active_local_squares(left, out);
            collect_active_local_squares(right, out);
        }
    }
}

/// Fast shrinking of an UNSAT core: drops marks farthest from active proof squares using a tight budget.
pub fn shrink_core(
    core_marks: Vec<usize>,
    tree: ProofNode,
    pre: &PrecomputedMarks,
    geom: &GeomTable,
    shrink_budget: usize,
    max_depth: usize,
) -> (Vec<usize>, ProofNode) {
    let mut active_local = HashSet::new();
    collect_active_local_squares(&tree, &mut active_local);

    let active_coords: Vec<[i64; 2]> = active_local
        .iter()
        .filter_map(|&ls| core_marks.get(ls).map(|&mi| pre.marks[mi]))
        .collect();

    let mut order: Vec<(usize, i64, usize)> = core_marks
        .iter()
        .enumerate()
        .map(|(ls, &mi)| {
            let is_act = if active_local.contains(&ls) { 1usize } else { 0usize };
            let [x, y] = pre.marks[mi];
            let dist = if active_coords.is_empty() {
                x.abs() + y.abs()
            } else {
                active_coords
                    .iter()
                    .map(|&[ax, ay]| (x - ax).abs() + (y - ay).abs())
                    .min()
                    .unwrap_or(0)
            };
            (is_act, -dist, mi)
        })
        .collect();
    order.sort();
    let drop_order: Vec<usize> = order.into_iter().map(|(_, _, mi)| mi).collect();
    let min_sz = if pre.marks.len() <= 12 { 2 } else { 20 };
    shrink_core_with_order(
        core_marks,
        tree,
        &drop_order,
        pre,
        geom,
        shrink_budget,
        max_depth,
        min_sz,
        12,
        3,
    )
}

/// All symmetry images of a core bitmask under `syms`.
fn core_sym_images(core_mask: u64, syms: &[SymmetryElem]) -> Vec<u64> {
    let mut imgs: Vec<u64> = syms.iter().map(|s| permute_mask(core_mask, &s.perm)).collect();
    imgs.sort_unstable();
    imgs.dedup();
    imgs
}

/// Does a core (with symmetry images `imgs`) refute an uncovered-hole orbit mask `u_mask`?
#[inline]
fn core_covers_orbit(core_imgs: &[u64], u_mask: u64) -> bool {
    core_imgs.iter().any(|&cm| (cm & u_mask) == 0)
}

/// Build diverse deterministic mark-drop orders for parallel Phase 1 hole-growing from all marks.
fn build_diverse_drop_orders(marks: &[[i64; 2]], count: usize) -> Vec<Vec<usize>> {
    let m = marks.len();
    let mut orders: Vec<Vec<usize>> = Vec::with_capacity(count);

    // 1. Structured geometric drop orders (corners-first, center-first, top-first, bottom-first,
    //    left-first, right-first, diagonals-first, even-rows-first, odd-rows-first).
    let mut by_outer: Vec<usize> = (0..m).collect();
    by_outer.sort_by_key(|&i| -(marks[i][0].abs() + marks[i][1].abs()));
    orders.push(by_outer);

    let mut by_inner: Vec<usize> = (0..m).collect();
    by_inner.sort_by_key(|&i| marks[i][0].abs() + marks[i][1].abs());
    orders.push(by_inner);

    let mut by_top: Vec<usize> = (0..m).collect();
    by_top.sort_by_key(|&i| (-marks[i][1], marks[i][0].abs()));
    orders.push(by_top);

    let mut by_left: Vec<usize> = (0..m).collect();
    by_left.sort_by_key(|&i| (marks[i][0], marks[i][1].abs()));
    orders.push(by_left);

    let mut by_diag1: Vec<usize> = (0..m).collect();
    by_diag1.sort_by_key(|&i| (marks[i][0] - marks[i][1]).abs());
    orders.push(by_diag1);

    let mut by_diag2: Vec<usize> = (0..m).collect();
    by_diag2.sort_by_key(|&i| (marks[i][0] + marks[i][1]).abs());
    orders.push(by_diag2);

    let mut by_x_mid: Vec<usize> = (0..m).collect();
    by_x_mid.sort_by_key(|&i| (marks[i][0].abs(), marks[i][1].abs()));
    orders.push(by_x_mid);

    let mut by_y_mid: Vec<usize> = (0..m).collect();
    by_y_mid.sort_by_key(|&i| (marks[i][1].abs(), marks[i][0].abs()));
    orders.push(by_y_mid);

    // 2. Deterministic Fisher-Yates shuffles for broad coverage across all 3-hole patterns!
    let mut seed: u64 = 0x9E37_79B9_7F4A_7C15;
    while orders.len() < count {
        let mut perm: Vec<usize> = (0..m).collect();
        for i in (1..m).rev() {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let j = (seed >> 33) as usize % (i + 1);
            perm.swap(i, j);
        }
        orders.push(perm);
    }
    orders
}

/// Mine a complete, set-cover-reduced collection of UNSAT cores covering all canonical orbits!
pub fn mine_all_orbits(
    marks: &[[i64; 2]],
    _n: usize,
    geom: &GeomTable,
    syms: &[SymmetryElem],
    orbits: &[u64],
) -> Result<Vec<CoreCert>, String> {
    let t0 = Instant::now();
    let num_marks = marks.len();
    let full_mask: u64 = (1u64 << num_marks) - 1;

    eprintln!(
        "[solver] Precomputing exact C1+C2+C4 domains for {} marks x {} bins...",
        num_marks, geom.k
    );
    let pre = PrecomputedMarks::build(marks, geom);
    eprintln!(
        "[solver] Precomputation done in {:.2}s.",
        t0.elapsed().as_secs_f64()
    );

    let mut covered = vec![false; orbits.len()];
    let mut remaining = orbits.len();
    let mut discovered: HashMap<u64, (Vec<usize>, ProofNode)> = HashMap::new();

    let register_core = |core_marks: Vec<usize>,
                         tree: ProofNode,
                         covered: &mut [bool],
                         remaining: &mut usize,
                         discovered: &mut HashMap<u64, (Vec<usize>, ProofNode)>|
     -> usize {
        let mask = indices_to_mask(&core_marks);
        let canon = canonical_mask(mask, syms);
        let imgs = core_sym_images(mask, syms);
        let mut newly = 0usize;
        for (idx, &u_mask) in orbits.iter().enumerate() {
            if !covered[idx] && core_covers_orbit(&imgs, u_mask) {
                covered[idx] = true;
                *remaining -= 1;
                newly += 1;
            }
        }
        let leaves = tree.count_leaves();
        discovered
            .entry(canon)
            .and_modify(|e| {
                if leaves < e.1.count_leaves() {
                    *e = (core_marks.clone(), tree.clone());
                }
            })
            .or_insert((core_marks, tree));
        newly
    };

    // --- Phase 1: Fast hole-growing from the full mark set (only on small mark sets) ---
    if num_marks <= 12 {
        let all_marks: Vec<usize> = (0..num_marks).collect();
        if let Some(root_tree) = solve_core(&all_marks, &pre, geom, 20, 8) {
            let n_runs = 6;
            let drop_orders = build_diverse_drop_orders(marks, n_runs);
            let p1_results: Vec<(Vec<usize>, ProofNode)> = drop_orders
                .par_iter()
                .map(|order| {
                    shrink_core_with_order(
                        all_marks.clone(),
                        root_tree.clone(),
                        order,
                        &pre,
                        geom,
                        1,
                        0,
                        2,
                        24,
                        4,
                    )
                })
                .collect();

            for (cm, tree) in p1_results {
                let sz = cm.len();
                let lv = tree.count_leaves();
                let newly = register_core(cm, tree, &mut covered, &mut remaining, &mut discovered);
                if newly > 0 {
                    eprintln!(
                        "  [p1] core size {:2}, leaves {:3} -> covered {:4} new orbits (remaining: {})",
                        sz, lv, newly, remaining
                    );
                }
            }
        }
    }

    // --- Phase 2: Single-pass full-saturation parallel orbit sweep (zero repeated root_prop!) ---
    if remaining > 0 {
        let uncov_masks: Vec<u64> = (0..orbits.len())
            .filter(|&i| !covered[i])
            .map(|i| orbits[i])
            .collect();
        let total_stage = uncov_masks.len();
        eprintln!(
            "[solver] Phase 2: Solving all {total_stage} uncovered orbits in parallel (single-pass portfolio)..."
        );
        let done_cnt = AtomicUsize::new(0);
        let solved_cnt = AtomicUsize::new(0);
        let leaves_sum = AtomicUsize::new(0);
        let t_stage = Instant::now();

        let results: Vec<Option<(Vec<usize>, ProofNode)>> = uncov_masks
            .par_iter()
            .map(|&u_mask| {
                let occ_mask = full_mask & !u_mask;
                let full_core = mask_to_indices(occ_mask);
                let res = solve_core_portfolio(&full_core, &pre, geom).map(|tree| {
                    let lv = tree.count_leaves();
                    leaves_sum.fetch_add(lv, Ordering::Relaxed);
                    (full_core, tree)
                });
                if res.is_some() {
                    solved_cnt.fetch_add(1, Ordering::Relaxed);
                }
                let c = done_cnt.fetch_add(1, Ordering::Relaxed) + 1;
                if c % 100 == 0 || c == total_stage {
                    let sc = solved_cnt.load(Ordering::Relaxed);
                    let ls = leaves_sum.load(Ordering::Relaxed);
                    let dt = t_stage.elapsed().as_secs_f64().max(1e-3);
                    let rate = c as f64 / dt;
                    let eta = (total_stage - c) as f64 / rate.max(1e-6);
                    eprintln!(
                        "  [solve] {c:4}/{total_stage} ({sc} ok, avg_lv={:.2}) in {:6.1}s ({:.2} orb/s, ETA {:.0}s)",
                        ls as f64 / sc.max(1) as f64,
                        dt,
                        rate,
                        eta
                    );
                }
                res
            })
            .collect();

        for opt in results {
            if let Some((cm, tree)) = opt {
                register_core(cm, tree, &mut covered, &mut remaining, &mut discovered);
            }
        }
        eprintln!(
            "[solver] Phase 2 complete at {:.2}s: {}/{} orbits covered ({} remaining, {} unique cores).",
            t0.elapsed().as_secs_f64(),
            orbits.len() - remaining,
            orbits.len(),
            remaining,
            discovered.len()
        );
    }

    if remaining > 0 {
        let first_uncov = (0..orbits.len())
            .find(|&i| !covered[i])
            .map(|i| mask_to_indices(orbits[i]))
            .unwrap_or_default();
        return Err(format!(
            "Failed to refute {remaining} orbit(s) even at max budget; first failed hole mask: {:?}",
            first_uncov
        ));
    }

    // --- Phase 3: Fast greedy set-cover deduplication (O(N^2) precomputed incidence) ---
    let mut pool: Vec<(Vec<usize>, ProofNode, Vec<u64>)> = discovered
        .into_values()
        .map(|(cm, tree)| {
            let imgs = core_sym_images(indices_to_mask(&cm), syms);
            (cm, tree, imgs)
        })
        .collect();
    pool.sort_by(|a, b| a.0.len().cmp(&b.0.len()).then_with(|| a.0.cmp(&b.0)));

    // Precompute which orbits each core covers (and inverse map orbit -> cores).
    let n_pool = pool.len();
    let n_orb = orbits.len();
    let mut orbit_to_cores: Vec<Vec<usize>> = vec![Vec::new(); n_orb];
    let mut gain = vec![0usize; n_pool];
    let mut core_orbits: Vec<Vec<usize>> = vec![Vec::new(); n_pool];
    let mut leaf_pen = Vec::with_capacity(n_pool);

    // Fast map for exact-size cores (|core| == num_marks - holes): direct O(1) lookup!
    let mut orbit_map: HashMap<u64, usize> = HashMap::with_capacity(n_orb);
    for (oi, &u_mask) in orbits.iter().enumerate() {
        orbit_map.insert(u_mask, oi);
    }
    let hole_cnt = orbits.first().map(|m| m.count_ones() as usize).unwrap_or(0);
    for (pi, (cm, tree, imgs)) in pool.iter().enumerate() {
        leaf_pen.push((tree.count_leaves() as f64).powf(0.25));
        if cm.len() + hole_cnt == num_marks {
            // Exact-size core: its complement under symmetry hits at most 1 canonical orbit!
            for &img in imgs {
                let u_mask = full_mask & !img;
                if let Some(&oi) = orbit_map.get(&u_mask) {
                    if !core_orbits[pi].contains(&oi) {
                        core_orbits[pi].push(oi);
                        orbit_to_cores[oi].push(pi);
                        gain[pi] += 1;
                    }
                }
            }
        } else {
            for (oi, &u_mask) in orbits.iter().enumerate() {
                if core_covers_orbit(imgs, u_mask) {
                    core_orbits[pi].push(oi);
                    orbit_to_cores[oi].push(pi);
                    gain[pi] += 1;
                }
            }
        }
    }

    let mut unc = vec![true; n_orb];
    let mut unc_left = n_orb;
    let mut selected: Vec<CoreCert> = Vec::new();
    let mut used_pool = vec![false; n_pool];

    // First greedily pick any multi-orbit cores (gain > 1).
    loop {
        let mut best_idx: Option<usize> = None;
        let mut best_score = 0.0f64;
        for pi in 0..n_pool {
            if used_pool[pi] || gain[pi] <= 1 {
                continue;
            }
            let sc = (gain[pi] as f64) / leaf_pen[pi];
            if sc > best_score {
                best_score = sc;
                best_idx = Some(pi);
            }
        }
        let Some(pi) = best_idx else {
            break;
        };
        used_pool[pi] = true;
        for &oi in &core_orbits[pi] {
            if unc[oi] {
                unc[oi] = false;
                unc_left -= 1;
                for &other_pi in &orbit_to_cores[oi] {
                    gain[other_pi] = gain[other_pi].saturating_sub(1);
                }
            }
        }
        selected.push(CoreCert {
            id: selected.len(),
            marks: pool[pi].0.clone(),
            tree: pool[pi].1.clone(),
        });
    }

    // Then cover every remaining single-orbit directly in O(N)!
    for oi in 0..n_orb {
        if !unc[oi] {
            continue;
        }
        let pi = orbit_to_cores[oi]
            .iter()
            .copied()
            .filter(|&p| !used_pool[p])
            .min_by(|&a, &b| leaf_pen[a].total_cmp(&leaf_pen[b]))
            .expect("set cover unexpectedly exhausted");
        used_pool[pi] = true;
        unc[oi] = false;
        unc_left -= 1;
        selected.push(CoreCert {
            id: selected.len(),
            marks: pool[pi].0.clone(),
            tree: pool[pi].1.clone(),
        });
    }
    debug_assert_eq!(unc_left, 0);

    eprintln!(
        "[solver] Phase 3 set-cover reduced {} pool cores -> {} final unique cores (total {:.2}s).",
        pool.len(),
        selected.len(),
        t0.elapsed().as_secs_f64()
    );

    Ok(selected)
}
